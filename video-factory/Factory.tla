----------------------------- MODULE Factory -----------------------------
EXTENDS Naturals, FiniteSets, Sequences

\* FALSE models gaps in the starter workflow. TRUE is the proposed protocol.
\* The bounds are per production, not per worker. There is at most one crash.
CONSTANTS Strict, MaxRetries, MaxRevisions

\* Each outcome ID names an immutable contract in the approved plan. The
\* source adapter changes the evidence requirements, not the dependency graph.
Lesson(goal, prior, mistake, visual, claim, test) ==
    [objective |-> goal, prerequisites |-> prior, misconception |-> mistake,
     visual |-> visual, evidence |-> claim, question |-> test]
Plans == [Lean |-> <<
    Lesson("group cost", {}, "row order matters", "swap rows", "sfbWeight_eq_pieceCost",
           "Which moves preserve the cost?"),
    Lesson("optimal remainder", {}, "greedy triple", "replace remainder", "bestTriplesRef_step",
           "Why compare the triple plus the remainder?"),
    Lesson("minimum", {1, 2}, "unique optimum", "compare partitions", "solve_isLeast",
           "What does a returned value guarantee?")>>,
  Infra |-> <<
    Lesson("replicas", {}, "one process", "fan out", "replica count", "What scales?"),
    Lesson("pool scope", {}, "global cap", "split pools", "pool limit", "Who owns a pool?"),
    Lesson("capacity", {1, 2}, "limit equals usage", "fill pools", "capacity bound",
           "Which bound changes when replicas scale?")>>]
Outcomes == DOMAIN Plans.Lean
Prerequisites(i) == Plans.Lean[i].prerequisites
Episodes == << <<1, 2>>, <<3>> >>
RangeOfEpisode(n) == {Episodes[n][k] : k \in DOMAIN Episodes[n]}
PlanCoversGoals ==
    /\ UNION {RangeOfEpisode(n) : n \in DOMAIN Episodes} = Outcomes
    /\ \A source \in DOMAIN Plans :
          /\ DOMAIN Plans[source] = Outcomes
          /\ \A i \in Outcomes : Plans[source][i].prerequisites = Prerequisites(i)
    /\ \A n \in DOMAIN Episodes : \A i \in RangeOfEpisode(n) :
          Prerequisites(i) \subseteq UNION {RangeOfEpisode(k) : k \in 1..(n-1)}

\* The samples exercise both adapters, direct and delegated decisions, local
\* work and explicit permission to send a rough cut to a remote visual critic.
Briefs == {[source |-> "Lean", voice |-> TRUE, remote |-> FALSE, delegate |-> FALSE],
           [source |-> "Infra", voice |-> FALSE, remote |-> TRUE, delegate |-> TRUE],
           [source |-> "Infra", voice |-> TRUE, remote |-> FALSE, delegate |-> TRUE]}
Terminal == {"Released", "NeedsWork", "DevOnly"}

\* j is the durable checkpoint. A transition commits its artifacts and the
\* corresponding journal entry together. Only worker leases are volatile.
VARIABLES j, active, host
vars == <<j, active, host>>
phase == IF host \in {"sent", "sentAfterResume"} THEN "Released" ELSE j.phase
EmptyCut == [pin |-> <<>>, matched |-> FALSE, latest |-> "none",
             selected |-> "none", audio |-> FALSE, watched |-> <<>>]
Blank == [stage |-> "script", timing |-> "none", critic |-> "none", pass |-> <<>>]

Init == /\ \E b \in Briefs :
              j = [phase |-> "Intake", brief |-> b, approvals |-> <<>>,
                   proof |-> "none", rev |-> [i \in Outcomes |-> 0],
                   scenes |-> [i \in Outcomes |-> Blank], merged |-> 0,
                   retries |-> 0, revisions |-> 0, cut |-> EmptyCut]
        /\ active = {} /\ host = "live"

Commit(next) == /\ j' = next /\ UNCHANGED <<active, host>>
Move(to) == Commit([j EXCEPT !.phase = to])
Stop == /\ j' = [j EXCEPT !.phase = "NeedsWork"]
        /\ active' = {} /\ UNCHANGED host

\* Pilot feedback does not authorize production. Each gate records the actor
\* and the approved requirements. A relayed approval is never a mandate.
Gates == <<"Research", "Series", "WorkPlan">>
Authorized(who) == who = "owner" \/ (who = "delegate" /\ j.brief.delegate)
Decide ==
    LET n == Len(j.approvals) + 1 IN
    /\ n \in DOMAIN Gates /\ phase = Gates[n]
    /\ \E who \in {IF j.brief.delegate THEN "delegate" ELSE "owner", "relay", "delegate"} :
          IF Authorized(who) THEN
              Commit([j EXCEPT !.approvals = Append(@, [gate |-> n, actor |-> who,
                                                        brief |-> j.brief]),
                               !.phase = IF n = 3 THEN "Export" ELSE Gates[n+1]])
          ELSE Stop

\* These are observed checks, not shared K/N labels. A native result needs
\* an axiom pin and disclosure. A tool command by itself isn't a version check.
LeanChecks == {"kernel", "nativePinnedAndDisclosed"}
InfraChecks == {"validatorPassed", "pinnedToolRan"}
Trusted(p) == p \in (IF j.brief.source = "Lean" THEN LeanChecks ELSE InfraChecks)
Export ==
    /\ phase = "Export" /\ active = {0}
    /\ \E p \in LeanChecks \cup InfraChecks \cup {"unchecked", "recordedOnly"} :
          IF Trusted(p) \/ (~Strict /\ j.brief.source = "Infra" /\ p = "recordedOnly")
          THEN /\ j' = [j EXCEPT !.proof = p, !.phase = "Scenes"]
               /\ active' = {} /\ UNCHANGED host
          ELSE Stop

\* The outcome ID and revision identify a script, visual argument, claim
\* and test question. The reviewer sees the rough cut and question only.
Stamp(i) == <<i, j.rev[i], j.brief, j.proof,
              [k \in Prerequisites(i) |-> j.rev[k]], j.scenes[i].timing>>
Demonstrated(i) == j.scenes[i].pass = Stamp(i)
Ready(i) == j.scenes[i].stage = "accepted"
Timed(i) == j.scenes[i].timing = (IF j.brief.voice THEN "speechCues" ELSE "readingCues")
Scene(i, s) == Commit([j EXCEPT !.scenes[i] = s])

\* A rejection invalidates the affected explanations and the whole episode
\* cut. In this two-level graph all dependents are direct dependents.
Revise(i) ==
    IF j.revisions = MaxRevisions THEN Stop ELSE
    LET reset == {i} \cup {k \in Outcomes : i \in Prerequisites(k)} IN
    /\ j' = [j EXCEPT !.phase = "Scenes", !.revisions = @ + 1,
                      !.rev[i] = @ + 1, !.merged = 0, !.cut = EmptyCut,
                      !.scenes = [k \in Outcomes |-> IF k \in reset THEN Blank ELSE j.scenes[k]]]
    /\ active' = active \ reset /\ UNCHANGED host

TimeScene(i) ==
    /\ j.scenes[i].stage = "script"
    /\ \A k \in Prerequisites(i) : Ready(k)
    /\ \E t \in {"speechCues", "readingCues", "floorPadding"} :
          IF Strict /\ t # (IF j.brief.voice THEN "speechCues" ELSE "readingCues")
          THEN Revise(i)
          ELSE Scene(i, [j.scenes[i] EXCEPT !.stage = "queued", !.timing = t])

\* One heavy slot shared by export (0), rough cuts (1..3) and master (4).
\* Independent scripts, critique and comprehension checks need no lease.
Waiting == CASE phase = "Export" -> {0}
             [] phase = "Scenes" -> {i \in Outcomes : j.scenes[i].stage = "queued"}
             [] phase = "Render" -> {4}
             [] OTHER -> {}
Acquire == /\ active = {}
           /\ \E i \in Waiting : active' = active \cup {i}
           /\ UNCHANGED <<j, host>>
TransientFailure ==
    /\ active # {}
    /\ IF j.retries = MaxRetries THEN Stop ELSE
          /\ j' = [j EXCEPT !.retries = @ + 1]
          /\ active' = {} /\ UNCHANGED host
RoughCut(i) ==
    /\ active = {i}
    /\ j' = [j EXCEPT !.scenes[i].stage = "rough"]
    /\ active' = {} /\ UNCHANGED host

\* Code2Video is optional and may request a revision. It cannot issue a
\* comprehension pass. A local-only project can always skip the remote call.
Critique(i) ==
    /\ j.scenes[i].stage = "rough" /\ j.scenes[i].critic = "none"
    /\ j.brief.remote
    /\ \/ Scene(i, [j.scenes[i] EXCEPT !.critic = "Code2Video"])
       \/ Revise(i)

\* External verdict: a fresh reviewer answered the question correctly after
\* viewing this exact cut. A primed answer or a skipped test is not evidence.
Test(i) ==
    /\ j.scenes[i].stage = "rough"
    /\ \E result \in {"independentPass", "primed", "unseen", "wrong"} :
          IF result = "independentPass" THEN
              Scene(i, [j.scenes[i] EXCEPT !.stage = "accepted", !.pass = Stamp(i)])
          ELSE IF Strict \/ result = "wrong" THEN Revise(i)
          ELSE Scene(i, [j.scenes[i] EXCEPT !.stage = "accepted"])

\* Integration checks the prerequisites and series lint in episode order.
Integrate ==
    LET n == j.merged + 1 IN
    /\ n \in DOMAIN Episodes
    /\ \A i \in RangeOfEpisode(n) : Ready(i)
    /\ Commit([j EXCEPT !.merged = n, !.phase = IF n = Len(Episodes) THEN "CheckPin" ELSE "Scenes"])

Pin == <<Episodes, [i \in Outcomes |-> Stamp(i)]>>
CheckPin == /\ phase = "CheckPin"
            /\ Commit([j EXCEPT !.cut.pin = Pin, !.phase = "FastForward"])
Master == /\ phase = "Render" /\ active = {4}
          /\ j' = [j EXCEPT !.cut.latest = "release", !.phase = "Assemble"]
          /\ active' = {} /\ UNCHANGED host
NewPreview == /\ phase = "Assemble" /\ j.cut.latest = "release"
              /\ Commit([j EXCEPT !.cut.latest = "dev"])

\* The packager can find mismatched backing files despite a valid export
\* header. Strict mode selects by pin, not the last render's timestamp.
Assemble ==
    /\ phase = "Assemble"
    /\ \E matches, audio \in BOOLEAN :
          IF Strict /\ (~matches \/ (j.brief.voice /\ ~audio)) THEN Stop ELSE
          Commit([j EXCEPT !.phase = "Playback", !.cut.matched = matches,
                           !.cut.selected = IF Strict THEN "release" ELSE j.cut.latest,
                           !.cut.audio = audio])

Artifact == <<j.cut.pin, j.cut.selected, j.cut.audio, j.cut.matched>>
Playback ==
    /\ phase = "Playback"
    /\ \/ Commit([j EXCEPT !.phase = "HandBack", !.cut.watched = Artifact])
       \/ (IF Strict THEN Stop ELSE Move("HandBack"))  \* contact sheet only
       \/ \E i \in Outcomes : Revise(i)

HandBack ==
    /\ phase = "HandBack"
    /\ host' = IF host = "resumed" THEN "sentAfterResume" ELSE "sent"
    /\ UNCHANGED active
    /\ j' \in (IF Strict THEN {[j EXCEPT !.phase = "Released"]}
               ELSE {j, [j EXCEPT !.phase = "Released"]})

Work == \/ (phase = "Intake" /\ Move("Pilot"))
        \/ (phase = "Pilot" /\ Move("Research"))
        \/ Decide \/ Acquire \/ TransientFailure \/ Export
        \/ /\ phase = "Scenes"
           /\ \/ Integrate
              \/ \E i \in Outcomes : TimeScene(i) \/ RoughCut(i) \/ Critique(i) \/ Test(i)
        \/ CheckPin
        \/ (phase = "FastForward" /\ j.cut.pin = Pin /\ Move("Render"))
        \/ (phase = "Render" /\ active = {} /\ Move("DevOnly"))
        \/ Master \/ NewPreview \/ Assemble \/ Playback \/ HandBack

\* Restart reads the durable phase and queue. An interrupted lease returns
\* to Waiting without consuming a creative revision or replaying an approval.
Crash == /\ host = "live" /\ phase \notin Terminal
         /\ host' = "down" /\ active' = {} /\ UNCHANGED j
Resume == /\ host = "down" /\ host' = "resumed" /\ UNCHANGED <<j, active>>
Step == Crash \/ Resume \/ (host \in {"live", "resumed"} /\ Work)
Next == Step \/ (phase \in Terminal /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

\* The scheduler eventually works, reviewers eventually answer, and each
\* external call eventually returns or times out. Disposition need not be success.
Finishes == <>(phase \in Terminal)
Ordered == /\ PlanCoversGoals
           /\ (phase \in {"Export", "Scenes", "CheckPin", "FastForward", "Render",
                          "Assemble", "Playback", "HandBack", "Released"} => Len(j.approvals) = 3)
           /\ \A n \in 1..j.merged : \A i \in RangeOfEpisode(n) : Ready(i)
           /\ (phase = "Released" => j.merged = Len(Episodes))
Authority == /\ \A n \in DOMAIN j.approvals :
                   LET a == j.approvals[n] IN
                   a.gate = n /\ Authorized(a.actor) /\ a.brief = j.brief
             /\ \A i \in Outcomes : j.scenes[i].critic = "Code2Video" => j.brief.remote
Resources == /\ Cardinality(active) <= 1 /\ active \subseteq Waiting
             /\ (host = "down" => active = {})
             /\ j.retries <= MaxRetries /\ j.revisions <= MaxRevisions
LearningOutcomesVerified == phase = "Released" => \A i \in Outcomes : Demonstrated(i)
SceneFirst == \A i \in Outcomes : Ready(i) =>
                 Demonstrated(i) /\ (\A k \in Prerequisites(i) : Demonstrated(k))
TimingVerified == phase = "Released" => \A i \in Outcomes : Timed(i)
EvidenceBound == phase = "Released" => Trusted(j.proof) /\ j.cut.matched /\ j.cut.pin = Pin
ReleaseCut == phase = "Released" => j.cut.selected = "release"
VoiceDelivered == phase = "Released" /\ j.brief.voice => j.cut.audio
PlaybackPassed == phase = "Released" => j.cut.watched = Artifact
ResumeConsistent == phase = "Released" => j.phase = "Released"

\* Negate reachability for TLC witness runs. A violation supplies the trace.
NoRelease == phase # "Released"
NoRecoveryRelease == ~(host = "sentAfterResume" /\ j.revisions > 0 /\ j.retries > 0
                       /\ (\E i \in Outcomes : j.scenes[i].critic = "Code2Video"))
=============================================================================
