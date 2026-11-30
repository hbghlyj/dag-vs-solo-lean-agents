# Checked-doubts comparison (fixed before any run)

Question: does requiring a Lean disproof before a lemma is withdrawn (platform v9) make a team more likely to prove the no-outline goal than the current recommended platform (v7.4.2)?

Motivation, from the lead comparison: in L04 a lead withdrew a true lemma on a worker's wrong doubt; in C06 all four agents quit on the same unchecked doubt (U must be dense), which teammates could read.

Arms (same goal, same prompts apart from the paragraph on doubts and the `disprove` command):
- v9: platform v9 = v7.4.2 + checked doubts. `disprove <node> <file>` proves a lemma false in Lean (1 project check, no claim, may cite only verified nodes); if Lean accepts, the platform withdraws the lemma and reopens its parent. A doubt not backed by a disproof is private: teammates never see it. 4 workers.
- base: platform v7.4.2 (the repo's platform). Doubts are filed apart from the Lean lessons and shown to everyone, with the advice to re-route. 4 workers.

Common to both: Claude Haiku at medium effort for every agent; framing RS (Anthropic's stop rule + true record); LeanSearch only; budgets 200 checks, 120 probes, 40 searches per run; no replacement agents; no lead. A run ends when all its agents have stopped.

Schedule: 8 runs per arm, in batches of 2 v9 + 2 base runs launched together (16 agents per batch). Run names D01-D08 (v9) and B01-B08 (base).

Primary measure: runs proved (goal verified and the assembled file recompiles on AXLE).
Primary test: Fisher's exact test on runs proved, D vs B, two-sided.
Secondary test: D vs the pooled controls B01-B08 + C01-C08 (C runs: v7.4.1, which differs from v7.4.2 only by the statement pre-check), two-sided Fisher.
Secondary measures: minutes to proof; checks; tokens as reported; workers that quit before any compile check; private doubts raised; disproofs submitted and accepted; lemmas withdrawn, and for each whether the withdrawn statement was really false (a disproof is checked by Lean, so it should be); agents whose final message gives a doubt as the reason to stop.
Decision after 8 + 8: report to the user, who decides whether to extend.
