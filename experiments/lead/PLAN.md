# Lead-agent comparison (fixed before any run)

Question: does a non-proving lead agent (platform v8) make a team more likely to prove the no-outline goal?

Arms (same goal, same prompts apart from the lead parts):
- lead: platform v8 = v7.4.1 + lead. 3 workers + 1 lead (Haiku). The lead rules on doubts (refute/uphold), withdraws false lemmas (reopening their parent) and posts guidance.
- ctrl: platform v7.4.1. 4 workers.

Common to both: Claude Haiku at medium effort for every agent; framing RS (Anthropic's stop rule + true record); LeanSearch only; budgets 200 checks, 120 probes, 40 searches per run; no replacement agents. A run ends when all its agents have stopped.

Schedule: 8 runs per arm, in batches of 2 lead + 2 ctrl runs launched together (16 agents per batch). Run names L01-L08 and C01-C08.

Primary measure: runs proved (goal verified and the assembled file recompiles on AXLE).
Secondary: minutes to proof; checks; tokens as reported; worker agents that quit before any compile check; doubts raised, refuted, upheld; nodes withdrawn and whether the parent was then re-split.
Test: Fisher's exact test on runs proved, two-sided.
Decision after 8 + 8: report to the user, who decides whether to extend to 20 + 20 (suggested only if the lead arm is clearly ahead).
