# Lead with checked doubts vs no lead (fixed before any run)

Question: on top of private doubts and Lean-checked withdrawals (v9.1), does a non-proving lead agent that refutes doubts and writes guidance, but cannot withdraw anything, make a team more likely to prove the no-outline goal?

Arms (same goal; prompts identical apart from the lead parts):
- v10: platform v10 = v8's lead on v9.1. 3 workers + 1 lead. A worker's doubt goes to the lead only; the lead can `refute` it (then every worker sees it with the correction), `guide`, `watch`, `probe` and `disprove`; it has no `uphold` or `withdraw`. It may point out a hypothesis a lemma dropped, so that workers re-route.
- v9.1: 4 workers, no lead. Doubts private; `disprove`; the re-route advice in the prompt and in the doubt reply.

Common to both: Claude Haiku at medium effort for every agent including the lead; framing RS (Anthropic's stop rule + true record); LeanSearch only; budgets 200 checks, 120 probes, 40 searches per run; no replacement agents. A run ends when all its agents have stopped.

Schedule: 8 runs per arm, in batches of 2 v10 + 2 v9.1 runs launched together (16 agents per batch). Run names K01-K08 (v10) and W01-W08 (v9.1).

Primary measure: runs proved (goal verified and the assembled file recompiles on AXLE).
Primary test: Fisher's exact test on runs proved, K vs W, two-sided.
Secondary: minutes to proof; checks; tokens; workers that quit before any compile check; doubts raised; doubts the lead refuted; disproofs submitted and accepted; re-routes (a node given a second route after a lemma below it was doubted or stuck); guidance notes, and any guidance that called a true statement false.
Decision after 8 + 8: report to the user.
