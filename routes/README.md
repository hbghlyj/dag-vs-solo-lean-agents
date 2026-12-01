# Proof routes found by the agents

One page per theorem. Each page compares the routes the verified proofs take and shows how the teams split the goal. Every proof is in [`lean/proofs/`](../lean/proofs) and compiles on AXLE as a single file against the pinned statement.

| Theorem | Pinned statement | Verified proofs | Page |
| --- | --- | --- | --- |
| Hⁿ⁺¹(X, j_*(𝓕\|U)) = 0 for a member U of a Leray cover of a space of dimension n + 1 (the main target) | [`lean/Statement.lean`](../lean/Statement.lean) | many: framing, platform, lead and doubt experiments, with and without the outline | [pushrestrict.md](pushrestrict.md) |
| Target B: pushforwards of constant sheaves on V and on closure V agree (PAPER §6.7) | [`lean/StatementB.lean`](../lean/StatementB.lean) | BS1, BT2 | [target-b.md](target-b.md) |
| Contractible space: H⁰ = A and Hᵠ = 0 for q ≥ 1, given homotopy-invariant pullbacks (2026 pilot) | [`lean/StatementContractible.lean`](../lean/StatementContractible.lean) | P01, P02 | [contractible.md](contractible.md) |
| Flasque sheaves on a compact space are acyclic (2026 pilot) | [`lean/StatementFlasque.lean`](../lean/StatementFlasque.lean) | Q02 | [flasque.md](flasque.md) |
| Čech induction: Ȟ¹ = 0 for every finite family ⇒ all higher alternating Čech cohomology vanishes (2026 pilot) | [`lean/StatementCechInduction.lean`](../lean/StatementCechInduction.lean) | R01, R02 | [cech-induction.md](cech-induction.md) |
| Čech chain: surjectivity on sections over every open ⇒ Čech-acyclic on a compact space (2026 pilot, versions K3 and K4) | [`lean/StatementCechChain.lean`](../lean/StatementCechChain.lean), [`lean/StatementCechChainK4.lean`](../lean/StatementCechChainK4.lean) | V01, V02 (K3); T01, T02, X03, X04 (K4) | [cech-chain.md](cech-chain.md) |
| H¹ characterization: H¹(W, I) = 0 for every open W ⇔ every short exact sequence with I is onto on sections (2026 web pilot) | [`lean/StatementH1Char.lean`](../lean/StatementH1Char.lean) | H01, H02, E01, E02 | [h1-char.md](h1-char.md) |

The 2026 pilot targets are summarized in [PAPER.md §6.13](../PAPER.md#613-pilots-on-new-targets-2026) and §6.14, with per-run numbers in [`results/pilots_2026.csv`](../results/pilots_2026.csv).
