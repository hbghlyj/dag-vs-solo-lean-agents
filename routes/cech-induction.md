# Proof routes found by the agents: the Čech-induction target

**Statement** ([`lean/StatementCechInduction.lean`](../lean/StatementCechInduction.lean)). For a presheaf F of abelian groups on a space X: if every finite family of opens `U : Fin n → Opens X` has vanishing first alternating Čech cohomology (every 1-cocycle is a coboundary), then every finite family has vanishing alternating Čech cohomology in every degree ≥ 1. The preamble defines the alternating complex on strictly increasing tuples (`AltCochain`, `altD`, `AltAcyclicAt`). The statement and the reference argument (a Mayer–Vietoris induction that drops the last open) come from the project's author; the prompt gave no proof.

**Runs.** This was a calibration pilot (November 2026; [PAPER.md §6.13](../PAPER.md#613-pilots-on-new-targets-2026)). It used platform v9.2, Haiku at medium effort, no recorded result in the prompt, and no outline. Both team runs proved it. No agent filed a doubt.

| Run | Arm | Proved | Minutes to proof | Compile checks | Nodes |
| --- | --- | --- | --- | --- | --- |
| [R01](../lean/proofs/cech-induction/R01.lean) | team, 4 workers | yes | 24.9 | 17 | 16 |
| [R02](../lean/proofs/cech-induction/R02.lean) | team, 4 workers | yes | 21.3 | 17 | 12 |

Both assembled proofs compile on AXLE against the pinned statement, and `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`. R01 uses `set_option maxHeartbeats` twice.

## The route (both runs)

Both teams found the same induction, and it differs from the author's: they drop the **first** open instead of the last. For a family U of size n + 1, the tail family is U ∘ `Fin.succ` and the link family is (U 0 ⊓ U (i + 1)), both of size n. Tuples that start at index 0 are written with `Fin.cons 0`, which avoids the casts between equal opens that the last index needs.

For a cocycle c of degree p + 2:
1. Its restriction to the tuples that avoid 0 is a cocycle of the tail family, so by induction it is δ of some b′.
2. Extend b′ to the whole family (by zero on the tuples that contain 0).
3. What remains, c − δb, vanishes off the tuples starting at 0. Read on those tuples, it is a cocycle of the link family of degree p + 1 ≥ 1, so by induction it is δh.
4. The cochain with value −h(τ) on (0, τ) and 0 elsewhere (the "cone") then gives c = δ(b + cone).

Degree 1 is the hypothesis, and the empty family is trivial.

## Differences between the runs

- **R02 (12 nodes)** split the step into lemmas about cochains: restriction to the tail commutes with δ (`cech_altD_succ`), δ is additive, extension of tail cochains (`cech_restr_surj`), and the cone lift (`cech_lift_prefix`, about 230 lines). It also proved δ ∘ δ = 0, with a fixed-point-free sign-reversing involution on pairs of face indices, (k, l) ↦ (l, k − 1) if l < k and (l + 1, k) otherwise (`cech_pair_involution`, with `Finset.sum_involution`).
- **R01 (15 nodes)** did the step as one direct chase (`alt_cone_step`) without needing δ ∘ δ = 0. It glued the tail primitive and the link primitive into one cochain with a case split on whether a tuple avoids 0 (`alt_split_exists`, `alt_case_split`), using a dozen small lemmas about intersections of tuples.

## How the teams split the goal

| Run | Nodes (by worker) |
| --- | --- |
| R01 | sketch of the goal and 13 of the lemmas by R01y; `alt_cone_step` and `alt_split_exists` by R01w. R01x quit before any check; R01z waited for the whole run. |
| R02 | sketches of the goal, the step and δ ∘ δ = 0 by R02z; `cech_lift_prefix` and two small lemmas by R02y; `cech_restr_surj` and `cech_pair_involution` by R02x; `cech_base` and `cech_face_value` by R02w |
