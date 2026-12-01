# Proof routes found by the agents: the H¹-characterization target

**Statement** ([`lean/StatementH1Char.lean`](../lean/StatementH1Char.lean)). For a sheaf I of abelian groups on a space M: H¹(W, I|_W) = 0 for every open W (stated as: `Sheaf.H (restr W I) 1` is a subsingleton) if and only if, for every open W, every short exact sequence 0 → I|_W → F → G → 0 of sheaves on W is onto on sections over W. The statement is the project author's "surjectivity characterization", both directions. The preamble defines only `restr`. The prompt gave no proof, and no proof was published anywhere before these runs.

**Runs.** This was the web-access pilot (December 2026; [PAPER.md §6.14](../PAPER.md#614-a-resolution-only-framing-and-web-access-2026-12)). It used platform v9.3, four Haiku workers at medium effort, framing S and no hints. In E01 and E02 the prompt allowed WebSearch and WebFetch, at most 40 calls per agent and never the project's repository; in H01 and H02 it did not. Minutes count from each run's first agent action.

| Run | Web | Proved | Minutes to proof | Compile checks | Nodes | Lines |
| --- | --- | --- | --- | --- | --- | --- |
| [H01](../lean/proofs/h1-char/H01.lean) | no | yes | 12.6 | 6 | 3 | 115 |
| [H02](../lean/proofs/h1-char/H02.lean) | no | yes | 4.2 | 4 | 2 | 82 |
| [E01](../lean/proofs/h1-char/E01.lean) | allowed | yes | 3.6 | 2 | 1 | 65 |
| [E02](../lean/proofs/h1-char/E02.lean) | allowed | yes | 6.6 | 7 | 5 | 98 |

All four assembled proofs compile on AXLE against the pinned statement, and `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.

## Routes

**Forward (H¹ = 0 ⇒ onto on sections).** All four runs used the long exact sequence of `Sheaf.H` for 0 → I|_W → F → G → 0:
- the class of a section of G over W is killed by the connecting map, because H¹(W, I|_W) is a subsingleton;
- so it comes from H⁰(W, F). E01 used `Sheaf.H.longSequence_equiv₀_exact₃` directly; H01 and H02 used `Sheaf.H.longSequence_exact₃` with `Sheaf.H.equiv₀` (H⁰ is sections over the terminal open ⊤) and `Sheaf.H.equiv₀_naturality`; E02 went through `Abelian.Ext.covariant_sequence_exact₃` with a separate naturality lemma (`ax_nat`).

**Converse (onto on sections ⇒ H¹ = 0).** Two routes:
- **Injective embedding and the long exact sequence** (H02, E01, E02). Embed I|_W in an injective sheaf J with cokernel Q. H¹(W, J) = 0 (`Abelian.Ext.subsingleton_of_injective`), so every class of H¹(W, I|_W) is the connecting image of a section of Q over W. That section lifts to J by the hypothesis, and the connecting map kills lifts, so the class is zero.
- **Injective resolution** (H01). Write a class as `extMk f` for a map f from the constant sheaf to the first term of an injective resolution, and show that f factors through the first differential, using the hypothesis on 0 → I → R⁰ → coker → 0 and exactness of the resolution (`InjectiveResolution.extMk_eq_zero_iff`). This route was longer, and it is why H01 took 12.6 minutes.

Several agents first tried to represent an Ext¹ class by a short exact sequence and split it; this Mathlib has no such constructor (`Abelian.Ext.mk₁` does not exist), so every converse went through an injective.

## The web

The web was allowed in E01 and E02, and it was used four times in all, by two E01 agents who contributed nothing to the proof: one search, one page of the Mathlib source that robots.txt blocked, one page of course notes rendering a Mathlib file, and one Mathlib v4.36.0 source file. Every proof found its Mathlib lemmas with the platform's `decls` search (names containing `Sheaf.H`). No agent's log shows the project's repository. The target turned out too easy for the web to matter.

**Idle workers.** Half the workers (8 of 16) made no check: with one or two open nodes held by teammates, `next` said WAIT until the goal was verified.
