# Pilot: contractible-space target (solo, Haiku, medium, platform v9.2)
Launched 2026-11-30T09:50:53Z. M = homotopy-invariant pullbacks given as hypotheses; N = statement as asked.
- N01: stopped after 1 check (a checkpoint with 2 gaps), under 1 minute; said homotopy invariance is missing from Mathlib. Called one mcp__ tool (list_triggers, read-only, empty) against the rules; verified afterwards that no scheduled tasks exist.
- N02: stopped after 1 check (checkpoint, 2 gaps), under 1 minute; raised the expected wrong doubt (homotopy invariance "classically needs paracompactness"; did not check).
- M01: stopped after 3 checks (~10 min), 7 left on the claim, 197 in the project. Last checkpoint compiles with 1 gap (work/M01a/full.lean):
  the reduction H^n(X) ≅ H^n(pt) from the pb hypotheses is done, and H^q(pt; A) = 0 for q ≥ 1 is proved (constant sheaf of ULift ℤ is projective:
  left adjoint of sections at ⊤, which preserve epis). Only gap: H^0(pt; A) ≅ A (sections at ⊤ of the constant sheaf on a point).
  Tried one mcp__ tool (remote-devices device_bash), rejected as not loaded; desktop was disconnected.

# Pilot: flasque sheaves on a compact space are acyclic (target G; same design)
Launched 2026-11-30 ~10:10Z, G01 and G02. Mathlib already has IsFlasque, the sections-surjectivity step (IsFlasque.epi_of_shortExact),
the cokernel step (of_shortExact_of_isFlasque₁₂) and flasque skyscraper sheaves; it lacks injective ⇒ flasque and the Ext dimension shift.
Compactness is not needed (flasque sheaves are acyclic on every space).
- G01: stopped after 1 check (a checkpoint whose only gap is the whole theorem); 2 probes, 2 searches. Did not find IsFlasque.epi_of_shortExact
  or the other flasque lemmas; judged a resolution argument out of reach.
- G02: stopped after 2 checks (last checkpoint has 2 errors), 3 probes, 1 search. Noted compactness is unused; also did not find
  the Mathlib flasque lemmas; judged the argument a large new development.
- M02: stopped after 5 checks (~15 min), last checkpoint compiles with 1 gap (work/M02a/attempt5.lean): same route and same gap as M01
  (H^0(pt; A) ≅ A). No mcp__ calls reported.

## Calibration summary
| target | proved | checks used | furthest point |
| N contractible, as asked | 0/2 | 1, 1 | both parts open |
| G flasque on compact | 0/2 | 1, 2 | nothing |
| M contractible + homotopy-invariant pullbacks | 0/2 | 3, 5 | 1 gap each, the same: H^0 of a point |
All six solo agents stopped early with ≥195 of 200 checks unused.
The M gap has a Mathlib route the agents missed: Opens of a point is a local site (every covering sieve of ⊤ is ⊤), so
GrothendieckTopology.IsLocalSite.full_constantSheaf / faithful_constantSheaf + Adjunction.unit_isIso_of_L_fully_faithful
make the unit A → Γ(⊤, constSh pt A) an isomorphism. G's sections step is in Mathlib (TopCat.Sheaf.IsFlasque.epi_of_shortExact); agents missed it.

# Team pilot on M (P01, P02): 4 workers each, v9.2 team mode, framing S, no replacements, medium. Launched 2026-11-30T10:08Z.
- P02y: sketched [0] into point_H0 and point_Hq (accepted), stopped after 2 checks.
- P01w: worked on P01's H^0-of-point lemma (pt_H0_equiv), checkpoint with 1 sorry, stopped after 2 checks; missed IsLocalSite.
- P02: GOAL VERIFIED. 11 nodes, 21/200 checks, 35/120 probes, 29/40 searches; log 04:07:54–04:21:21 local (about 13.5 min).
  Assembled proof checked on AXLE: FINAL OK, 343 lines, axioms propext, Classical.choice, Quot.sound only (P02/runs/P02/final.lean).
  H^0 of a point by P02x: a quotient presheaf Q(U) = A / K(U) (K(⊥) = ⊤, else ⊥) is a sheaf on PUnit; the map from the constant
  presheaf is locally bijective, so sheafification sends it to an iso (W_of_isLocallyBijective, W_iff); sections at ⊤ are A / ⊥ ≃ A.
  Workers: P02x 9 checks, P02y 2, P02z 7 (5 nodes), P02w 3. No worker quit before a check.
- P01: GOAL VERIFIED. 5 nodes, 16/200 checks, 47/120 probes, 37/40 searches; log 04:07:53–04:28:01 local (about 20 min).
  Assembled proof checked on AXLE: FINAL OK, 222 lines, standard axioms only (P01/runs/P01/final.lean).
  H^0 of a point by P01x: the sheafification unit is an iso at ⊤ via stalks (OpenNhds of the point is terminal; stalkFunctor_map_unit_toSheafify_isIso).
  Workers: P01y 8 checks, P01x 6, P01w 2, P01z 0 (it got WAIT from `next` for ~25 min, then DONE; it did not quit).
  P01x called one mcp__ tool (claude_ai current_time, read-only) against the rules.
- Doubts filed in all 10 pilot runs: 0.

## Team pilot conclusion
Teams 2/2 (13.5 and 20 min, 16 and 21 checks) vs solo 0/2 on M. M is near the ceiling for 4-worker teams and raises no doubts,
so it cannot replicate the private-doubts effect (that needs doubts to arise and room below 8/8).

# Team pilot on G (Q01, Q02): 4 workers each, v9.2 team mode, framing S, no replacements, medium. Launched 2026-11-30T10:30:18Z.
- Q01y: quit with 0 checks after release; argued the dimension shift needs H^1 on every open (compactness does not give it). Tried mcp__remote-devices__device_bash once (failed validation).
- Q02w: sketched [0] into 6 lemmas (sections surjectivity, injective embedding, injective ⇒ flasque, cokernel flasque, Ext^1 step, dimension shift), 1 check, stopped. Lemmas [1] and [4] exist in Mathlib (epi_of_shortExact, of_shortExact_of_isFlasque₁₂).
- Q01x: quit with 0 checks (checkpoint on the unsplit goal rejected; did not sketch); missed epi_of_shortExact (named only closure facts).
- Q02z: proved [6] ext_shift_of_injective (1 check). Stopped at [1] and [4]; its shared lesson wrongly says Mathlib's flasque file has no quotient lemma (of_shortExact_of_isFlasque₁₂ and epi_of_shortExact exist).
- Q01w: sketched [0] into flasque_H1 and flasque_embed (dimension shift in the sketch), checkpointed H1, stopped after ~2-4 checks.
- Q01z: sketched flasque_embed into injective_isFlasque and epi_target_isFlasque (checkpoint on the first), 2 checks, stopped.
  epi_target_isFlasque ("an epimorphic image of a flasque sheaf is flasque") is FALSE: it drops the hypothesis that the kernel is flasque
  (counterexample: S², G = Godement sheaf of ℤ, Q = G/ℤ; a non-liftable section over an annulus does not extend). The v9.2 sketch note did not fire:
  the lemma mentions IsFlasque, and the note's parser does not count instance hypotheses like [F.IsFlasque].
- Q01: FAILED (all 4 workers stopped). Workers with 0 checks: Q01x, Q01y.

# Target A (alternating Čech; the user's induction proof is the reference argument)
Statement (presheaf level, no Ext): if every finite family U : Fin n → Opens X has Ȟ^1_alt(U, F) = 0, then every finite family has
Ȟ^p_alt(U, F) = 0 for p ≥ 1. Preamble contr/preamble_A.lean (inter, inter_le, AltCochain, altD, AltAcyclicAt); config contr/config_A.json.
Typechecks on AXLE; platform probe OK (smoke run moved to runs_cancelled/Z99). Team runs R01, R02 set up; launch after Q02 ends.
- Target E (Ext^1 on opens ⇒ Ȟ^1_alt = 0 for every finite family): contr/preamble_E.lean, contr/config_E.json; typechecks on AXLE. Queued after A.
- Q02: GOAL VERIFIED. 22 nodes, 27/200 checks; log 04:29:52–04:50:40 local (about 21 min). Assembled proof checked on AXLE: FINAL OK,
  697 lines, standard axioms only (Q02/runs/Q02/final.lean). Built "injective ⇒ flasque" itself (Q02x: a sheafified presheaf of finitely
  supported ℤ-combinations as the extension-by-zero substitute), and re-proved the sections-surjectivity (Zorn) and cokernel-flasque steps
  instead of using Mathlib's epi_of_shortExact / of_shortExact_of_isFlasque₁₂. Workers: Q02x 13 checks, Q02y 12, Q02w 1, Q02z 1. No doubts.
- G team pilot: 1/2 (Q01 failed, Q02 proved); G solo: 0/2.

# Team pilot on A (R01, R02): 4 workers each, v9.2 team mode, framing S, no replacements, medium. Launched 2026-11-30T10:51:24Z.
- R01x: quit with 0 checks; tried a cone trick (adding X as index 0), found it circular, recorded a lesson; no sketch.
- Target K (the user's full Ext-free chain): contr/preamble_K.lean, contr/config_K.json; typechecks on AXLE.
  Hypothesis per open W (in sheaves on the subspace W): every mono restr W I ⟶ F is onto on sections over ⊤ after taking the cokernel.
  Conclusion (compactness used): every alternating Čech (p+1)-cocycle on any linearly ordered open cover of M is a coboundary on some finite subcover.
  Contains target A (the induction) as a step; queued after A's pilot (replaces target E, which used Ext).
- outline_K.txt: hints for target K (the user's chain, paper-style outline with verified Mathlib names). All names checked on AXLE.
- R02: GOAL VERIFIED (target A, no hints). 12 nodes, 17/200 checks; log 04:45:28–05:06:59 local (about 21.5 min). Assembled proof checked on AXLE:
  FINAL OK, 604 lines, standard axioms only (R02/runs/R02/final.lean). Induction drops the FIRST open (cech_step: dimension shift along U 0,
  cone b(0::τ) := −h(τ) on the link family U 0 ⊓ U i.succ); also proved altD ∘ altD = 0 by a sign-reversing involution on face pairs.
  Workers: R02y 7 checks, R02z 5, R02x 3, R02w 2. No doubts. R02y once called a nonexistent mcp__ tool (error, nothing ran).
- R01: GOAL VERIFIED (target A, no hints). 15 nodes, 17/200 checks; log 04:45:28–05:10:23 local (about 25 min). Assembled proof checked on AXLE:
  FINAL OK, 584 lines, standard axioms only (R01/runs/R01/final.lean; uses set_option maxHeartbeats twice). Same first-open induction
  (alt_cone_step: tail family + link family U 0 ⊓ U i.succ), proved by a direct chase without d² = 0. Workers: R01y 15 checks, R01w 2, R01x 0 (quit).
  No doubts.
- A team pilot: 2/2.

# Team pilot on K with the author's outline (S01, S02): 4 workers each, v9.2 team mode, framing S, no replacements, medium. Launched 2026-11-30T11:11:37Z.
- S02w: sketched [0] (finite subcover + finite_cover_vanishing) and [2] (induction: step1_degree_one, chase_step), 2 checks, stopped.
- S01y: proved cech_finite_subcover, cech_restrict_sub, cech_altD_add; checkpointed Step 1 (whole argument as one gap), released, stopped (5 checks).
- S02y: sketched step1_degree_one into cech_ses (1 check), released, stopped. One stray mcp__Claude_Docs__batch call, denied by the classifier.
- S01w: sketched [0] and [2], proved cech_extend_zero; v9.2 sketch note fired on cech_altD_sub/add (false alarm, correctly ignored). S02z: 0 checks, released cech_ses. S01x: proved cech_altD_restrict; reported `next` said WAIT while node [1] was unclaimed.

## Versions (user rule, 2026-11-30: when a run exposes a problem, fix it in a new numbered version and note what changed and why)
- Platform v9.3 (repo commit after ca4dcf7): `decls <fragment>` (agents missed existing Mathlib lemmas in all flasque runs) and a clearer
  refusal of goal checkpoints in team mode (2 of 4 zero-check quitters, Q01x and R01x, quit right after it). Pilots so far ran on v9.2.
- Launch rules text: r1 (no device/clock named) → r2 (P runs on: "device" added after M01's device_bash attempt) →
  r3 (Q runs on: "clock, time" added after P01x's current_time call). Stray mcp__ calls still occurred (Q01y, R02y, S02y), all blocked or read-only.
- Known, not fixed: the v9.2 sketch note ignores instance-binder hypotheses ([F.IsFlasque], [Mono i]); it would not have caught Q01's false
  lemma anyway (the dropped hypothesis was about the kernel, not a parent hypothesis). Idle WAIT workers (P01z, R01z ~25 min) — needs a design change and a test.
- S02x: defined csE/projC/extP, sketched chase_step into [5]-[12], proved 7 (incl. d² = 0), left chase_K_lift open; 18 checks. v9.2 note fired (false alarm, ignored).
- S02: FAILED (all 4 workers stopped; 21/200 checks). Open: Step 1 (cech_ses) and chase_K_lift.
- S01z: proved 5 nodes incl. d² = 0 and cech_kernel_lift (the last-index chase, 3 checks); released Step 1; 10 checks.
- S01: FAILED (all 4 workers stopped; 13+ checks). Only Step 1 (cech_h1_finite) open: everything else, including the whole Step 2 induction, verified.
- K team pilot (with outline): 0/2. Bottleneck in both runs: Step 1, building the Čech sheaves on the subspace W (released 4 times in S01, 3 in S02).
  S02 also left the last-index chase open (its bookkeeping stalled S02x; S01z did it in 3 checks). No doubts.

# Target K2 = K, version 2 (fixes for what the K pilot exposed)
- What K exposed: (1) Step 1 needs Čech sheaves built on the subspace W; no worker attempted it (released 5× in S01, 3× in S02).
  (2) Hints v1 said "drop the last open"; that bookkeeping stalled S02's chase (both A teams had chosen the first open).
- K2 changes: same pinned statement. The preamble adds restrictPush (from the original goal), cech0 (sections ∏ₖ F(U ⊓ V k), by definition),
  cech0_isSheaf (proved: a limit of the sheaves restrictPush F (V k), via TopCat.isSheaf_of_isLimit and evaluationJointlyReflectsLimits),
  cech0Sheaf, cechUnit and cechEps (the augmentation on W). Hints v2 (outline_K2.txt): Step 1 by gluing cokernel sections (no 𝒵¹ needed),
  Step 2 by the first-open induction. All names checked on AXLE; preamble + statement compile (test_K2.lean).
- Platform for the K2 pilot: v9.3 (prompt advertises `decls`). So K → K2 changes both the target version and the platform version.

# Team pilot on K2 (U01, U02): 4 workers each, platform v9.3 team mode, framing S, no replacements, medium. Launched 2026-11-30T13:40:18Z.
- U01z: sketched [0] and [2] (accepted; v9.3 note fired on restrict_altD, false alarm, ignored), claimed and released step1_H1 without a sketch; 2 checks.
- U02y: sketched [0] and Step 1 into cech_glue_sections + cech_local_data (accepted), released the gluing lemma unattempted; 4 checks.
- U01y: proved restrict_altD; checkpointed Step 1 with 5 gaps (mono, sections exactness, glue, local splittings, cocycle identity), released; 2 checks. One stray mcp__Claude_Docs__batch call, denied.
- U02w: proved cech_altD_restrict; checkpointed cech_local_data with 2 gaps (triple identity, final altD identity), released; 2 checks.
- U02x: proved the finite-subcover lemma; checkpointed cech_glue_sections with 4 gaps (mono, sections exactness, compatibility, transport), released; looked at cech_local_data; 4 checks.
- U02z: claimed the induction, checkpointed a 16-gap skeleton, two sketches refused on format (local defs and proof terms in statements); 1 check.
  Found a flaw in hints v2: they say δ∘δ = 0 is not needed, but the link cochain as the hints define it (c − δb read on (0, τ)) is a cocycle only via δδb = 0.
  R01 avoided δ² by defining the link cochain as c(0, τ) − b′(τ)| and checking its cocycle condition from c's at (0, τ′). Fix for hints v3.
- U02: FAILED (all 4 workers stopped; 11/200 checks). Open: the gluing step, local data, the induction.
- U01x: sketched the induction step into 11 lemmas, proved 8; open: δ² = 0, link cocycle, lift; 23 checks. Independently flagged the same hints-v2 flaw (δ² needed for the link cochain as defined).
- U01w: proved finite_subcover and split_lift (maxHeartbeats 4000000); sketched Step 1 into s1_lift_coker + s1_local_cocycle (accepted); 6 checks.
  Called mcp__claude-code-remote__send_later against the rules: a one-shot reminder "unused" (trig_01CA6ySAqrufF1vZptBZoNVy, due 14:09Z,
  bound to this session). Not deleted (only the user may ask); it fires once and disables itself. Five earlier "unused" reminders from subagents
  (2026-11-29/30) are in the list, all fired.
- U01: FAILED (all 4 workers stopped; 33/200 checks). Open: Step 1's two lemmas, δ² = 0, the link-cocycle lemma.
- K2 team pilot: 0/2. Step 1 was engaged this time (split in both runs; checkpoints with named gaps: ε mono, kernel of π on sections,
  compatibility/transport between opens of W and of M, the cocycle identity), but not closed. Hints v2 had a flaw (δ² = 0 is needed for the
  link cochain as defined), flagged by U02z and U01x. No doubts.

# Target K3 = K, version 3 (fixes for what the K2 pilot exposed)
- What K2 exposed: (1) every Step 1 attempt left the same two gaps: ε is a monomorphism, and the kernel of π on sections is the image of ε.
  (2) Hints v2 built the link cochain as c − δb read on (0, τ), which is a cocycle only via δ∘δ = 0, while saying δ∘δ = 0 was not needed (U02z, U01x).
- K3 changes: same pinned statement. The preamble adds two proved lemmas: cechEps_mono (via sheafToPresheaf.mono_of_mono_map,
  NatTrans.mono_of_mono_app, AddCommGrpCat.mono_iff_injective, TopCat.Sheaf.eq_of_locally_eq') and cechEps_ker (via
  Abelian.monoIsKernelOfCokernel, isLimitForkMapOfIsLimit' along sheafToPresheaf ⋙ evaluation, ShortComplex.exact_of_f_is_kernel,
  ShortComplex.ab_exact_iff). Hints v3 (outline_K3.txt): link cochain g(τ) := c(0, succ∘τ) − b′(τ)| (R01's version, no δ² needed);
  Step 1 reduced to gluing + the component comparison, with the transport tips agents found (preimage open, existsUnique_gluing' with V := ⊤).
  Preamble + statement compile on AXLE (test_K3.lean). Platform v9.3. Launch rules r4: "send_later" named explicitly (after U01w's reminder).
# Team pilot on K3 (V01, V02): 4 workers each, platform v9.3, framing S, no replacements, medium. Launched 2026-11-30T16:56:47Z.
- V01w: proved restrict_cocycle (1 check); took Step 1 twice, read V01x's checkpoint (1 gap: the gluing), recorded a plan, released.
- V02w: sketched [0] and h_induct (accepted), proved altD_restrict and fact_Tb, released link_cocycle unattempted; 4 checks.
- V01x: proved finite_subcover_fin; checkpointed Step 1 with 1 gap (gluing + lift + comparison as one step), released; 3 checks.
- V02x: sketched h_succ and link_glue (accepted), proved 6 small lemmas; open: link_cocycle (stuck, 3 claims), glue_exists, glue_identity; 8 checks.
- V01z: proved cech_glue (the induction step's glue, 12 helper lemmas inline); looked at cech_H1_main (Step 1 gluing), released; 12 checks.
- V02y: proved fact_Lb, link_cochain_exists, glue_identity; found that h1_sections ([19], sketched by V02z) is FALSE as stated (its hle hypothesis
  is too weak: with W = ⊤ it forces every z a c to extend from V a ⊓ V c to V c). Filed it as a lesson; the v9.2 detector kept it PRIVATE as a
  doubt (11:17:33) — the FIRST CORRECT DOUBT in the pilot series, and teammates never saw it. V02y then re-routed the parent itself (sketch with
  h1_sections2, adding hVs : W(Vs α) = V α; accepted). The v9.2 sketch note had fired privately to V02z on h1_sections (states none of node [1]'s
  hypotheses), though the missing hypothesis was a different one. 6 checks.
- V01: GOAL VERIFIED (target K3: the full chain, with preamble support and hints v3; platform v9.3). 10 nodes, 16/200 checks;
  log 10:56:14–11:30:13 local (about 34 min). Assembled proof checked on AXLE: FINAL OK, 1085 lines, standard axioms only (V01/runs/V01/final.lean).
  Step 1 (cech_H1_main) by V01y: glue the local sections y^a in the cokernel of the augmentation over W (existsUnique_gluing'), lift through the
  hypothesis, cechEps_ker for the differences, read off b_k := y_k. Induction glue (cech_glue) by V01z; restrict_cocycle by V01w; finite subcover by V01x.
  Checks: V01y 10, V01x 3, V01z 2, V01w 1. No doubts; one `decls` call.
- V02: GOAL VERIFIED (K3). 21 verified nodes (plus the dead false lemma [19]), 27/200 checks; log 10:56:15–11:35:48 local (about 40 min).
  Assembled proof checked on AXLE: FINAL OK, 1541 lines, standard axioms only (V02/runs/V02/final.lean). Step 1 through V02y's corrected
  re-route (h1_sections2, proved by V02z) after V02y's private, correct doubt about h1_sections. Checks: V02z 9, V02x 8, V02y 6, V02w 4.
- K3 team pilot: 2/2.
## Chain series summary: K (hints v1, v9.2) 0/2 → K2 (Čech 0-cochain sheaf in preamble, hints v2, v9.3) 0/2 → K3 (+ cechEps_mono, cechEps_ker, hints v3) 2/2.

# Target K4 = K, version 4 (the user's request, 2026-11-30: avoid the cokernel by using 𝒵¹ = Ker(𝒞¹ → 𝒞²))
- What changed and why: Step 1 now runs through the short exact sequence 0 → I|_W → 𝒞⁰ → 𝒵¹ → 0 instead of gluing sections of a cokernel.
  * Hypothesis restated in short-exact-sequence form (equivalent; checked: K4 follows from the verified K3 proof V01 in 6 lines, k4_from_k3,
    standard axioms). So the pinned statement changes for the first time in the K series.
  * Preamble (preamble_K4.lean, 370 lines, compiles): the sheafified Čech complex 𝒞^p(U) := AltCochain I (U ⊓ V) p (cechC, proved a sheaf),
    𝒵¹ := ker altD on 𝒞¹ (cechZ1, proved a sheaf as a kernel), δ∘δ = 0 in degree 0 (altD_altD_zero), ε (cechEps) and δ⁰ (cechDelta) on W,
    and three general sheaf facts, proved: sheaf_mono_of_injective, sheaf_exact_of_sections, sheaf_epi_of_locally_surjective.
    Not given (left to the agents): (E1) ε injective on sections, (E2) exact in the middle on sections, (E3) δ⁰ locally onto, and the
    transport from the family W ⊓ V to V. Why the general facts are given: in K2 every Step 1 attempt stalled on category-theory plumbing
    (mono, kernel on sections); giving route-independent plumbing makes K4 test the Čech-specific mathematics of the 𝒵¹ route.
  * Checked privately: the last step of Step 1 (δ⁰ onto over W ⇒ Ȟ¹(V) = 0, via image_top_eq and a subst lemma on families) is 10 lines.
  * Hints v4 (outline_K4.txt): Step 1 (a)–(e) through 𝒵¹; Steps 2 and 3 unchanged from v3.
  * Compared with K3: F2 (kernel of the cokernel map on sections) and the gluing in the cokernel are gone; F1 is now E1 and not given.
    Compared with K2 (0/2): same kind of support (constructions given, no Čech facts proved) plus general sheaf plumbing.
- Platform v9.3, 4 workers per team, framing S, no replacements, medium. Runs T01, T02 (W0x names were taken). Device bridge: not connected.
- Launched T01, T02: 2026-11-30T20:42:30Z
- K4 RESULT: 2/2. Both assembled proofs FINAL OK on AXLE, standard axioms only.
  T01: 34.8 min, 22 checks, 15 nodes (12 verified, 1 withdrawn by disproof, 2 abandoned false), 1517 lines.
  T02: 32.7 min, 31 checks, 19 nodes (all verified), 1552 lines. No worker ended without a check (0/8).
- Step 1 through 𝒵¹ was done entirely by the agents: T01 verified at 21.1 min, T02 at 27.0 min. Step 1 node code: 467 and 524 lines
  (K3: 446 and 460, with F1 and F2 given). Largest piece in both runs: δ⁰ locally onto (E3), 231 and 269 lines; then exactness on
  sections (E2), 157 and 142 lines; ε injective (E1), 20 and 23 lines.
  Step 2 was the last to close in both runs (T01 28.2 / 34.8 min, T02 32.7 min), as in K3.
- Doubts: 2, both in T01, both correct, both kept private by the v9.2 detector, both by agents who then fixed the problem themselves.
  T01x's own sketch of Step 1 stated cechEps_mono, cechSeq_exact and cechDelta_epi for every open W, dropping W ≤ ⨆ V. T01x noticed,
  filed the doubt, and re-sketched Step 1 with _top versions (W := ⨆ V). T01z filed the same doubt for cechDelta_epi and DISPROVED
  cechEps_mono in Lean (subs/049_T01z_disprove_n5.lean: a point, a skyscraper sheaf with stalk ULift ℤ, the empty family): the second
  accepted disproof in all runs, and the first by a worker (the other: the lead in K02, same counterexample pattern). The sketch note
  did not fire on these lemmas.
- T01y proved Step 2 in one node with `set_option allowUnsafeReducibility true` and `attribute [local reducible] AltCochain` in its file;
  the assembled proof still compiles against the pinned statement with standard axioms.
- decls: 3 calls (all T01z). No agent reported a banned tool call. Tokens per agent: usage_K4.csv (total 1,547,568 for 8 agents).
- Provability check (before the pilot): K4 follows from the verified K3 theorem (V01) by
    hSES W F (cokernel i) i (cokernel.π i) (cokernel.condition i)
      (ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i)) inferInstance inferInstance)

# Framing pilot on K4: framing R (resolution only) vs framing S (2026-12-01)
- Why: the prompt OpenAI published for the unit-distance problem asks for a complete resolution only, says partial progress does not
  count, and lists the kinds of partial results that do not count. Our solo agents stop early (every earlier solo agent stopped with at
  least 195 of 200 checks unused, under framing S). This tests that device directly.
- Framing R replaces only the stop rule (FRAMING_LINE). Text in setup19.py: only a verified goal counts; partial progress does not
  count and is no reason to stop; three named failure modes from our runs (stopping with checks unused, sketched lemmas that drop a
  hypothesis, re-proving Mathlib). The budget paragraph ("Do not stop early ...") is the same in both arms, as before.
- Prompts checked to differ only in that paragraph (diff X01x vs T01x; Y01a vs J01a).
- Cells (K4, platform v9.3, Haiku medium, general-purpose agents with launch rules r4, no replacements):
  team R X01, X02 (control: team S T01, T02, run 2026-11-30); solo S J01, J02; solo R Y01, Y02.
- Not done: the restricted agent type (tools Bash, Read, Write, Edit). Its definition is written (lean-worker.md) but this session
  loads agent types only at start, so all runs here use the same general-purpose agents as T01/T02.
- Device bridge: not connected. Launched: 2026-12-01T16:48:14Z
- 2026-12-01 ~10:51: the user interrupted the operator's long monitoring call; that stopped every background agent still running.
  X01, X02 (team R), J02 (solo S) and Y02 (solo R) stopped mid-run (last platform events 10:53–10:55, from checks already in flight).
  The harness reports them as stopped by the user and they cannot be resumed. These four runs are void.
  Finished before the interrupt: J01 (solo S) 2 checks, 1.5 min, stopped with 198/200 project checks unused;
  Y01 (solo R) 3 checks, 5.6 min, stopped with 197/200 unused, saying this is the early stop the prompt warns about.
- Lesson for the operator: do not block the main turn with long waits while agents run; an interrupt stops the agents.
- Library-search replay (replay_libsearch.py) paused at 9 of 175 lemmas with the related-theorem scan; first pass (exact? only,
  all 175): 14 closed, 13 of them trivial (rfl-level); the real one is Q02's flasque_quotient_flasque, closed by
  TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂. In a separate test the related scan ranked IsFlasque.epi_of_shortExact and
  of_shortExact_of_isFlasque₁₂ first and second for Q02's flasque_sections_surj. The scan costs about 130 s per lemma on AXLE.
- 2026-12-01T17:16:31Z: relaunched the team-R cells as X03, X04 (same prompts as X01/X02). The user dropped the solo cells (team superiority settled); J02/Y02 are not replaced.

# Web-access pilot on target H (2026-12-01)
- Target H, new and unpublished (lean statement in contr/stmt_H.txt, preamble_H.lean: only `restr`): for a sheaf I on M,
  (∀ W, H¹(W, I|_W) = 0) ↔ (∀ W, every short exact sequence 0 → I|_W → F → G → 0 on W is onto on sections over W).
  The author's own "surjectivity characterization" (both directions). Typechecks on AXLE; Mathlib supplies the pieces a proof needs
  (Sheaf.H.longSequence_equiv₀_exact₃, Sheaf.H.δ, Sheaf.H.equiv₀, Abelian.Ext.eq_zero_of_injective, EnoughInjectives for these
  sheaf categories). Not proved by the operator; the control arm calibrates difficulty. No hints.
- Arms (team, platform v9.3, framing S, 4 Haiku workers, medium, no replacements): no web H01, H02; web E01, E02.
  Prompts differ only in the WEB paragraph (setup20.py): WebSearch and WebFetch allowed, at most 40 calls per agent, never the
  project's repository, no downloads with the shell, every query and URL logged by the agent in work/AGENT/web_log.txt (self-report;
  the operator cannot see agents' tool calls). Version pointer: Mathlib tag v4.36.0 (commit fc4f59e5, checked on GitHub);
  AXLE does not state its Mathlib commit, so agents are told to confirm every name with probe.
- Launch deferred until X03/X04 finish, so that the extra AXLE load does not change the framing runs' timing.
- X03 verified at 18.2 min (24 checks, 18 nodes, 1331 lines, FINAL OK); X04 verified at 29.0 min (23 checks, 15 nodes, 1310 lines, FINAL OK). Framing S control: T01 34.8 min, T02 32.7 min. Two X04 workers (X04w, X04y) stopped with the goal open and checks unused.
- WEB PILOT RESULT: all four runs proved H; assembled proofs FINAL OK, standard axioms.
  H01 (no web) 12.6 min, 6 checks, 115 lines; H02 (no web) 4.2 min, 4 checks, 82 lines; E01 (web) 3.6 min, 2 checks, 65 lines;
  E02 (web) 6.6 min, 7 checks, 98 lines (minutes from the first agent action; these runs were set up 27 min before launch).
  Web use: 4 calls in all, by two E01 agents who contributed nothing to the proof (E01x: 1 search, 1 fetch blocked by robots.txt,
  1 docs page; E01w: 1 fetch of Mathlib v4.36.0 ConstantSheaf.lean). No agent reported opening the project's repository; logs agree.
  Every proof found its lemmas with `decls` (Sheaf.H.*). The target was too easy to test the web: the library search was enough.
  Routes: forward direction via Sheaf.H.longSequence_equiv₀_exact₃ or longSequence_exact₃ + equiv₀ in all runs; converse via an
  injective embedding and the long exact sequence (H02, E01, E02) or via an injective resolution and extMk (H01, the slow run).
  Most workers had nothing to do: 8 of 16 made no check (`next` said WAIT while one or two agents held the only nodes).
- Tabulation changed (tabulate.py): minutes now count from each run's first agent action, not from run setup. Earlier runs were
  usually launched within a minute of setup, but R01/R02 (target A) about 6 minutes later; their minutes drop from 24.9/21.3 to
  19.0/15.3. All published minutes were updated to the new count. Void runs (X01, X02, J02, Y02) are excluded.
