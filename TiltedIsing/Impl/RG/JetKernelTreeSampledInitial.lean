-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeSampledPositive
public import TiltedIsing.Impl.RG.JetKernelTreeInitialSubfamily
import Mathlib.Tactic

/-! # Initial-subfamily estimate with a supplied sampler

This is the positive reduced-tree bound of Theorem 5.17 [`thm:conditional-renormalized-trees`].
The sampler is shared by ordinary and occurrence-marked trees.
The trimming estimate must be supplied at the chosen flow constants. -/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The positive local plus irrelevant input family at an absolute scale. -/
@[expose] noncomputable def jetKernelTreeSampledPositiveInputFamily
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) {I₀ : Type} (K₀ : I₀ → JetKernel p) (h : ℕ) :
    JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G I₀ h → JetKernel p :=
  jetKernelTreeInputFamily (infraredScale D h) (H.localCoefficients h)
    (jetKernelTreeSampledPositiveFamily G D H K₀ h)

/-- The initial endpoint family, with one occurrence distinguished in
every tree. Each signed term uses the original contraction operators. -/
@[expose] noncomputable def jetKernelTreeSampledInitialMarkedFamily
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) {I₀ : Type} (K₀ : I₀ → JetKernel p) (h : ℕ) :=
  jetKernelTreeMarkedFamily G D H (jetKernelTreeSampledPositiveInputFamily G D H K₀) K₀ 0 h

set_option backward.isDefEq.respectTransparency false in
/-- The full positive sum of actual initial-marked tree kernels is
bounded by the derivative of the pre-absorption solution. It therefore
has the constant-one decay. This is a helper on the
reduced family, using precisely the established primitive estimates. -/
theorem jetKernelTreeSampledInitialMarkedFamily_sum_normAt_le_tangent_of_trimBound
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants)
    (G : JetKernelIntegration p) (D : InfraredShellData) (H : JetKernelPrescribedHistory)
    {I₀ : Type} (K₀ : I₀ → JetKernel p) (hK₀ : ∀ i, (K₀ i).IsIrrelevant)
    (j : ℕ) (ε δ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ C.ε₀)
    (hinit : (∑' i, (K₀ i).normAt C.κ C.ρ (infraredScale D 0)) ≤
      ENNReal.ofReal (3 * C.cS * δ))
    (hA : ∀ h ≤ j, G.OneStepEstimate h C.κ C.ρ (infraredScale D h) C.c₁ C.cΓ
      jetKernelOneStepSelfConstant ε (H.normalization h))
    (hζ : ∀ h ≤ j, ‖H.normalization h - 1‖ ≤ ε)
    (hreserve : ∀ h ≤ j, (2 * ‖H.normalization h‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1)
    (htrim : ∀ h ≤ j, ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D h / 2) ≤
        ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
    (hloc : ∀ h ≤ j, ((H.localCoefficients h).magnitude : ℝ) ≤ ε)
    (hsmall : ∀ h ≤ j, (C.c₁ / C.cΓ) *
      (C.CLoc * ε + jetKernelTreePreabsorptionMajorant C ε δ h) ≤ 1) :
    ∀ h ≤ j + 1,
      (∑' t, (jetKernelTreeSampledInitialMarkedFamily G D H K₀ h t).normAt C.κ C.ρ
        (infraredScale D h)) ≤ ENNReal.ofReal
          (jetKernelTreeInitialTangent
            (jetFlowCarryDecay + 4 * C.cR * jetKernelOneStepSelfConstant *
              (Real.sqrt C.cΓ / C.ρ) ^ 2)
            (C.cR * (C.c₁ / C.cΓ)) (C.CLoc * ε) (3 * C.cS * δ) h *
              (3 * C.cS * δ)) := by
  let a := jetFlowCarryDecay + 4 * C.cR * jetKernelOneStepSelfConstant *
    (Real.sqrt C.cΓ / C.ρ) ^ 2
  let b := C.cR * (C.c₁ / C.cΓ)
  have hcR : 0 ≤ C.cR := by dsimp [JetFlowConstants.cR]; positivity [C.cS_pos, C.mom₁_pos]
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  have ha : 0 ≤ a := add_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity)
  have hb : 0 ≤ b := by dsimp [b]; positivity [C.c₁_pos, C.cΓ_pos]
  have hL : 0 ≤ C.CLoc * ε := by
    dsimp [JetFlowConstants.CLoc]; positivity [hδ.trans hδε]
  have hA₀ : 0 ≤ 3 * C.cS * δ := by positivity [C.cS_pos]
  have ht : ∀ h, 0 ≤ jetKernelTreeInitialTangent a b (C.CLoc * ε) (3 * C.cS * δ) h := by
    intro h
    induction h with
    | zero => norm_num [jetKernelTreeInitialTangent]
    | succ h ih =>
      change 0 ≤ (a + 4 * b * (C.CLoc * ε +
        jetKernelTreeUnabsorbedMajorant a b (C.CLoc * ε) (3 * C.cS * δ) h)) * _
      have hu := jetKernelTreeUnabsorbedMajorant_nonneg a b (C.CLoc * ε) (3 * C.cS * δ) ha hb hA₀ h
      positivity
  have hmass := jetKernelTreeSampledPositiveFamily_sum_normAt_le_preabsorption_of_trimBound C G D H K₀ hK₀
    j ε δ hδ hδε hε hinit hA hζ hreserve htrim hloc hsmall
  let x := fun h => C.CLoc * ε + jetKernelTreePreabsorptionMajorant C ε δ h
  let u := fun h => jetKernelTreeInitialTangent a b (C.CLoc * ε) (3 * C.cS * δ) h *
    (3 * C.cS * δ)
  have hinput (n : ℕ) (hn : n < j + 1) :
      (∑' i, (jetKernelTreeSampledPositiveInputFamily G D H K₀ n i).normAt C.κ C.ρ
        (infraredScale D n)) ≤ ENNReal.ofReal (x n) := by
    have hh := jetKernelTreeInputFamily_sum_normAt_le_of_magnitude
      (jetKernelTreeSampledPositiveFamily G D H K₀ n) C.κ C.ρ (infraredScale D n) ε
      (div_pos D.dStar.property (by positivity)) (hδ.trans hδε)
      (H.localCoefficients n) (hloc n (by omega))
    exact hh.trans ((add_le_add le_rfl (hmass n (by omega))).trans_eq
      (ENNReal.ofReal_add hL (jetKernelTreePreabsorptionMajorant_nonneg C ε δ hδ n)).symm)
  have hbound := jetKernelTreeMarkedFamily_sum_normAt_le_subsolution G D H
    (jetKernelTreeSampledPositiveInputFamily G D H K₀) K₀ 0 (j + 1)
    C.κ C.ρ C.c₁ C.cΓ jetKernelOneStepSelfConstant ε C.cR x u
    C.κ_pos.le (by linarith [C.rho_ge_one])
    (hε.trans (C.epsilon_le.trans (min_le_left _ _))) hcR hCs
    (fun n => mul_nonneg (ht n) hA₀) hK₀
    (by simpa only [u, jetKernelTreeInitialTangent, one_mul] using hinit)
    (fun n _ => by simpa only [Nat.zero_add, Nat.add_zero, x] using
      (add_nonneg hL (jetKernelTreePreabsorptionMajorant_nonneg C ε δ hδ n)))
    (fun n hn => hinput (n + 0) (by omega))
    (fun n hn => by simpa only [Nat.zero_add, Nat.add_zero, x] using hA n (by omega))
    (fun n hn => by simpa only [Nat.zero_add, Nat.add_zero, x] using hζ n (by omega))
    (fun n hn => by simpa only [Nat.zero_add, Nat.add_zero, x] using hreserve n (by omega))
    (fun n hn => by simpa only [Nat.zero_add, Nat.add_zero, x] using htrim n (by omega))
    (div_nonneg C.c₁_pos.le C.cΓ_pos.le)
    (fun n hn => by simpa only [Nat.zero_add, Nat.add_zero, x] using hsmall n (by omega))
    (fun n _ => by
      dsimp only [u, x, jetKernelTreePreabsorptionMajorant]
      rw [jetKernelTreeInitialTangent]
      dsimp [a, b]
      ring_nf
      rfl)
  simpa only [Nat.zero_add, Nat.add_zero, u, a, b, jetKernelTreeSampledInitialMarkedFamily] using hbound

set_option backward.isDefEq.respectTransparency false in
/-- Replacing the distinguished occurrence by its original initial
endpoint recovers the original signed tree kernel exactly. -/
theorem jetKernelTreeSampledInitialMarkForget_kernel
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) {I₀ : Type} (K₀ : I₀ → JetKernel p) :
    ∀ h t, jetKernelTreeSampledInitialMarkedFamily G D H K₀ h t =
      jetKernelTreeSampledPositiveFamily G D H K₀ h (jetKernelTreeInitialMarkForget G I₀ h t) := by
  intro h
  induction h with
  | zero => intro t; rfl
  | succ h ih =>
    intro t
    unfold jetKernelTreeSampledInitialMarkedFamily jetKernelTreeMarkedFamily
    unfold jetKernelTreeInitialMarkForget
    dsimp only
    simp only [Nat.add_zero] at *
    rcases t with t | (t | t)
    · simpa only [jetKernelTreeMarkedStepTerm, Sum.elim_inl,
        jetKernelTreeSampledPositiveFamily, jetKernelTreeSampledPositiveStepTerm, Sum.elim_inl, Sum.elim_inr,
        jetKernelTreeSampledInitialMarkedFamily] using
          congrArg (JetKernel.normalize (H.normalization h)) (ih t)
    · simpa only [jetKernelTreeMarkedStepTerm, Sum.elim_inr, Sum.elim_inl,
        jetKernelTreeSampledPositiveFamily, jetKernelTreeSampledPositiveStepTerm, Sum.elim_inl, Sum.elim_inr,
        jetKernelTreeSampledInitialMarkedFamily] using
          congrArg (fun K => ((G.self h t.1 K).normalize (H.normalization h)).trim D (h + 1))
            (ih t.2)
    · change (jetKernelTreeMarkedBranchingTerm G h
        (jetKernelTreeSampledPositiveInputFamily G D H K₀ h)
        (jetKernelTreeMarkedFamily G D H (jetKernelTreeSampledPositiveInputFamily G D H K₀) K₀ 0 h)
        (H.normalization h) t).trim D (h + 1) = _
      congr 3
      unfold jetKernelTreeMarkedBranchingTerm jetKernelTreeBranchingTerm
      congr 3
      funext j
      dsimp only
      unfold jetKernelTreeMarkedSlot jetKernelTreeMarkedSlotForget
      split_ifs with hj
      · simpa only [jetKernelTreeSampledInitialMarkedFamily, jetKernelTreeInputFamily,
          jetKernelTreeSampledPositiveInputFamily, Sum.elim_inr] using
          ih (cast (by simp [JetKernelTreeMarkedSlotIndex, hj]) (t.2.2.2 j))
      · rfl

/-- Selecting one occurrence gives a bound on the positive norm sum
of the actual initial-containing subfamily, without multiplicity. -/
theorem jetKernelTreeSampledInitialSubfamily_sum_normAt_le_marked
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) {I₀ : Type} (K₀ : I₀ → JetKernel p)
    (h : ℕ) (κ ρ s : ℝ) :
    (∑' t : {t : JetKernelTreePositiveIndex G I₀ h // JetKernelTreeHasInitial G I₀ h t},
      (jetKernelTreeSampledPositiveFamily G D H K₀ h t.val).normAt κ ρ s) ≤
    ∑' m, (jetKernelTreeSampledInitialMarkedFamily G D H K₀ h m).normAt κ ρ s := by
  let f := fun t : {t : JetKernelTreePositiveIndex G I₀ h // JetKernelTreeHasInitial G I₀ h t} =>
    (jetKernelTreeHasInitial_exists_mark G I₀ h t.val t.property).choose
  have hf (t : {t : JetKernelTreePositiveIndex G I₀ h // JetKernelTreeHasInitial G I₀ h t}) :
      jetKernelTreeInitialMarkForget G I₀ h (f t) = t.val :=
    (jetKernelTreeHasInitial_exists_mark G I₀ h t.val t.property).choose_spec
  have hi : Function.Injective f := by
    intro t u htu
    apply Subtype.ext
    rw [← hf t, ← hf u, htu]
  have hk t : jetKernelTreeSampledInitialMarkedFamily G D H K₀ h (f t) =
      jetKernelTreeSampledPositiveFamily G D H K₀ h t.val := by
    rw [jetKernelTreeSampledInitialMarkForget_kernel, hf t]
  simpa only [hk] using ENNReal.tsum_comp_le_tsum_of_injective hi
    (fun m => (jetKernelTreeSampledInitialMarkedFamily G D H K₀ h m).normAt κ ρ s)

set_option backward.isDefEq.respectTransparency false in
/-- The actual subfamily containing at least one initial endpoint has
constant-one short memory. No multiplicity remains in this conclusion.
The stronger occurrence-marked estimate is used only in the proof. -/
theorem jetKernelTreeSampledInitialSubfamily_bound_of_trimBound
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants)
    (G : JetKernelIntegration p) (D : InfraredShellData) (H : JetKernelPrescribedHistory)
    {I₀ : Type} (K₀ : I₀ → JetKernel p) (hK₀ : ∀ i, (K₀ i).IsIrrelevant)
    (j : ℕ) (ε δ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ C.ε₀)
    (hinit : (∑' i, (K₀ i).normAt C.κ C.ρ (infraredScale D 0)) ≤
      ENNReal.ofReal (3 * C.cS * δ))
    (hA : ∀ h ≤ j, G.OneStepEstimate h C.κ C.ρ (infraredScale D h) C.c₁ C.cΓ
      jetKernelOneStepSelfConstant ε (H.normalization h))
    (hζ : ∀ h ≤ j, ‖H.normalization h - 1‖ ≤ ε)
    (hreserve : ∀ h ≤ j, (2 * ‖H.normalization h‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1)
    (htrim : ∀ h ≤ j, ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D h / 2) ≤
        ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
    (hloc : ∀ h ≤ j, ((H.localCoefficients h).magnitude : ℝ) ≤ ε)
    (hsmall : ∀ h ≤ j, (C.c₁ / C.cΓ) *
      (C.CLoc * ε + jetKernelTreePreabsorptionMajorant C ε δ h) ≤ 1) :
    ∀ h ≤ j + 1,
      (∑' t : {t : JetKernelTreePositiveIndex G I₀ h // JetKernelTreeHasInitial G I₀ h t},
        (jetKernelTreeSampledPositiveFamily G D H K₀ h t.val).normAt C.κ C.ρ
          (infraredScale D h)) ≤ ENNReal.ofReal (jetFlowDecay ^ h * (3 * C.cS * δ)) := by
  have hb := jetKernelTreeSampledInitialMarkedFamily_sum_normAt_le_tangent_of_trimBound C G D H K₀ hK₀
    j ε δ hδ hδε hε hinit hA hζ hreserve htrim hloc hsmall
  intro h hh
  apply (jetKernelTreeSampledInitialSubfamily_sum_normAt_le_marked G D H K₀ h
    C.κ C.ρ (infraredScale D h)).trans ((hb h hh).trans _)
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right
    (jetKernelTreeInitialTangent_decay C ε δ hδ hδε hε h) (by positivity [C.cS_pos])

end TiltedIsing.Impl.RG
