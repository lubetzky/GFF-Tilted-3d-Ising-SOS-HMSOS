-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceQuarticMaskedWick
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
public import TiltedIsing.Impl.RG.CoefficientRgReferenceQuarticOccurrenceSupport
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickAnchoring
import TiltedIsing.Impl.RG.DiracParityCoefficientMoments
import Mathlib.Tactic

/-! # Absolute summability of the signed onsite quartic slope test -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators

/-- The stretched-exponential line estimate gives the absolute first
moment in the same rooted lattice coordinates. The bound is used here
at a single scale to justify changing the order of spatial sums. -/
theorem JetKernelTreeShellControl.line_firstMoment_summable
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hκ : 0 < κ) (a b : JetLeg) :
    Summable (fun x : ℤ × ℤ => (1 + ‖x‖) * ‖g.value (a, x) (b, 0)‖) := by
  have hc : 0 < κ ^ 2 * s := mul_pos (sq_pos_of_pos hκ) S.scale_pos
  apply ((S.line_summable a b).mul_left (1 + 2 / (κ ^ 2 * s))).of_nonneg_of_le
    (fun x => by positivity)
  intro x
  have hnorm : ‖rgIntegerDisplacement x‖ = ‖x‖ := by
    simp [rgIntegerDisplacement, Prod.norm_def, Int.norm_eq_abs]
  have hs : 0 ≤ s * ‖x‖ := mul_nonneg S.scale_pos.le (norm_nonneg _)
  have hd := Real.sq_sqrt hs
  have he := Real.quadratic_le_exp_of_nonneg
    (mul_nonneg hκ.le (Real.sqrt_nonneg (s * ‖x‖)))
  rw [mul_pow, hd] at he
  have hone : 1 ≤ Real.exp (κ * Real.sqrt (s * ‖x‖)) :=
    Real.one_le_exp (mul_nonneg hκ.le (Real.sqrt_nonneg _))
  have hx : ‖x‖ ≤ (2 / (κ ^ 2 * s)) * Real.exp (κ * Real.sqrt (s * ‖x‖)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith [mul_nonneg hκ.le (Real.sqrt_nonneg (s * ‖x‖))]
  have hweight : 1 + ‖x‖ ≤ (1 + 2 / (κ ^ 2 * s)) * jetKernelOneStepLineWeight κ s x := by
    rw [jetKernelOneStepLineWeight, hnorm, add_mul, one_mul]
    exact add_le_add hone hx
  calc
    _ ≤ ((1 + 2 / (κ ^ 2 * s)) * jetKernelOneStepLineWeight κ s x) * ‖g.value (a, x) (b, 0)‖ :=
      mul_le_mul_of_nonneg_right hweight (norm_nonneg _)
    _ = _ := by ac_rfl

/-- Each specified Wick permutation has a summable first moment on
the pinned vertex sites. Disconnected permutations contribute zero
to the signed cumulant (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem referenceWick_matching_firstMoment_summable
    {p : Fin 2 → ℝ × ℝ} {r q : ℕ} [Nonempty (Fin r)]
    (A : GaussianOccurrenceFamily (Fin r) (q + q + 2))
    (g : JetKernelOneStepPairingData p)
    (hg : ∀ a b : JetLeg, Summable (fun x : ℤ × ℤ => (1 + ‖x‖) * ‖g.value (a, x) (b, 0)‖))
    (b : Fin (q + q) → JetLeg) (root v : Fin r) (σ : Equiv.Perm (Fin q)) :
    Summable (fun y : {y : Fin r → ℤ × ℤ // y root = 0} => ‖y.val v‖ *
      ‖if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
        gaussianMomentCoefficient (jetKernelOneStepCovariance g.value
          (fun i => (b i, y.val (A.owner (Fin.castAdd 2 i))))) σ else 0‖) := by
  let C (y : {y : Fin r → ℤ × ℤ // y root = 0}) :=
    jetKernelOneStepCovariance g.value (fun i => (b i, y.val (A.owner (Fin.castAdd 2 i))))
  let F (σ : Equiv.Perm (Fin q)) (y : {y : Fin r → ℤ × ℤ // y root = 0}) :=
    if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
      gaussianMomentCoefficient (C y) σ else 0
  change Summable (fun y => ‖y.val v‖ * ‖F σ y‖)
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  · let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let gs (i : Fin q) (x : ℤ × ℤ) :=
      g.value (b (Fin.castAdd q (σ i)), x) (b (Fin.natAdd q i), 0)
    have hsum := diracWeighted_summable_cmul (fun y : DiracAnchoredPositions G => ‖y.val v‖)
      (diracConnectedGraph_firstMoment_summable G v gs (fun i => hg _ _))
      (Equiv.Perm.sign σ : ℤ)
    change Summable (fun y : DiracAnchoredPositions G => ‖y.val v‖ * ‖F σ ⟨y.val, y.property⟩‖)
    refine hsum.congr fun y => ?_
    let x : {y : Fin r → ℤ × ℤ // y root = 0} := ⟨y.val, y.property⟩
    have he : ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, gs i (G.increments y i)) = F σ x := by
      dsimp only [F]
      rw [ite_eq_left hc, gaussianMomentCoefficient]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [gs, G, DiracConnectedIncidence.increments, diracWickConnectedIncidence,
        C, jetKernelOneStepCovariance, GaussianOccurrenceFamily.blackVertex,
        GaussianOccurrenceFamily.whiteVertex, Function.comp_apply, x]
      simpa only [sub_eq_add_neg, add_neg_cancel] using
        g.translate (-(y.val (A.owner (Fin.castAdd 2 (Fin.natAdd q i)))))
          (b (Fin.castAdd q (σ i)), y.val (A.owner (Fin.castAdd 2 (Fin.castAdd q (σ i)))))
          (b (Fin.natAdd q i), y.val (A.owner (Fin.castAdd 2 (Fin.natAdd q i))))
    rw [he]
  · simp only [F, ite_eq_right hc, norm_zero, mul_zero, summable_zero]

private theorem referenceWick_cumulant_firstMoment_summable
    {p : Fin 2 → ℝ × ℝ} {r q : ℕ} [Nonempty (Fin r)]
    (A : GaussianOccurrenceFamily (Fin r) (q + q + 2))
    (heven : ∀ v, Even (A.words v).length)
    (g : JetKernelOneStepPairingData p)
    (hg : ∀ a b : JetLeg, Summable (fun x : ℤ × ℤ => (1 + ‖x‖) * ‖g.value (a, x) (b, 0)‖))
    (b : Fin (q + q) → JetLeg) (root v : Fin r) :
    Summable (fun y : {y : Fin r → ℤ × ℤ // y root = 0} =>
      ‖y.val v‖ * ‖renormalizedVertexCumulant A
        (jetKernelOneStepCovariance g.value
          (fun i => (b i, y.val (A.owner (Fin.castAdd 2 i)))))‖) := by
  let C (y : {y : Fin r → ℤ × ℤ // y root = 0}) :=
    jetKernelOneStepCovariance g.value (fun i => (b i, y.val (A.owner (Fin.castAdd 2 i))))
  let F (σ : Equiv.Perm (Fin q)) (y : {y : Fin r → ℤ × ℤ // y root = 0}) :=
    if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
      gaussianMomentCoefficient (C y) σ else 0
  have hF (σ : Equiv.Perm (Fin q)) : Summable (fun y => ‖y.val v‖ * ‖F σ y‖) :=
    referenceWick_matching_firstMoment_summable A g hg b root v σ
  have hsum (U : Finset (Equiv.Perm (Fin q))) :
      Summable (fun y : {y : Fin r → ℤ × ℤ // y root = 0} => ‖y.val v‖ * ‖∑ σ ∈ U, F σ y‖) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert σ U hσ ih =>
      simpa only [Finset.sum_insert hσ] using
        diracWeighted_summable_add (fun y : {y : Fin r → ℤ × ℤ // y root = 0} => ‖y.val v‖)
        (fun _ => norm_nonneg _) (hF σ) ih
  change Summable (fun y => ‖y.val v‖ * ‖renormalizedVertexCumulant A (C y)‖)
  simp only [jetKernelOneStep_cumulant_eq_wick_graph_sum A heven]
  exact diracWeighted_summable_cmul
    (fun y : {y : Fin r → ℤ × ℤ // y root = 0} => ‖y.val v‖) (hsum Finset.univ) A.wickSign

/-- At a fixed internal label word, the normalized masked quartic
cumulant has an absolutely summable joint slope moment in its two
external orderings. Each complete onsite vertex uses one spatial
variable, and connectedness controls the displacement of the second
retained leg by the line first moments (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem jetKernelOneStepMaskedQuartic_fixedLabels_test_summable_of_lineFirstMoments
    {p : Fin 2 → ℝ × ℝ} {r q : ℕ} [Nonempty (Fin r)]
    (A : GaussianOccurrenceFamily (Fin r) (q + q + 2))
    (hword : ∀ v, 0 < (A.words v).length) (heven : ∀ v, Even (A.words v).length)
    (mask : (i : Fin r) → (Fin (A.words i).length → JetLeg) → Prop)
    (c : Fin r → ℂ) (g : JetKernelOneStepPairingData p)
    (hg : ∀ a b : JetLeg, Summable (fun x : ℤ × ℤ => (1 + ‖x‖) * ‖g.value (a, x) (b, 0)‖))
    (b : Fin (q + q) → JetLeg) (a : Fin 2 → JetLeg)
    (test : ℤ × ℤ → ℂ) {B : ℝ} (ht : ∀ x, ‖test x‖ ≤ B * ‖x‖) :
    Summable (fun x : (Fin (q + q) → ℤ × ℤ) × (ℤ × ℤ) =>
      jetKernelOneStepDatumNormalization A *
        (jetKernelOneStepInputProduct A
          (jetKernelOneStepMaskedInput A mask (fun i => jetLocalQuartic p (c i)))
          (fun i => (Fin.append b a i, Fin.append x.1 ![0, x.2] i)) *
        renormalizedVertexCumulant A
          (jetKernelOneStepCovariance g.value (fun i => (b i, x.1 i)))) * test x.2) := by
  let X := (Fin (q + q) → ℤ × ℤ) × (ℤ × ℤ)
  let root := A.owner (Fin.natAdd (q + q) 0)
  let v := A.owner (Fin.natAdd (q + q) 1)
  let V (y : Fin (q + q + 2) → ℤ × ℤ) :=
    jetKernelOneStepInputProduct A
      (jetKernelOneStepMaskedInput A mask (fun i => jetLocalQuartic p (c i)))
      (fun i => (Fin.append b a i, y i))
  let F (x : X) := jetKernelOneStepDatumNormalization A *
    (V (referenceWickPositions x) * renormalizedVertexCumulant A
      (jetKernelOneStepCovariance g.value (fun i => (b i, x.1 i)))) * test x.2
  let U : Set X :=
    {x | ∀ i j, A.owner i = A.owner j → referenceWickPositions x i = referenceWickPositions x j}
  have hV (x : X) :
      V (referenceWickPositions x) = if x ∈ U then V (fun _ => 0) else 0 :=
    jetKernelOneStepMaskedQuartic_inputProduct_eq_ite A mask c (Fin.append b a) _
  have howner (v : Fin r) : ∃ i, A.owner i = v :=
    ⟨(A.words v).get ⟨0, hword v⟩, A.support v _ (List.get_mem _ _)⟩
  let E : {y : Fin r → ℤ × ℤ // y root = 0} ≃ U :=
    referenceWickSitesEquiv A howner
  change Summable F
  have hsub : Summable (fun x : U => F x.val) := by
    apply E.summable_iff.mp
    apply Summable.of_norm
    have h := referenceWick_cumulant_firstMoment_summable A heven g hg b root v
    apply (h.mul_left (‖jetKernelOneStepDatumNormalization A‖ * ‖V (fun _ => 0)‖ * B)).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro y
    have hx : (E y).val.2 = y.val v := rfl
    have hy (i : Fin (q + q)) : (E y).val.1 i = y.val (A.owner (Fin.castAdd 2 i)) := rfl
    dsimp only [Function.comp_apply, F]
    rw [hV, ite_eq_left (E y).property, hx]
    simp only [norm_mul, hy]
    calc
      _ ≤ ‖jetKernelOneStepDatumNormalization A‖ *
          (‖V (fun _ => 0)‖ * ‖renormalizedVertexCumulant A
            (jetKernelOneStepCovariance g.value
              (fun i => (b i, y.val (A.owner (Fin.castAdd 2 i)))))‖) * (B * ‖y.val v‖) :=
        mul_le_mul_of_nonneg_left (ht _) (by positivity)
      _ = _ := by ac_rfl
  have hi : Summable ((U).indicator F) :=
    (summable_subtype_iff_indicator (s := U) (f := F)).mp hsub
  refine hi.congr (g := F) ?_
  intro x
  by_cases hx : x ∈ U
  · exact Set.indicator_of_mem hx F
  · rw [Set.indicator_of_notMem hx]
    change 0 = jetKernelOneStepDatumNormalization A *
      (V (referenceWickPositions x) * renormalizedVertexCumulant A
        (jetKernelOneStepCovariance g.value (fun i => (b i, x.1 i)))) * test x.2
    rw [hV, ite_eq_right hx, zero_mul, mul_zero, zero_mul]

end TiltedIsing.Impl.RG
