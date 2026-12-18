-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarIncomingProductPair
public import TiltedIsing.Impl.RG.ReferencePlanarRestoredProductPair
public import TiltedIsing.Impl.RG.ReferencePlanarHistoryHaarPin
import TiltedIsing.Impl.RG.ReferencePlanarTorusLift
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientMeasures
import TiltedIsing.Impl.RG.ReferenceUVTorusShellContractionSupport
import Mathlib.Tactic

/-! # Pairing a restored BBF history with the test on the pinned chart -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

/-- One marked BBF density, tested after signed re-anchoring of the output. -/
@[expose] noncomputable def referencePlanar_torusHistoryTest
    {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (N : ℕ) (χ ψ : Fin q → Bool)
    (f g : Fin (r+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (src : Fin q' → Σ i, Fin (g i)) (j : Fin n ⊕ Fin q')
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) : ℂ :=
  let b (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
  let w (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
  let field (k : Fin (q+q+n)) := v (pick k).1 (.inl (pick k).2)
  let out := Sum.elim (fun i : Fin n => field (Fin.natAdd (q+q) i))
      (fun i => v (src i).1 (.inr (src i).2))
  let T := referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
    (fun i => field (b i)) (fun i => field (w i))
  (referenceUV_liftSign (referenceUV_wrapImages L j out) * F (referenceUV_wrapReanchor L j out)) *
    referenceUV_markedDensity a id id e T u S H

/-- A finite-band history paired with a bounded measurable output test
is itself measurable and bounded on the independent input positions. -/
theorem referencePlanar_torusHistoryTest_measurable_bounded
    {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (N : ℕ) (χ ψ : Fin q → Bool)
    (f g : Fin (r+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (src : Fin q' → Σ i, Fin (g i)) (j : Fin n ⊕ Fin q')
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (hS : S ∈ wickSpanningTrees) (hL₁ : 1 ≤ L)
    (hF : Measurable F) (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B) :
    let G := referencePlanar_torusHistoryTest a e u S H L hL M h N χ ψ f g pick src j F
    Measurable G ∧ ∃ C : ℝ, ∀ x, ‖G x‖ ≤ C := by
  classical
  intro E
  let X := ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ
  let b (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
  let w (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
  let field (x : X) (k : Fin (q+q+n)) := x (pick k).1 (.inl (pick k).2)
  let T (x : X) := referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
    (fun i => field x (b i)) (fun i => field x (w i))
  let o (x : X) := Sum.elim (fun i : Fin n => field x (Fin.natAdd (q+q) i))
    (fun i => x (src i).1 (.inr (src i).2))
  let D (C : Fin q → Fin q → ℂ) := referenceUV_markedDensity a id id e (Matrix.of C) u S H
  have hd : Continuous D :=
    referenceUV_markedDensity_continuous a e u (fun C => Matrix.of C)
      (fun i l => (continuous_apply l).comp (continuous_apply i)) S hS H
  have hf (k : Fin (q+q+n)) : Measurable (fun x : X => field x k) :=
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have ht : Measurable (fun x : X => fun i l => T x i l) := Measurable.of_eval fun i =>
    Measurable.of_eval fun l => by
      simp only [T, referenceUV_torusOccurrenceCovariance_eq_band, referenceUV_bandOccurrenceCovariance,
        Matrix.of_apply]
      split_ifs
      · exact ((referencePlanar_torusSpatialBand_continuous L hL M h N (χ i)).neg.measurable).comp
          ((hf (b i)).sub (hf (w l)))
      · exact measurable_const
  have ho : Measurable o := Measurable.of_eval fun i => by
    cases i with
    | inl i => exact hf (Fin.natAdd (q+q) i)
    | inr i => exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  refine ⟨(((measurable_of_countable referenceUV_liftSign).comp
    ((referenceUV_wrapImages_measurable L j).comp ho)).mul
      (hF.comp ((referenceUV_wrapReanchor_measurable L j).comp ho))).mul (hd.measurable.comp ht), ?_⟩
  let A (k : ℤ) := ((L ^ 2)⁻¹) *
    (↑(referenceDensityShiftedLatticeBall L ((2 : ℝ) ^ (k + 1))).ncard : ℝ) * (2 : ℝ) ^ (-(k - 1))
  let R := ∑ k ∈ Finset.range N, A (h+1+k)
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => by dsimp [A]; positivity
  have hband (ω : Bool) (x : ℝ × ℝ) : ‖referenceUV_spatialBand L hL M h N ω x‖ ≤ R := by
    unfold referenceUV_spatialBand R
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
      referenceDensityFiniteTorusShellKernel_norm_le_crude L hL₁ hL M (h+1+k) ω x)
  have hnorm (x : X) : ‖(fun i l => T x i l : Fin q → Fin q → ℂ)‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro l
    simp only [T, referenceUV_torusOccurrenceCovariance_eq_band, referenceUV_bandOccurrenceCovariance,
      Matrix.of_apply]
    split_ifs
    · rw [norm_neg]
      exact hband _ _
    · simpa using hR
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin q → Fin q → ℂ) R).bddAbove_image hd.norm.continuousOn
  refine ⟨B*C, fun x => ?_⟩
  have hn₀ : ‖referenceUV_liftSign (referenceUV_wrapImages L j (o x))‖ = 1 := by
    apply (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) zero_le_one).mp
    rw [ofReal_norm, ENNReal.ofReal_one]
    exact referenceUV_liftSign_enorm _
  have hd₀ : ‖D (fun i l => T x i l)‖ ≤ C :=
    hC ⟨_, by simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm x, rfl⟩
  change ‖(referenceUV_liftSign (referenceUV_wrapImages L j (o x)) *
    F (referenceUV_wrapReanchor L j (o x))) * D (fun i l => T x i l)‖ ≤ B*C
  rw [norm_mul, norm_mul, hn₀, one_mul]
  exact mul_le_mul (hB _) hd₀ (norm_nonneg _) ((norm_nonneg (F (fun _ => 0))).trans (hB _))

private theorem torusHistoryTest_add
    {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (N : ℕ) (χ ψ : Fin q → Bool)
    (f g : Fin (r+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (src : Fin q' → Σ i, Fin (g i)) (j : Fin n ⊕ Fin q')
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (owner_place : ∀ k, a.owner k = (pick k).1)
    (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ)
    (z : Fin (r+1) → ℝ × ℝ) :
    let b (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
    let w (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
    let field (k : Fin (q+q+n)) := v (pick k).1 (.inl (pick k).2)
    let srcPos (i : Fin q') := v (src i).1 (.inr (src i).2)
    let out := Sum.elim (fun i : Fin n => field (Fin.natAdd (q+q) i)) srcPos
    let own := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) (fun i => (src i).1)
    let o := fun i => out i + z (own i)
    let D := referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
      (fun i => field (b i) + z (a.blackVertex i)) (fun i => field (w i) + z (a.whiteVertex i))
    referencePlanar_torusHistoryTest a e u S H L hL M h N χ ψ f g pick src j F
        (fun i k => v i k + z i) =
      (referenceUV_liftSign (referenceUV_wrapImages L j o) * F (referenceUV_wrapReanchor L j o)) *
        referenceUV_markedDensity a id id e D u S H := by
  intro b w field srcPos out own o D
  have ho : Sum.elim
      (fun i : Fin n => field (Fin.natAdd (q+q) i) + z (pick (Fin.natAdd (q+q) i)).1)
      (fun i => srcPos i + z (src i).1) = fun i => out i + z (own i) := by
    funext i
    cases i with
    | inl i => exact congrArg (fun x => field (Fin.natAdd (q+q) i) + z x) (owner_place _).symm
    | inr i => rfl
  simp only [referencePlanar_torusHistoryTest, o]
  change (_ * _) * referenceUV_markedDensity a id id e _ u S H = _
  rw [ho]
  have hD : referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
      (fun i => field (b i) + z (pick (b i)).1) (fun i => field (w i) + z (pick (w i)).1) = D := by
    dsimp only [D, GaussianOccurrenceFamily.blackVertex, GaussianOccurrenceFamily.whiteVertex, b, w]
    simp only [owner_place]
  rw [hD]

private theorem torusHistoryTest_jointTranslation
    {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (N : ℕ) (χ ψ : Fin q → Bool)
    (f g : Fin (r+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (src : Fin q' → Σ i, Fin (g i)) (j : Fin n ⊕ Fin q')
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (owner_place : ∀ k, a.owner k = (pick k).1)
    (hn : Even n) (ha : ∀ i, Even (a.words i).length)
    (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ)
    (z : Fin (r+1) → ReferenceUVSquareTorus L) (t : ReferenceUVSquareTorus L) :
    let G := referencePlanar_torusHistoryTest a e u S H L hL M h N χ ψ f g pick src j F
    G (fun i k => v i k + referenceUV_squareCellLift L (z i + t)) =
      G (fun i k => v i k + referenceUV_squareCellLift L (z i)) := by
  intro G
  let b (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
  let w (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
  let field (k : Fin (q+q+n)) := v (pick k).1 (.inl (pick k).2)
  let srcPos (i : Fin q') := v (src i).1 (.inr (src i).2)
  let out := Sum.elim (fun i : Fin n => field (Fin.natAdd (q+q) i)) srcPos
  let own := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) (fun i => (src i).1)
  let P (z : Fin (r+1) → ℝ × ℝ) :=
    let o := fun i => out i + z (own i)
    let D := referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
      (fun i => field (b i) + z (a.blackVertex i)) (fun i => field (w i) + z (a.whiteVertex i))
    (referenceUV_liftSign (referenceUV_wrapImages L j o) * F (referenceUV_wrapReanchor L j o)) *
      referenceUV_markedDensity a id id e D u S H
  have hEq (z : Fin (r+1) → ℝ × ℝ) : G (fun i k => v i k + z i) = P z :=
    torusHistoryTest_add a e u S H L hL M h N χ ψ f g pick src j F owner_place v z
  have ht : P (fun i => referenceUV_squareCellLift L (z i + t)) =
      P (fun i => referenceUV_squareCellLift L (z i)) :=
    referencePlanar_torusHistory_jointTranslation a ha hn e u S H L hL M h N χ ψ
      (field ∘ b) (field ∘ w) j out (fun i => (src i).1) F z t
  rw [hEq (fun i => referenceUV_squareCellLift L (z i + t)),
    hEq (fun i => referenceUV_squareCellLift L (z i))]
  exact ht
/-- The Haar-restored tested history equals the pinned history with one
free Haar area. The incoming measures can be the original unwrapped
pinned measures. The restoration characters have already canceled. -/
theorem referencePlanar_restoredHistory_pair_eq_area_mul_pinned
    {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (N : ℕ) (χ ψ : Fin q → Bool)
    (f g : Fin (r+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (src : Fin q' → Σ i, Fin (g i)) (j : Fin n ⊕ Fin q')
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (hS : S ∈ wickSpanningTrees) (hL₁ : 1 ≤ L)
    (owner_place : ∀ k, a.owner k = (pick k).1)
    (hn : Even n) (ha : ∀ i, Even (a.words i).length)
    (hF : Measurable F) (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B)
    (root : Fin (r+1)) (j₀ : ∀ i, Fin (f i) ⊕ Fin (g i))
    (μ : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation]
    (hp : ∀ i, ∀ᵐ x ∂(μ i).variation, x (j₀ i) = 0) :
    let G := referencePlanar_torusHistoryTest a e u S H L hL M h N χ ψ f g pick src j F
    let T := ReferenceUVSquareTorus L
    let I := {i : Fin (r+1) // i ≠ root}
    let Z (z : I → T) (i : Fin (r+1)) :=
      referenceUV_squareCellLift L (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
    let M₀ := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ v, G v ∂[M₀; referenceUV_coefficientProduct
      (fun i => referenceUV_restoreCoefficient L (referenceUV_wrappedCoefficientReanchor L (j₀ i) (μ i)))]) =
      (L : ℂ)^2 * ∫ᵛ v, (∫ z, G (fun i k => v i k + Z z i)
          ∂Measure.pi (fun _ : I => (volume : Measure T))) ∂[M₀; referenceUV_coefficientProduct μ] := by
  classical
  intro G T I Z M₀
  let X := ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ
  let W i := referenceUV_wrappedCoefficientReanchor L (j₀ i) (μ i)
  have (i : Fin (r+1)) : IsFiniteMeasure (W i).variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L (j₀ i) (μ i))
  obtain ⟨hG, C, hC⟩ := referencePlanar_torusHistoryTest_measurable_bounded a e u S H L hL M h N χ ψ f g pick src j F hS hL₁ hF B hB
  change (∫ᵛ v, G v ∂[M₀; referenceUV_coefficientProduct
    (fun i => referenceUV_restoreCoefficient L (W i))]) = _
  rw [referencePlanar_restoredCoefficientProduct_complexPair L W G hG C hC]
  let φ (v : X) (z : Fin (r+1) → T) := G (fun i k => v i k + referenceUV_squareCellLift L (z i))
  let m := Measure.pi (fun _ : I => (volume : Measure T))
  let R (v : X) := ∫ z, G (fun i k => v i k + Z z i) ∂m
  have haR (v : X) : Measurable (φ v) :=
    hG.comp (Measurable.of_eval fun i => Measurable.of_eval fun k =>
      measurable_const.add ((referenceUV_squareCellLift_measurable L).comp (measurable_pi_apply i)))
  have hφ (v : X) (z : Fin (r+1) → T) (t : T) : φ v (fun i => z i + t) = φ v z :=
    torusHistoryTest_jointTranslation a e u S H L hL M h N χ ψ f g pick src j F
      owner_place hn ha v z t
  have hpin (v : X) :
      (∫ z, G (fun i => referenceUV_restoreLift L (z i,v i)) *
          (∏ i, referenceUV_liftSign (referenceUV_restoreLiftImages L (z i,v i)))
          ∂Measure.pi (fun _ : Fin (r+1) => (volume : Measure T))) = (L : ℂ)^2 * R v := by
    calc
      _ = ∫ z, φ v z ∂Measure.pi (fun _ : Fin (r+1) => (volume : Measure T)) := by
        apply integral_congr_ae
        filter_upwards with z
        rw [mul_comm]
        exact referencePlanar_torusHistory_restore_sign_cancel a hn e u S H L hL M h N χ ψ
          f g pick src v z j F
      _ = _ := referencePlanar_squareTorus_integral_eq_area_mul_pinned L hL root
        (φ v) (haR v) C (fun _ => hC _) (hφ v)
  have he :
      (fun v : X => ∫ z, G (fun i => referenceUV_restoreLift L (z i,v i)) *
          (∏ i, referenceUV_liftSign (referenceUV_restoreLiftImages L (z i,v i)))
          ∂Measure.pi (fun _ : Fin (r+1) => (volume : Measure T))) =
        (fun v => (L : ℂ)^2 * R v) := funext hpin
  change (∫ᵛ v, (∫ z, G (fun i => referenceUV_restoreLift L (z i,v i)) *
          (∏ i, referenceUV_liftSign (referenceUV_restoreLiftImages L (z i,v i)))
          ∂Measure.pi (fun _ : Fin (r+1) => (volume : Measure T)))
            ∂[M₀; referenceUV_coefficientProduct W]) = _
  rw [he]
  have hZ : Measurable Z := Measurable.of_eval fun i =>
    (referenceUV_squareCellLift_measurable L).comp (by
      by_cases hi : i ≠ root
      · simpa only [dif_pos hi] using (measurable_pi_apply (⟨i, hi⟩ : I))
      · simp only [dif_neg hi]; exact measurable_const)
  have hRjoint : Measurable (fun (p : X × (I → T)) => G (fun i k => p.1 i k + Z p.2 i)) := by
    apply hG.comp
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro k
    have hp₁ : Measurable (fun x : X => x i k) := (measurable_pi_apply k).comp (measurable_pi_apply i)
    have hp₂ : Measurable (fun z => Z z i) := (measurable_pi_apply i).comp hZ
    exact (hp₁.comp measurable_fst).add (hp₂.comp measurable_snd)
  have hRm : Measurable R := (hRjoint.stronglyMeasurable.integral_prod_right' (ν := m)).measurable
  have hRb (v : X) : ‖R v‖ ≤ C * m.real Set.univ :=
    norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun _ => hC _)
  have : IsFiniteMeasure (referenceUV_coefficientProduct W).variation :=
    referenceUV_coefficientProduct_finite W
  change (∫ᵛ v, ((L : ℂ)^2 * R v) ∂[M₀; referenceUV_coefficientProduct W]) =
    (L : ℂ)^2 * ∫ᵛ v, R v ∂[M₀; referenceUV_coefficientProduct μ]
  rw [referenceUV_pair_const_mul _ _ (Integrable.of_bound hRm.aestronglyMeasurable _ (Filter.Eventually.of_forall hRb))]
  congr 1
  have hWrap := referencePlanar_torusHistory_pair_wrap_incoming_of_bounded a hn e u S hS H
    L hL hL₁ M h N χ ψ f g pick src j₀ j F hF B hB m Z hZ μ hp
  dsimp only at hWrap
  have hR (v : X) : R v =
      ∫ z, (let field (k : Fin (q+q+n)) := v (pick k).1 (.inl (pick k).2)
            let out := Sum.elim (fun i : Fin n => field (Fin.natAdd (q+q) i))
              (fun i => v (src i).1 (.inr (src i).2))
            let own := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) (fun i => (src i).1)
            let o := fun i => out i + Z z (own i)
            let D := referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
              (fun i => field (Fin.castAdd n (Fin.castAdd q i)) + Z z (a.blackVertex i))
              (fun i => field (Fin.castAdd n (Fin.natAdd q i)) + Z z (a.whiteVertex i))
            (referenceUV_liftSign (referenceUV_wrapImages L j o) * F (referenceUV_wrapReanchor L j o)) *
              referenceUV_markedDensity a id id e D u S H) ∂m := by
    apply integral_congr_ae
    filter_upwards with z
    exact torusHistoryTest_add a e u S H L hL M h N χ ψ f g pick src j F owner_place v (Z z)
  rw [funext hR]
  exact hWrap

end TiltedIsing.Impl.RG
