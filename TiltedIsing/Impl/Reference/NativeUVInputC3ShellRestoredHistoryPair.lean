-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellHistoryTest
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellHistoryHaarSigns
import TiltedIsing.Impl.RG.ReferencePlanarRestoredHistoryPair

/-! # Pinning the Haar-restored native history on its unwrapped children -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem torusHistoryTest_jointTranslation
    {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (χ ψ : Fin q → Bool)
    (f g : Fin (r+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (src : Fin q' → Σ i, Fin (g i)) (j : Fin n ⊕ Fin q')
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (owner_place : ∀ k, a.owner k = (pick k).1)
    (hn : Even n) (ha : ∀ i, Even (a.words i).length)
    (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ)
    (z : Fin (r+1) → ReferenceUVSquareTorus L) (t : ReferenceUVSquareTorus L) :
    let G := nativeUVC3ShellHistoryTest a e u S H L hL M h χ ψ f g pick src j F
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
    let D := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
      (fun i => field (b i) + z (a.blackVertex i)) (fun i => field (w i) + z (a.whiteVertex i))
    (referenceUV_liftSign (referenceUV_wrapImages L j o) * F (referenceUV_wrapReanchor L j o)) *
      referenceUV_markedDensity a id id e D u S H
  have hEq (z : Fin (r+1) → ℝ × ℝ) : G (fun i k => v i k + z i) = P z :=
    nativeUVC3ShellHistoryTest_add a e u S H L hL M h χ ψ f g pick src j F owner_place v z
  have ht : P (fun i => referenceUV_squareCellLift L (z i + t)) =
      P (fun i => referenceUV_squareCellLift L (z i)) :=
    nativeUVC3ShellHistory_jointTranslation a ha hn e u S H L hL M h χ ψ
      (field ∘ b) (field ∘ w) j out (fun i => (src i).1) F z t
  rw [hEq (fun i => referenceUV_squareCellLift L (z i + t)),
    hEq (fun i => referenceUV_squareCellLift L (z i))]
  exact ht
/-- The Haar-restored tested history equals the pinned history with one
free Haar area. The incoming measures can be the original unwrapped
pinned measures. The restoration characters have already canceled. -/
theorem nativeUVC3ShellRestoredHistory_pair_eq_area_mul_pinned
    {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (χ ψ : Fin q → Bool)
    (f g : Fin (r+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (src : Fin q' → Σ i, Fin (g i)) (j : Fin n ⊕ Fin q')
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (hS : S ∈ wickSpanningTrees)
    (owner_place : ∀ k, a.owner k = (pick k).1)
    (hn : Even n) (ha : ∀ i, Even (a.words i).length)
    (hF : Measurable F) (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B)
    (root : Fin (r+1)) (j₀ : ∀ i, Fin (f i) ⊕ Fin (g i))
    (μ : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation]
    (hp : ∀ i, ∀ᵐ x ∂(μ i).variation, x (j₀ i) = 0) :
    let G := nativeUVC3ShellHistoryTest a e u S H L hL M h χ ψ f g pick src j F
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
  obtain ⟨hG, C, hC⟩ := nativeUVC3ShellHistoryTest_measurable_bounded a e u S H L hL M h χ ψ f g pick src j F hS hF B hB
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
    torusHistoryTest_jointTranslation a e u S H L hL M h χ ψ f g pick src j F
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
        exact nativeUVC3ShellHistory_restore_sign_cancel a hn e u S H L hL M h χ ψ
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
  have hR (v : X) : R v =
      ∫ z, (let field (k : Fin (q+q+n)) := v (pick k).1 (.inl (pick k).2)
            let out := Sum.elim (fun i : Fin n => field (Fin.natAdd (q+q) i))
              (fun i => v (src i).1 (.inr (src i).2))
            let own := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) (fun i => (src i).1)
            let o := fun i => out i + Z z (own i)
            let D := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
              (fun i => field (Fin.castAdd n (Fin.castAdd q i)) + Z z (a.blackVertex i))
              (fun i => field (Fin.castAdd n (Fin.natAdd q i)) + Z z (a.whiteVertex i))
            (referenceUV_liftSign (referenceUV_wrapImages L j o) * F (referenceUV_wrapReanchor L j o)) *
              referenceUV_markedDensity a id id e D u S H) ∂m := by
    apply integral_congr_ae
    filter_upwards with z
    exact nativeUVC3ShellHistoryTest_add a e u S H L hL M h χ ψ f g pick src j F owner_place v (Z z)
  rw [referencePlanar_wrappedCoefficientProduct_complexPair L j₀ μ R hRm _ hRb]
  apply VectorMeasure.integral_congr_ae
  have hpin := referenceUV_coefficientProduct_ae_forall μ (fun i x => x (j₀ i) = 0)
    (fun i => measurableSet_eq_fun (measurable_pi_apply (j₀ i)) measurable_const) hp
  filter_upwards [hpin] with v hv
  let c := ∏ i, referenceUV_liftSign (referenceUV_wrapImages L (j₀ i) (v i))
  have hwrap : R (fun i => referenceUV_wrapReanchor L (j₀ i) (v i)) = c * R v := by
    rw [hR, hR]
    exact nativeUVC3ShellHistory_integral_wrap_incoming a hn e u S H L hL M h χ ψ f g pick
      src j₀ v hv j F m Z
  change c * R (fun i => referenceUV_wrapReanchor L (j₀ i) (v i)) = R v
  have hc : c ^ 2 = 1 := by
    unfold c referenceUV_liftSign
    simp_rw [← Finset.prod_pow, referenceUV_imageSign_sq, Finset.prod_const_one]
  rw [hwrap, ← mul_assoc, ← pow_two, hc, one_mul]

end TiltedIsing.Impl.Reference
