-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSignedRestoration
import Mathlib.Tactic

/-! # Restoring a translation-invariant tested coefficient

A common-carrier product with zero total momentum is invariant under
diagonal translation. Each fermion phase contributes its image sign.
For such a test the Haar-restored integral is exactly the pinned
integral times the torus area.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal TensorProduct

namespace TiltedIsing.Impl.RG

private theorem squareHaar_integral_one (L : ℝ) [Fact (0 < L)] :
    (∫ _ : ReferenceUVSquareTorus L, (1 : ℂ)) = (L : ℂ)^2 := by
  change (∫ _ : AddCircle L × AddCircle L, (1 : ℂ)
    ∂(volume : Measure (AddCircle L)).prod volume) = _
  calc
    _ = (∫ _ : AddCircle L, (1 : ℂ)) * (∫ _ : AddCircle L, (1 : ℂ)) := by
      simpa using integral_prod_mul (μ := (volume : Measure (AddCircle L))) (ν := volume)
        (fun _ : AddCircle L => (1 : ℂ)) (fun _ : AddCircle L => (1 : ℂ))
    _ = _ := by simp [measureReal_def, (Fact.out : 0 < L).le, pow_two]

/-- An invariant integrable density on the complete lift integrates
to the same pinned integral with the exact factor of the torus area. -/
theorem referenceUV_integral_fullLift_eq_area_mul_pinned_of_invariant
    {n : ℕ} (L : ℝ) [Fact (0 < L)] (a : Fin n)
    (F : (Fin n → ℝ × ℝ) → ℂ)
    (hF : Integrable F (Measure.pi fun _ : Fin n =>
      volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))))
    (hInv : ∀ p : ReferenceUVSquareTorus L × (Fin n → ℝ × ℝ),
      F (referenceUV_restoreLift L p) = F p.2) :
    (∫ x, F x ∂Measure.pi (fun _ : Fin n =>
      volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2)))) =
      (L : ℂ)^2 * ∫ x, F x ∂referenceUV_bareHaarOnLift L a := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
    let T := ReferenceUVSquareTorus L
    let μ := referenceUV_bareHaarOnLift L a
    have hμ : IsFiniteMeasure μ := by
      unfold μ referenceUV_bareHaarOnLift
      have (i : Fin (n+1)) : IsFiniteMeasure
          (if i = a then Measure.dirac (0 : ℝ × ℝ)
            else volume.restrict (Metric.closedBall 0 (L/2))) := by
        split_ifs
        · infer_instance
        · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
      infer_instance
    let full := Measure.pi fun _ : Fin (n+1) => volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let e := referenceUV_restoreLift (I := Fin (n+1)) L
    have h := referenceUV_restoreLift_measurePreserving L a
    change (∫ x, F x ∂full) = (L : ℂ)^2 * ∫ x, F x ∂μ
    have he : ((volume : Measure T).prod μ).map e = full := h.map_eq
    calc
      _ = ∫ x, F x ∂((volume : Measure T).prod μ).map e := by rw [he]
      _ = ∫ p, F (e p) ∂(volume : Measure T).prod μ :=
        integral_map h.measurable.aemeasurable (he.symm ▸ hF.1)
      _ = ∫ p, (1 : ℂ) * F p.2 ∂(volume : Measure T).prod μ := by simp [e, hInv]
      _ = (∫ _ : T, (1 : ℂ)) * (∫ x, F x ∂μ) := integral_prod_mul (fun _ => 1) F
      _ = _ := by rw [squareHaar_integral_one]

private theorem liftSign_mul_self {f q : ℕ} (a : Fin f ⊕ Fin q → ℤ × ℤ) :
    referenceUV_liftSign a * referenceUV_liftSign a = 1 := by
  rw [referenceUV_liftSign, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  simpa [pow_two] using referenceUV_imageSign_sq (a (Sum.inl i))

/-- A traced product of phases with the character can be paired on
the full common lift or on the pinned chart. The covariance supplies
exactly the same character, so the tested density is invariant. -/
theorem referenceUV_bareMarkedTest_fullLift_eq_area_mul_pinned
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (T : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ)
    (hT : ∀ z t a, T (fun i => z i + t + referenceUV_imageDisplacement L (a i)) =
      referenceUV_liftSign a * T z) :
    let u := referenceUV_bareOutputSites s
    let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
    let D := (referenceUV_bareSelectedCoefficient L v χ s j).markedDensity L hL M h n S H
    let F := fun x => T (x ∘ u) * (P x * D x)
    let full := Measure.pi fun _ : Fin (2*r+q) => volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    Integrable F full →
      (∫ x, F x ∂full) = (L : ℂ)^2 * ∫ x, F x ∂referenceUV_bareHaarOnLift L (u j) := by
  dsimp only
  intro hF
  let u := referenceUV_bareOutputSites s
  let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
  let D := (referenceUV_bareSelectedCoefficient L v χ s j).markedDensity L hL M h n S H
  let F := fun x => T (x ∘ u) * (P x * D x)
  have hInv (p : ReferenceUVSquareTorus L × ReferenceUVBarePositions r q) :
      F (referenceUV_restoreLift L p) = F p.2 := by
    let a := referenceUV_restoreLiftImages L p ∘ u
    have hP : P (referenceUV_restoreLift L p) = P p.2 :=
      referenceUV_barePotentialDensity_restoreLift L v p
    have hD : D (referenceUV_restoreLift L p) = referenceUV_liftSign a * D p.2 :=
      referenceUV_bareMarkedDensity_restoreLift L hL v χ s j M h n S H p
    have ht : T (referenceUV_restoreLift L p ∘ u) = referenceUV_liftSign a * T (p.2 ∘ u) := by
      rw [show referenceUV_restoreLift L p ∘ u =
        fun i => (p.2 ∘ u) i + referenceUV_squareCellLift L p.1 +
          referenceUV_imageDisplacement L (a i) from
        funext fun i => referenceUV_restoreLift_apply_eq_add_image L p (u i)]
      exact hT _ _ _
    change T (referenceUV_restoreLift L p ∘ u) *
      (P (referenceUV_restoreLift L p) * D (referenceUV_restoreLift L p)) = _
    rw [hP, hD, ht]
    calc
      _ = (referenceUV_liftSign a * referenceUV_liftSign a) * F p.2 := by dsimp [F]; ring
      _ = _ := by rw [liftSign_mul_self, one_mul]
  exact referenceUV_integral_fullLift_eq_area_mul_pinned_of_invariant L (u j) F hF hInv

end TiltedIsing.Impl.RG
