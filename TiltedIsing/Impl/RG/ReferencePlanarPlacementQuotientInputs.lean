-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWrappedContractionDifference
public import TiltedIsing.Impl.RG.ReferenceUVTorusProductReanchor
import Mathlib.Tactic

/-! # Quotient inputs for the actual torus placement -/

public section

open MeasureTheory Set

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The signed wrapped measure is supported at its new coordinate pin. -/
theorem referencePlanar_wrappedCoefficient_anchor_ae {f q : ℕ}
    (L : ℝ) [Fact (0 < L)] (j : Fin f ⊕ Fin q)
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) :
    ∀ᵐ x ∂(referenceUV_wrappedCoefficientReanchor L j μ).variation, x j = 0 := by
  apply ae_mono (referenceUV_wrappedCoefficientReanchor_variation_le L j μ)
  have hm := referenceUV_wrapReanchor_measurable L j
  have hz : MeasurableSet {x : (Fin f ⊕ Fin q) → ℝ × ℝ | x j = 0} :=
    (measurable_pi_apply j) (measurableSet_singleton 0)
  apply (ae_map_iff hm.aemeasurable hz).mpr
  exact Filter.Eventually.of_forall fun x => by
    change referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x j - x j)) = 0
    rw [sub_self, show referenceUV_toSquareTorus L (0 : ℝ × ℝ) = 0 by rfl,
      referenceUV_squareCellLift_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Restoration of the actual torus inputs and repeated wrapping of the
even planar inputs use the same contraction map. Consequently the input
difference may be measured against the wrapped planar kernel on the
quotient, as required for a shell recurrence. -/
theorem referencePlanar_torusPlacement_eq_of_quotientInputs
    {b f q : ℕ} (r' f' q' : Fin b → ℕ) [∀ i, Nonempty (Fin (r' i + q' i))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (N : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ∀ i, Fin (q' i) → Bool) (α : ∀ i, Fin (f' i) → Bool × Bool)
    (J : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    (j₀ : ∀ i, Fin (f' i) ⊕ Fin (q' i)) (j : Fin f ⊕ Fin q)
    (heven : ∀ i, Even (f' i)) (hEvenOut : Even f)
    (D : (∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) → ℂ)
    (keep : (∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) → (Fin f ⊕ Fin q) → ℝ × ℝ) :
    let K i := referenceUV_torusCoefficient (r := r' i) L hL v (χ i) (α i) M h N (j₀ i)
    let A i := referenceUV_wrappedCoefficientReanchor L (j₀ i)
    let wrap := referenceUV_wrappedCoefficientReanchor L j
    let read (X : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ) :=
      (((referenceUV_coefficientProduct X).withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map keep)
    let P X := wrap (read (fun i => referenceUV_restoreCoefficient L (A i (X i))))
    let ν := read (fun i => referenceUV_torusRestoredCoefficient (r := r' i)
      L hL v (χ i) (α i) M h N (j₀ i))
    wrap (wrap ν) = P K ∧ P (fun i => A i (J i)) = P J := by
  intro K A wrap read P ν
  have hrestore (i) :
      referenceUV_torusRestoredCoefficient (r := r' i) L hL v (χ i) (α i) M h N (j₀ i) =
      referenceUV_restoreCoefficient L (A i (K i)) := by
    rw [referenceUV_torusRestoredCoefficient_eq_restoreCoefficient L hL v hv]
    exact congrArg (referenceUV_restoreCoefficient L)
      (referenceUV_torusCoefficient_wrapReanchor L hL v hv (χ i) (α i) M h N (j₀ i) (j₀ i))
  have hplanar (i) : A i (A i (J i)) = A i (J i) :=
    referenceUV_wrappedCoefficientReanchor_comp_of_even L (heven i) (j₀ i) (j₀ i) (J i)
  constructor
  · change wrap (wrap (read _)) = wrap (read _)
    rw [referenceUV_wrappedCoefficientReanchor_comp_of_even L hEvenOut j j, funext hrestore]
  · have he : (fun i => referenceUV_restoreCoefficient L (A i (A i (J i)))) =
        (fun i => referenceUV_restoreCoefficient L (A i (J i))) :=
      funext fun i => congrArg (referenceUV_restoreCoefficient L) (hplanar i)
    change wrap (read _) = wrap (read _)
    rw [he]

end TiltedIsing.Impl.RG
