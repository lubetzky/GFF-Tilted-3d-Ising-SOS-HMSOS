-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVPeriodizationIntegral
import Mathlib.Tactic

/-! # Fourier coefficients of the periodized UV kernel

The cell formula applies to arbitrary integrable planar lifts.
A twist can be untwisted by multiplying by the compensating
character before applying this formula.
-/

public section
open MeasureTheory Set
namespace TiltedIsing.Impl.RG

/-- The Fourier coefficient of a periodized lift is its planar Fourier
integral at the integer character, with no bound on the diameter of
the planar support. -/
theorem referenceUV_fourierCoeff_of_periodization
    (f : (Fin 2 → ℝ) → ℂ) (hf : Integrable f)
    (F : UnitAddTorus (Fin 2) → ℂ)
    (hF : ∀ x ∈ referenceSamplingCell (0, 0),
      F (fun i => (x i : UnitAddCircle)) =
        ∑' z : ℤ × ℤ, f (x + ![(z.1 : ℝ), (z.2 : ℝ)]))
    (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff F n =
      ∫ x : Fin 2 → ℝ, UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) • f x := by
  let E := fun x : Fin 2 → ℝ =>
    UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle))
  let g := fun x => E x • f x
  have hE : Continuous E := by unfold E; fun_prop
  have hnorm (x : Fin 2 → ℝ) : ‖E x‖ = 1 := by
    simp only [E, UnitAddTorus.mFourier, fourier_apply, ContinuousMap.coe_mk,
      norm_prod, Circle.norm_coe, Finset.prod_const_one]
  have hg : Integrable g :=
    hf.norm.mono' (hE.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun x => by simp [g, hnorm]))
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ (fun _ => -(1/2 : ℝ))]
  have hcell : {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ)+1)} =
      referenceSamplingCell (0,0) := by
    ext x
    simp [referenceSamplingCell, Fin.forall_fin_two]
    constructor <;> grind
  rw [hcell, ← referenceUV_integral_tsum_periodization g hg]
  apply setIntegral_congr_fun (referenceSamplingCell_measurable _)
  intro x hx
  change E x • F (fun i => (x i : UnitAddCircle)) =
    ∑' z : ℤ × ℤ, g (x + ![(z.1 : ℝ), (z.2 : ℝ)])
  rw [hF x hx, smul_eq_mul, ← tsum_mul_left]
  apply tsum_congr
  intro z
  simp only [g, smul_eq_mul]
  congr 1
  unfold E
  congr 1
  funext i
  fin_cases i <;> simp

end TiltedIsing.Impl.RG
