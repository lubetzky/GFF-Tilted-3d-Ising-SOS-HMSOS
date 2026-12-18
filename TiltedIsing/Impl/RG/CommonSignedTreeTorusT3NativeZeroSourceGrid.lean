-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledPhysicalIntegration
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridOrder
public import TiltedIsing.Impl.RG.TorusFirstStepModeSplit
public import TiltedIsing.Impl.Transfer.DeletedDeterminantCellHaar
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAbsorbedSymbol
import TiltedIsing.Impl.RG.TorusFirstStepImageActualTorusRow
import TiltedIsing.Impl.Transfer.LastModeMovingSmoothQuadrature
import TiltedIsing.Impl.Transfer.WitnessLastModeTorusVolume
import Mathlib.Tactic

/-! # Fourier coordinates at the native terminal stop -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer

/-- A physical enumeration for each boundary twist. Its ordered site
carrier is the one used by the unnormalized Berezin integral. -/
theorem physicalT3_exists_grid_of_twist (T : RGTorusShape) (y : Fin 3 → ℂ) :
    ∃ G : CoefficientRgSampledPhysicalGrid T, G.twist = y := by
  classical
  exact ⟨⟨y, torusFirstStepSiteCount T, torusFirstStepImageSiteEquiv T, _,
    (Fintype.equivFin (FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))).symm⟩, rfl⟩

/-- The shift restores the original Fourier momentum on each flavour.
The product norm of the native displacement is the product-metric
distance used by the deleted-determinant witness. -/
theorem physicalT3_nativeGrid_projection_and_distance
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (i : Fin G.modes) :
    let p := O.shell.p (G.grid i).1
    let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
      (G.flavorTwist O) (G.grid i)
    let k := torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹
    rgFourierProjection (p + q) = rgFourierProjection k ∧
      ‖q‖ = dist (rgFourierProjection k) (rgFourierProjection p) := by
  intro p q k
  have hq : q = lastModeCenteredMomentum (rgFourierProjection k - rgFourierProjection p) :=
    (physicalTorusUVGridMomentum_eq_chartDifference G O i).trans
      (lastModeCenteredMomentum_projection_sub k p).symm
  refine ⟨?_, (congrArg norm hq).trans (lastModeCenteredMomentum_norm_sub _ _)⟩
  letI positivePeriod : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hpq : rgFourierProjection (p + q) = rgFourierProjection p + rgFourierProjection q := by
    apply Prod.ext <;> simp [rgFourierProjection]
  have hcenter (m : FourierTorus) : rgFourierProjection (lastModeCenteredMomentum m) = m := by
    apply Prod.ext
    · exact (AddCircle.equivIco (2 * Real.pi) (-Real.pi)).symm_apply_apply m.1
    · exact (AddCircle.equivIco (2 * Real.pi) (-Real.pi)).symm_apply_apply m.2
  rw [hpq, hq, hcenter, add_comm (rgFourierProjection p), sub_add_cancel]

/-- A shifted oblique reciprocal lattice has a Euclidean minimizer at
`(4, 0)`, while the product distance is strictly smaller at `(3, 3)`.
The two lattice directions are `(12, 0)` and `(-1, 3)`. -/
theorem physicalT3_nativeGrid_metric_regression :
    (∀ m n : ℤ, momentumNorm (4, 0) ≤
      momentumNorm (4 + 12 * (m : ℝ) - (n : ℝ), 3 * (n : ℝ))) ∧
      ‖((3, 3) : ℝ × ℝ)‖ < ‖((4, 0) : ℝ × ℝ)‖ := by
  constructor
  · intro m n
    unfold momentumNorm
    apply Real.sqrt_le_sqrt
    norm_num
    have hsquare (x a : ℤ) (ha : 0 ≤ a) (hx : x ≤ -a ∨ a ≤ x) : a^2 ≤ x^2 := by
      rcases hx with hx | hx
      · nlinarith [mul_nonneg (show 0 ≤ -x - a by omega) (show 0 ≤ -x + a by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ x - a by omega) (show 0 ≤ x + a by omega)]
    have h : (16 : ℤ) ≤ (4 + 12 * m - n)^2 + (3 * n)^2 := by
      by_cases hn : n = 0
      · have hx := hsquare (4 + 12 * m - n) 4 (by omega) (by omega)
        nlinarith [sq_nonneg (3 * n)]
      by_cases hn₁ : n = 1
      · have hx := hsquare (4 + 12 * m - n) 3 (by omega) (by omega)
        subst n
        nlinarith
      by_cases hn₂ : n = -1
      · have hx := hsquare (4 + 12 * m - n) 4 (by omega) (by omega)
        nlinarith [sq_nonneg (3 * n)]
      · have hy := hsquare (3 * n) 6 (by omega) (by omega)
        nlinarith [sq_nonneg (4 + 12 * m - n)]
    exact_mod_cast h
  · norm_num [Prod.norm_def, Real.norm_eq_abs]

end TiltedIsing.Impl.RG.Packet3
