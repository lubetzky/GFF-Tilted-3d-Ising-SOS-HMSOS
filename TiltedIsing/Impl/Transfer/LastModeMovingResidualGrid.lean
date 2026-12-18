-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingResidualCell
import TiltedIsing.Impl.Transfer.DeletedDeterminantUnitCell
import Mathlib.Tactic

/-! # Centered-cell error identity for the complex residual -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory Set

/-- The complex residual's error on the physical shifted grid is the
negative sum of its centered-cell errors, with the volume prefactor
fixed by the Haar cell area (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_residualGrid_sub_integral_eq_neg_cellErrors
    (T : RGTorusShape) {H : ℝ} (hshape : rgTorusShapeNorm T ≤ H)
    (hN : 2 * H < (T.scale : ℝ)) (y : Fin 3 → ℂ)
    (D : AdaptedInfraredCutoffData) (Z z : ℝ) (j : ℕ) (ν : Fin 2)
    (hf : Continuous (lastModePeriodicLogResidual D Z z j ν))
    (x : FourierTorus → ℝ × ℝ) (hx : ∀ k, rgFourierProjection (x k) = k) :
    letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let G := rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
    let f := lastModePeriodicLogResidual D Z z j ν
    (∑ k ∈ G, f k) -
      ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) * ∫ k, f k =
      -(∑ k ∈ G, lastModeResidualCellError T D Z z j ν (x k)) := by
  intro G f
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let T' := rgKasteleynModeTorus T
  let A := rgCenteredReciprocalCLM T'.basis
  let σ : ℝ := (2 * Real.pi)^2 / rgTorusVolume T
  let a k := ∫ e in rgClosedUnitCell, f (rgFourierProjection (x k + A e))
  have hv : rgTorusVolume T' = rgTorusVolume T := rgKasteleynModeBasis_volume T.basis
  have hfc : Integrable f volume :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfa (k : FourierTorus) :
      IntegrableOn (fun e => f (rgFourierProjection (x k + A e))) rgClosedUnitCell := by
    have hc : Continuous (fun e => f (rgFourierProjection (x k + A e))) :=
      hf.comp (by
        unfold rgFourierProjection
        have hproj : Continuous (fun q : ℝ × ℝ => x k + A q) :=
          continuous_const.add A.continuous
        exact (continuous_quotient_mk'.comp hproj.fst).prodMk
          (continuous_quotient_mk'.comp hproj.snd))
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hlinear (l : ℂ →L[ℝ] ℝ) :
      l (∫ k, f k) = σ * ∑ k ∈ G, l (a k) := by
    let g := l ∘ f
    have hg : Continuous g := l.continuous.comp hf
    rw [← l.integral_comp_comm hfc]
    change (∫ k, g k) = _
    rw [rgIntegral_eq_sum_centeredFourierCells T'.basis
      (rgKasteleynModeShift T y) g
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have h := rgIntegral_centeredFourierCell_eq_unitAverage T'
      ((rgKasteleynModeTorus_shapeNorm T).trans_le hshape) hN (x k) g hg.measurable
    rw [hx, hv] at h
    rw [h]
    dsimp only [σ, g, a, Function.comp_apply]
    rw [l.integral_comp_comm (hfa k)]
  have hsum : (∫ k, f k) = (σ : ℂ) * ∑ k ∈ G, a k := by
    apply Complex.ext
    · change Complex.reCLM (∫ k, f k) = Complex.reCLM (σ • ∑ k ∈ G, a k)
      rw [map_smul, map_sum]
      exact hlinear _
    · change Complex.imCLM (∫ k, f k) = Complex.imCLM (σ • ∑ k ∈ G, a k)
      rw [map_smul, map_sum]
      exact hlinear _
  have hvol : 0 < (rgTorusVolume T : ℝ) := by exact_mod_cast rgPeriodBasisVolume_pos T.basis
  have hcancel : ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2) * σ = 1 := by
    dsimp only [σ]
    field_simp [hvol.ne', Real.pi_ne_zero]
  rw [hsum, ← mul_assoc, ← Complex.ofReal_mul, hcancel, Complex.ofReal_one, one_mul]
  have herror (k : FourierTorus) : lastModeResidualCellError T D Z z j ν (x k) = a k - f k := by
    change a k - f (rgFourierProjection (x k)) = _
    rw [hx]
  simp_rw [herror, Finset.sum_sub_distrib, neg_sub]

end TiltedIsing.Impl.Transfer
