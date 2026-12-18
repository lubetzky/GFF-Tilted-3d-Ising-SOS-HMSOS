-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingResidualRegularity
import TiltedIsing.Impl.Transfer.WitnessLastModeResidualCell
import TiltedIsing.Impl.Transfer.DeletedDeterminantCellGeometry
import Mathlib.Tactic

/-! # Centered Taylor estimate of the actual far-cell residual -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Set MeasureTheory Lozenge Dimers
open scoped ContDiff

/-- Far-cell estimate with the periodic regularity supplied for this shell. -/
theorem lastMode_residualFarCell_le_of_regular_and_hessian
    (D : AdaptedInfraredCutoffData) (Z z : ℝ) :
    ∀ (T : RGTorusShape) {H : ℝ}, 0 ≤ H → rgTorusShapeNorm T ≤ H →
      2 * H < (T.scale : ℝ) → ∀ (j : ℕ),
      ∀ (ν : Fin 2) (x : ℝ × ℝ) {B : ℝ}, 0 ≤ B →
      let p := rgFourierProjection (D.shell.p ν)
      let F := fun q => lastModePeriodicLogResidual D Z z j ν
        (rgFourierProjection q)
      let d := dist (rgFourierProjection x) p
      let ρ := 2 * Real.pi * H / (T.scale : ℝ)
      Continuous (lastModePeriodicLogResidual D Z z j ν) →
      (∀ q, rgFourierProjection q ≠ p → ContDiffAt ℝ ∞ F q) →
      2 * ρ < d →
      (∀ (v : ℝ × ℝ) (t : ℝ), rgFourierProjection (x + t • v) ≠ p →
        ‖iteratedDeriv 2 (fun s : ℝ => F (x + s • v)) t‖ ≤
          B * ‖v‖^2 / dist (rgFourierProjection (x + t • v)) p) →
      ‖lastModeResidualCellError T D Z z j ν x‖ ≤ 2 * B * ρ^2 / d := by
  intro T H hH hshape hN j ν x B hB p F d ρ hf hdiff hd hessian
  let A := rgCenteredReciprocalCLM (rgKasteleynModeBasis T.basis)
  have hρ₀ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρπ : ρ < Real.pi := by
    have hNpos : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
    apply (div_lt_iff₀ hNpos).mpr
    nlinarith [mul_lt_mul_of_pos_left hN Real.pi_pos]
  have hd₀ : 0 < d := (mul_nonneg (by norm_num) hρ₀).trans_lt hd
  have hx : rgFourierProjection x ≠ p := dist_pos.mp hd₀
  have hF : Continuous F :=
    hf.comp (continuous_quotient_mk'.comp continuous_fst |>.prodMk
      (continuous_quotient_mk'.comp continuous_snd))
  have hL := ((hdiff x hx).differentiableAt (by simp)).hasFDerivAt
  change ‖(∫ e in rgClosedUnitCell, F (x + A e)) - F x‖ ≤ _
  apply witnessLastMode_residual_centeredCell_le F A x _ (hF.comp (by fun_prop)).continuousOn hL
  intro e he
  let v := A e
  have hv : ‖v‖ ≤ ρ := rgCenteredReciprocalCLM_norm_le (rgKasteleynModeTorus T)
    ((rgKasteleynModeTorus_shapeNorm T).trans_le hshape) he
  have hline (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      d / 2 ≤ dist (rgFourierProjection (x + t • v)) p := by
    have ht' : ‖t • v‖ ≤ ρ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv
    have hdist := rgFourierProjection_dist_eq_norm_of_le_pi x (t • v) (ht'.trans hρπ.le)
    have htri := dist_triangle (rgFourierProjection x) (rgFourierProjection (x + t • v)) p
    rw [dist_comm (rgFourierProjection x) (rgFourierProjection (x + t • v)), hdist] at htri
    change d ≤ _ at htri
    linarith
  have hne (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      rgFourierProjection (x + t • v) ≠ p :=
    dist_pos.mp ((half_pos hd₀).trans_le (hline t ht))
  have hsm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ 2 (fun s : ℝ => F (x + s • v)) t := by
    change ContDiffAt ℝ 2 (F ∘ fun s : ℝ => x + s • v) t
    have hF' : ContDiffAt ℝ 2 F (x + t • v) :=
      (hdiff _ (hne t ht)).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
    exact ContDiffAt.comp t hF' (by fun_prop)
  refine ⟨fun t ht => (hsm t ht).contDiffWithinAt, fun t ht => ?_⟩
  change ‖iteratedDerivWithin 2 (fun s : ℝ => F (x + s • v)) (Icc 0 1) t‖ ≤ _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (hsm t ht) ht]
  refine (hessian v t (hne t ht)).trans ?_
  calc
    _ ≤ B * ρ^2 / (d / 2) := by
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hB)
        (half_pos hd₀) (hline t ht)
    _ = _ := by ring

/-- Far-cell bound specialized to the matched dispersion. -/
theorem LastModeMatchedDispersion.residualFarCell_le_of_regular_and_hessian
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) :
    ∀ (T : RGTorusShape) {H : ℝ}, 0 ≤ H → rgTorusShapeNorm T ≤ H →
      2 * H < (T.scale : ℝ) → ∀ (j : ℕ),
      let Z := M.bulk.referenceNormalization
      let z k := Z (k + 1) / Z k - 1
      ∀ (ν : Fin 2) (x : ℝ × ℝ) {B : ℝ}, 0 ≤ B →
      let p := rgFourierProjection (M.infrared.shell.p ν)
      let F := fun q => lastModePeriodicLogResidual M.infrared (Z j) (z j) j ν
        (rgFourierProjection q)
      let d := dist (rgFourierProjection x) p
      let ρ := 2 * Real.pi * H / (T.scale : ℝ)
      Continuous (lastModePeriodicLogResidual M.infrared (Z j) (z j) j ν) →
      (∀ q, rgFourierProjection q ≠ p → ContDiffAt ℝ ∞ F q) →
      2 * ρ < d →
      (∀ (v : ℝ × ℝ) (t : ℝ), rgFourierProjection (x + t • v) ≠ p →
        ‖iteratedDeriv 2 (fun s : ℝ => F (x + s • v)) t‖ ≤
          B * ‖v‖^2 / dist (rgFourierProjection (x + t • v)) p) →
      ‖lastModeResidualCellError T M.infrared (Z j) (z j) j ν x‖ ≤ 2 * B * ρ^2 / d := by
  intro T H hH hshape hN j Z z
  exact lastMode_residualFarCell_le_of_regular_and_hessian M.infrared (Z j) (z j)
    T hH hshape hN j

/-- The far-cell reduction in the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. On a cell whose center is
farther than twice its radius from the Fermi point, every segment stays
at least half the center's distance away. The affine term cancels in
the cell integral, so the directional Hessian majorant is sufficient. -/
theorem LastModeMatchedDispersion.residualFarCell_le_of_hessian
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) :
    ∃ ε > 0, ∀ (T : RGTorusShape) {H : ℝ}, 0 ≤ H → rgTorusShapeNorm T ≤ H →
      2 * H < (T.scale : ℝ) → ∀ (j : ℕ),
      let Z := M.bulk.referenceNormalization
      let z k := Z (k + 1) / Z k - 1
      (∀ k ≤ j, |z k| ≤ ε) → ∀ (ν : Fin 2) (x : ℝ × ℝ) {B : ℝ}, 0 ≤ B →
      let p := rgFourierProjection (M.infrared.shell.p ν)
      let F := fun q => lastModePeriodicLogResidual M.infrared (Z j) (z j) j ν
        (rgFourierProjection q)
      let d := dist (rgFourierProjection x) p
      let ρ := 2 * Real.pi * H / (T.scale : ℝ)
      2 * ρ < d →
      (∀ (v : ℝ × ℝ) (t : ℝ), rgFourierProjection (x + t • v) ≠ p →
        ‖iteratedDeriv 2 (fun s : ℝ => F (x + s • v)) t‖ ≤
          B * ‖v‖^2 / dist (rgFourierProjection (x + t • v)) p) →
      ‖lastModeResidualCellError T M.infrared (Z j) (z j) j ν x‖ ≤ 2 * B * ρ^2 / d := by
  obtain ⟨ε, hε, _, _, hreg⟩ := M.residual_regular_of_smallRatios
  refine ⟨ε, hε, ?_⟩
  intro T H hH hshape hN j Z z hz ν x B hB p F d ρ hd hessian
  obtain ⟨hf, hdiff, _⟩ := hreg j hz ν
  exact M.residualFarCell_le_of_regular_and_hessian T hH hshape hN j ν x hB hf hdiff hd hessian

end TiltedIsing.Impl.Transfer
