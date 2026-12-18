-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletConnectedReadout
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCompensatingChart
import Mathlib.Tactic

/-! # The compensated ultraviolet input at the matched outer scale -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

/-- The onsite compensation has one black and one white leg in each term. -/
theorem lastMode_compensatingChart_balanced
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s : ℝ) (P : PhysicalDispersionSetup) :
    WitnessGridChartBalanced (lastMode_compensatingChart Γ τ κ ρ s P) := by
  intro n a ha x
  unfold lastMode_compensatingChart
  simp only [lp.coeFn_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero (fun v _ => Finset.sum_eq_zero (fun j _ =>
    lastMode_onsiteJetChart_balanced Γ τ κ ρ s v _ _ n a ha x))

set_option backward.isDefEq.respectTransparency false in
/-- Adding the actual compensating chart to the summed first integration
gives the input to the bare matching shell on the active shifted grid
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The two chart costs add before any shell integration. -/
theorem LastModeMovingCoordinates.matchedOuterChart_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    {ξ : Ξ} {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (cut : TorusFirstStepCutoff) (c : ℝ) {d m n : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (e : Fin n ↪ Fin m) (κ ρ : ℝ) (hρ : 0 < ρ)
    (terms : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := M.infrared.shell.p
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let s := infraredScale M.infrared.shell 0
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let log := S.ultravioletSiteLog β ξ hT cut c out
    let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out grid p
    let read := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s
    let V := ∑' r, terms r
    (∀ i, 0 < adaptedInfraredCutoff M.infrared 0 (q (e i))) →
    (∀ A, Summable (fun r => ‖(monomialBasis d).coord A (log r)‖)) →
    WitnessGridChartBalanced V →
    (read V = ∑' r, ExteriorAlgebra.map φ
      (log (r + 1) - grassmannScalarPart d (log (r + 1)) • 1)) →
    let W := ∑' r, log r
    let U := V + lastMode_compensatingChart Γ τ κ ρ s M.physical
    let a j := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid j).2⁻¹)
    let restrict := ExteriorAlgebra.map (lastModeGridRestriction e)
    WitnessGridChartBalanced U ∧
      restrict (read U) =
        restrict (ExteriorAlgebra.map φ (W - grassmannScalarPart d W • 1) +
          bilinearForm m (Matrix.diagonal a)) ∧
      ‖U‖ ≤ ‖V‖ + 2 * ρ ^ 2 * (‖M.physical.y.1‖ +
        ‖M.physical.y.2.1‖ + ‖M.physical.y.2.2‖) := by
  intro Γ p τ s q log φ read V he hlog hV hread W U a restrict
  have hs : 0 < s := by rw [show s = M.physical.s0.val from M.outer_scale_eq]; exact M.physical.s0.property
  have hτ (ω : Fin 2) (x : ℤ × ℤ) : ‖τ ω x‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel ω) (p ω) x *
      (torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1
    rw [norm_mul, AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm,
      inv_one, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  obtain ⟨hcomp, hcompRead⟩ :=
    S.compensatingForm_eq_activeOnsiteChart M hP hχ grid e κ ρ s hρ hs he
  have hUV := S.ultravioletGridReadout_eq_connectedLog_of_summable
    (ξ := ξ) hT cut c out grid p κ ρ s terms hlog hread
  change read V = ExteriorAlgebra.map φ (W - grassmannScalarPart d W • 1) at hUV
  change restrict (bilinearForm m (Matrix.diagonal a)) =
    restrict (read (lastMode_compensatingChart Γ τ κ ρ s M.physical)) at hcompRead
  refine ⟨hV.add hcomp, ?_, ?_⟩
  · change restrict (read (V + lastMode_compensatingChart Γ τ κ ρ s M.physical)) = _
    rw [show read (V + lastMode_compensatingChart Γ τ κ ρ s M.physical) =
      read V + read (lastMode_compensatingChart Γ τ κ ρ s M.physical) from
      finiteVolumeBBFGridChartPolynomial_add Γ p τ grid κ ρ s _ _,
      map_add, map_add, hUV, hcompRead]
  · refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    simpa only [s, M.outer_scale_eq] using
      lastMode_compensatingChart_norm_le Γ τ hτ κ ρ hρ M.physical

end TiltedIsing.Impl.Transfer
