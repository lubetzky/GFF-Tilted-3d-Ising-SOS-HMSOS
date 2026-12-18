-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledQuantitativeIncomingChart
import all TiltedIsing.Impl.Transfer.LastModeF54SampledIncomingAction
import Mathlib.Tactic

/-! # Read the same corrected chart at the quantitative sampled stop -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Grassmann Lozenge RG
open scoped Classical FirstSourceGaussianBanach

/-- Use the corrected ordinary input on each integrated shell and the
ordinary incoming chart on the terminal shell. Both come from the
same retained polynomial witness. -/
@[expose] noncomputable def LastModeSampledQuantitativeIncomingChartAt.corrected
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {T : RGTorusShape} {y : Fin 3 → ℂ}
    {β : ℝ} {ξ : Ξ} {hT : T ∈ F.tori} {hy : IsUnitTwist y} {S : LastModeMovingCoordinates T y}
    {D : AdaptedInfraredCutoffData} {H : SourceCriticalHistory}
    {cut : TorusFirstStepCutoff} {r : ℝ} {n d : ℕ}
    {out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis)}
    {grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)}
    {C : JetFlowConstants} {V δ : ℝ} {interaction : JetKernel D.shell.p}
    {bounds : LastModeSampledIncomingBounds}
    (h : LastModeSampledQuantitativeIncomingChartAt β ξ hT hy S D H cut r out grid C V interaction δ bounds) :
    ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice T) :=
  let Γ := torusFirstStepModePeriodLattice T
  let θ := (torusFirstStepOrientationCharacter y)⁻¹
  let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
  let hθ (x : HexCoord) : ‖θ x‖ = 1 := by
    simp only [θ, AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  let hτ (ν : Fin 2) (x : HexCoord) : ‖τ ν x‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel ν) (D.shell.p ν) x * θ x‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  let A := lastModeSampledIncomingCorrection D H Γ τ hτ (C.κ / 2) C.ρ (zero_lt_one.trans_le C.rho_ge_one)
  fun j => if j < S.J + 1 then h.2.choose j + A j else h.2.choose j

set_option backward.isDefEq.respectTransparency false in
/-- The chart from the incoming certificate is the literal corrected
input in the source recursion. The bare vacuum series converges on the
same site grid (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeSampledQuantitativeIncomingChartAt.corrected_readout
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {T : RGTorusShape} {y : Fin 3 → ℂ}
    {β : ℝ} {ξ : Ξ} {hT : T ∈ F.tori} {hy : IsUnitTwist y} {S : LastModeMovingCoordinates T y}
    {D : AdaptedInfraredCutoffData} {H : SourceCriticalHistory}
    {cut : TorusFirstStepCutoff} {r : ℝ} {n d : ℕ}
    {out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis)}
    {grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)}
    {C : JetFlowConstants} {V δ : ℝ} {interaction : JetKernel D.shell.p}
    {bounds : LastModeSampledIncomingBounds}
    (h : LastModeSampledQuantitativeIncomingChartAt β ξ hT hy S D H cut r out grid C V interaction δ bounds) :
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let G := lastModeSampledIncomingShells D H Γ θ grid
    let order := S.ultravioletSiteLog β ξ hT cut r out
    let W := ∑' j, order j
    let φ := lastModeSpatialGridMap y (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) out grid D.shell.p
    let a i := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let seed := ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp φ)
      (W - grassmannScalarPart n W • 1) + bilinearForm d (Matrix.diagonal a)
    let J := S.J + 1
    let project j := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active j))
    let U := h.corrected
    let read j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid (C.κ / 2) C.ρ
      (infraredScale D.shell j) (U j)
    (∀ j ≤ J, WitnessGridChartBalanced (U j)) ∧ ‖U J‖ ≤ V ∧
    project J (G.action seed J) = project J (read J) ∧
    (∀ j < J, project j (G.action seed j + bilinearForm d (G.kinetic j)) = project j (read j)) ∧
    ∀ b, Summable (fun j => ‖(monomialBasis n).coord b (order j)‖) := by
  intro Γ θ τ G order W φ a seed J project U read
  have hθ (x : HexCoord) : ‖θ x‖ = 1 := by
    simp only [θ, AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hτ (ν : Fin 2) (x : HexCoord) : ‖τ ν x‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel ν) (D.shell.p ν) x * θ x‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hChange j := (incomingCorrection_readout D H Γ θ hθ grid (C.κ / 2) C.ρ hρ hτ j).1
  refine ⟨?_, ?_, ?_, ?_, h.1⟩
  · intro j hj
    by_cases hj' : j < S.J + 1
    · exact (by simpa only [U, LastModeSampledQuantitativeIncomingChartAt.corrected, ite_eq_left hj'] using
        (h.2.choose_spec.1 j hj).add (hChange j))
    · simpa only [U, LastModeSampledQuantitativeIncomingChartAt.corrected, ite_eq_right hj'] using h.2.choose_spec.1 j hj
  · simpa only [U, LastModeSampledQuantitativeIncomingChartAt.corrected, J, ite_eq_right (lt_irrefl (S.J + 1))] using h.2.choose_spec.2.1
  · simpa only [read, U, LastModeSampledQuantitativeIncomingChartAt.corrected, J, ite_eq_right (lt_irrefl (S.J + 1)), seed, W, order, project, φ, a]
      using h.2.choose_spec.2.2.1 J le_rfl
  · intro j hj
    change j < S.J + 1 at hj
    simpa only [read, U, LastModeSampledQuantitativeIncomingChartAt.corrected, ite_eq_left hj, seed, W, order, project, φ, a]
      using h.2.choose_spec.2.2.2.1 j hj

set_option backward.isDefEq.respectTransparency false in
/-- The prefix estimates are on the chart chosen by the quantitative
certificate. The shell consumer's corrected chart adds the kinetic term
only on shells that are integrated. -/
theorem LastModeSampledQuantitativeIncomingChartAt.corrected_prefix
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {T : RGTorusShape} {y : Fin 3 → ℂ}
    {β : ℝ} {ξ : Ξ} {hT : T ∈ F.tori} {hy : IsUnitTwist y} {S : LastModeMovingCoordinates T y}
    {D : AdaptedInfraredCutoffData} {H : SourceCriticalHistory}
    {cut : TorusFirstStepCutoff} {r : ℝ} {n d : ℕ}
    {out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis)}
    {grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)}
    {C : JetFlowConstants} {V δ : ℝ} {interaction : JetKernel D.shell.p}
    {bounds : LastModeSampledIncomingBounds}
    (h : LastModeSampledQuantitativeIncomingChartAt β ξ hT hy S D H cut r out grid C V interaction δ bounds) :
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let hτ (ν : Fin 2) (x : HexCoord) : ‖τ ν x‖ = 1 := by
      change ‖finiteVolumeJetChargeCharacter (jetBlackLabel ν) (D.shell.p ν) x * θ x‖ = 1
      rw [norm_mul, show ‖θ x‖ = 1 by
        change ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1
        rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one], mul_one]
      exact Complex.norm_exp_I_mul_ofReal _
    let A := lastModeSampledIncomingCorrection D H Γ τ hτ (C.κ / 2) C.ρ
      (zero_lt_one.trans_le C.rho_ge_one)
    (∀ j < S.J + 1, h.corrected j = h.2.choose j + A j) ∧
      LastModeSampledIncomingPrefixEstimates D H T hy grid C interaction δ bounds (S.J + 1) h.2.choose := by
  intro Γ θ τ hτ A
  exact ⟨fun j hj => ite_eq_left hj, h.2.choose_spec.2.2.2.2⟩

end TiltedIsing.Impl.Transfer
