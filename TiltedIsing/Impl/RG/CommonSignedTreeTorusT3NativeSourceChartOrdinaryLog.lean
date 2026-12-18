-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartRescaledReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartVacuumReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularSuccessor
import TiltedIsing.Impl.Transfer.WitnessEndpointBarePeriodizedReadout
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPreparedOrderBridge
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridBalance

/-! # The ordinary prepared logarithm on its balanced incoming chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped FirstSourceGaussianBanach

noncomputable section

local instance ordinaryLogReadoutSpace (n : ℕ) : NormedSpace ℂ (Algebra n) :=
  (FirstSourceGaussianBanach.externalAlgebra n).toNormedSpace

local instance ordinaryLogReadoutNorm (Γ : AddSubgroup (ℤ × ℤ)) (n : ℕ) :
    Norm (FiniteVolumeJetChart Γ →L[ℂ] Algebra n) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℂ)

local instance ordinaryLogReadoutRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

local instance ordinaryLogReadoutSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- The actual prepared ordinary logarithm has the projected signed
chart sum and the scalar vacuum sum. This uses equality on the active
incoming modes and projects every order to the actual outgoing modes. -/
theorem physicalT3PreparedStep_ordinaryLog_hasSum_of_chartOrders
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {A : AdaptedInfraredCutoffData} {V : JetKernel A.shell.p}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    (h : PhysicalT3ReferenceHistory A V u) (k : ℕ)
    (P : Algebra G.modes) (κ ρ cg : ℝ) (hρ : 0 < ρ) (hcg : 0 < cg)
    (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hU : WitnessGridChartBalanced U) :
    let D := physicalNativeShellChart A
    let Γ := torusFirstStepModePeriodLattice T
    let τ := G.flavorTwist D
    let s := infraredScale D.shell k
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let g := PhysicalT2BulkHistory.shells A V k
    let X := G.read D κ ρ k U
    let R := ExteriorAlgebra.map (G.projection D k)
    let Q := ExteriorAlgebra.map (G.projection D (k + 1))
    let log := (physicalT3HybridSampledShells G A u).logOrder k P
    let order := finiteVolumeBBFGridOrderChart Γ G.modes τ g κ ρ s cg hρ hs 1 U
    let vac r := grassmannScalarPart G.modes
      (finiteVolumeBBFGridLogCoefficient (finiteVolumeBBFGridCovariance Γ τ G.grid g) LinearMap.id X r)
    R P = R X →
    Summable (fun r => ‖order r‖) → Summable (fun r => ‖vac r‖) →
    let W := Q (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ G.grid κ ρ (s / 2) (∑' r, order r))
    IsNilpotent W ∧ Summable (fun r => ‖log r‖) ∧ HasSum log ((∑' r, vac r) • 1 + W) := by
  intro D Γ τ s hs g X R Q log order vac hIn hOrder hVac W
  let θ := physicalTorusBoundary G
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    simp [θ, physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]
  let site := (Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)).symm
  let H := physicalT3HybridSampledShells G A u
  let C := finiteVolumeBBFGridCovariance Γ τ G.grid g
  have hC : physicalT3HybridCovariance G A u k = C := by
    cases k <;>
      simp only [C, g, physicalT3HybridCovariance, physicalTorusGridMatrix_eq_grid, h.eq_state] <;> rfl
  let read := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ G.grid κ ρ (s / 2)
  have hTerm (r : ℕ) : log r = Q (read (order r)) + vac r • 1 := by
    have hActive := H.logOrder_eq_of_activeInput k r P X
      (coefficientRgRetainedCutoffModes_succ_subset D k _) (physicalT3HybridCovariance_diag G A u k).2
      (by
        change R (P + bilinearForm G.modes 0) = R (X + bilinearForm G.modes 0)
        simpa only [map_add, hIn])
    change log r = H.logOrder k X r at hActive
    rw [hActive, physicalT3HybridSampledShells_logOrder_eq_prepared, hC,
      ← witnessEndpoint_bareGridLogCoefficient_map]
    have hRead : finiteVolumeBBFGridLogCoefficient C LinearMap.id X r =
        read (order r) + vac r • 1 := by
      have hRead := finiteVolumeBBFGridLogCoefficient_eq_chart_add_vacuum
        Γ D.shell.p θ hθ g G.grid site κ ρ s cg hρ hs hcg 1 1 (by simp) U
        ((witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs U).mp hU) r
      have hτ : finiteVolumeBBFFlavorTwist D.shell.p θ = τ := rfl
      dsimp only at hRead
      rw [one_smul, hτ] at hRead
      exact hRead
    rw [hRead]
    simp only [Q, map_add, map_smul, map_one]
    rfl
  have hB : FiniteVolumeJetChart.Balanced (∑' r, order r) := by
    intro k a ha x
    let ev := lp.evalCLM ℂ (fun _ : FiniteVolumeJetIndex Γ => ℂ) 1 ⟨k, a, x⟩
    change ev (∑' r, order r) = 0
    rw [ev.map_tsum hOrder.of_norm]
    have hzero (r : ℕ) : ev (order r) = 0 :=
      finiteVolumeBBFGridOrderChart_balanced Γ G.modes τ g κ ρ s cg hρ hs 1 U hU r k a ha x
    simp only [hzero, tsum_zero]
  have hW : IsNilpotent W := (finiteVolumeBBFGridChartPolynomial_nilpotent_of_balanced Γ D.shell.p
    τ G.grid κ ρ (s / 2) _ hB).map Q
  let coeff := finiteVolumeJetChartCoefficientCLM Γ κ ρ (s / 2) D.shell.p
    (M := Fin 4 × AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) Prod.fst
    (fun a => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a.1, a.2))
    (fun a => finiteVolumeBBFGridField Γ G.grid a.1 a.2)
    (fun k => (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ) / ((k + 2).factorial : ℂ))
    (G.projection D (k + 1))
  let L : FiniteVolumeJetChart Γ →L[ℂ] Algebra G.modes :=
    ∑ i, (coeff i).smulRight (monomialBasis G.modes i)
  have hL (c : FiniteVolumeJetChart Γ) : L c = Q (read c) := by
    simp only [L, coeff, sum_apply, ContinuousLinearMap.smulRight_apply,
      finiteVolumeJetChartCoefficientCLM_apply]
    exact (monomialBasis G.modes).sum_repr (Q (read c))
  have hRN : Summable (fun r => ‖L (order r)‖) := (hOrder.mul_left ‖L‖).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun r => L.le_opNorm (order r))
  have hVN : Summable (fun r => ‖vac r • (1 : Algebra G.modes)‖) :=
    (hVac.mul_right ‖(1 : Algebra G.modes)‖).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun r => (FirstSourceGaussianBanach.externalAlgebra G.modes).norm_smul_le _ _)
  refine ⟨hW, (hRN.add hVN).of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_), ?_⟩
  · rw [hTerm, ← hL]
    exact norm_add_le _ _
  · have hRet : HasSum (fun r => L (order r)) W := by
      have hsum := L.hasSum hOrder.of_norm.hasSum
      rw [hL] at hsum
      exact hsum
    have hLog : log = (fun r => vac r • 1 + L (order r)) := by
      funext r
      rw [hTerm, hL, add_comm]
    rw [hLog]
    exact (hVac.of_norm.hasSum.smul_const (1 : Algebra G.modes)).add hRet

end

end TiltedIsing.Impl.RG.Packet3
