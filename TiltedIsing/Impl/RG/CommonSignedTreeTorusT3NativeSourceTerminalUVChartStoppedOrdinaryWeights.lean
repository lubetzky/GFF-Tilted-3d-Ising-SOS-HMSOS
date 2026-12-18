-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridPhase
public import TiltedIsing.Impl.Transfer.WitnessGridChartBalance
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer
open scoped ENNReal

private theorem stoppedOrdinaryRowNorm_mono
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (K : FiniteVolumeJetRows Γ) {κ κ' ρ ρ' s : ℝ}
    (hκ : κ ≤ κ') (hρ : 0 < ρ) (hρ' : ρ ≤ ρ') (hs : 0 < s) :
    finiteVolumeJetRowNorm Γ K κ ρ s ≤ finiteVolumeJetRowNorm Γ K κ' ρ' s := by
  rw [finiteVolumeJetRowNorm_eq_chart_sum Γ K κ ρ s hρ hs,
    finiteVolumeJetRowNorm_eq_chart_sum Γ K κ' ρ' s (hρ.trans_le hρ') hs]
  refine ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  unfold finiteVolumeJetChartWeight
  have hPos : 0 < ρ' := hρ.trans_le hρ'
  gcongr

/-- Re-encode an ordinary prepared chart and its reference at smaller
weights while preserving the polynomial, balance and winding error. -/
theorem stoppedOrdinary_read_and_error_of_lowerWeights
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (j : ℕ) {κ κ' ρ ρ' : ℝ}
    (hκ : 0 ≤ κ) (hκ' : κ ≤ κ') (hρ : 0 < ρ) (hρ' : ρ ≤ ρ')
    (V : JetKernel D.shell.p)
    (hf : V.FiniteAt κ ρ (infraredScale D.shell j))
    (hf' : V.FiniteAt κ' ρ' (infraredScale D.shell j))
    (u : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hBal : WitnessGridChartBalanced u) :
    ∃ v : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T),
      WitnessGridChartBalanced v ∧ G.read D κ ρ j v = G.read D κ' ρ' j u ∧
      ‖v - G.periodize D hκ hρ j V hf‖ ≤
        ‖u - G.periodize D (hκ.trans hκ') (hρ.trans_le hρ') j V hf'‖ := by
  let Γ := torusFirstStepModePeriodLattice T
  let s := infraredScale D.shell j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let K := finiteVolumeJetChartDecode Γ κ' ρ' s u
  have hMono := stoppedOrdinaryRowNorm_mono Γ K hκ' hρ hρ' hs
  have hFin : finiteVolumeJetRowNorm Γ K κ ρ s < ⊤ := by
    rw [finiteVolumeJetChartDecode_norm Γ κ' ρ' s (hρ.trans_le hρ') hs u] at hMono
    exact hMono.trans_lt ENNReal.ofReal_lt_top
  let v := finiteVolumeJetChartEncode Γ κ ρ s hρ hs K hFin
  have hDec := finiteVolumeJetChartDecode_encode Γ κ ρ s hρ hs K hFin
  have hBal' := (witnessGridChartBalanced_iff_decode Γ κ' ρ' s (hρ.trans_le hρ') hs u).mp hBal
  refine ⟨v, (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs v).mpr ?_, ?_, ?_⟩
  · rw [hDec]
    exact hBal'
  · exact congrArg (fun K => finiteVolumeJetRowPolynomial Γ D.shell.p
      (M := Fin 4 × AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) Prod.fst
      (fun a => finiteVolumeBBFGridMomentum Γ (G.flavorTwist D) (infraredLabelFlavor a.1, a.2))
      (fun a => finiteVolumeBBFGridField Γ G.grid a.1 a.2)
      (fun k => (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ) / ((k + 2).factorial : ℂ)) K) hDec
  · let plane := G.periodize D hκ hρ j V hf
    let plane' := G.periodize D (hκ.trans hκ') (hρ.trans_le hρ') j V hf'
    let τ := G.flavorTwist D
    let phase (n : ℕ) (a : Fin (n+2) → JetLeg) (i : Fin (n+1)) :=
      finiteVolumeBBFGridRowPhase Γ τ (a i.succ).1
    have hPhase (n : ℕ) (a : Fin (n+2) → JetLeg) (i : Fin (n+1)) (γ : Γ) :
        ‖phase n a i γ‖ = 1 :=
      finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p
        (torusFirstStepOrientationCharacter G.twist)⁻¹
        (fun z => by simp [torusFirstStepOrientationCharacter_norm]) (a i.succ).1 γ
    have hPlane : finiteVolumeJetChartDecode Γ κ ρ s plane =
        finiteVolumeJetChartDecode Γ κ' ρ' s plane' :=
      (V.periodizedChart_norm_le Γ phase hPhase κ ρ s hκ hρ hs hf).1.trans
        (V.periodizedChart_norm_le Γ phase hPhase κ' ρ' s
          (hκ.trans hκ') (hρ.trans_le hρ') hs hf').1.symm
    have hSub (k r : ℝ) (a b : FiniteVolumeJetChart Γ) :
        finiteVolumeJetChartDecode Γ k r s (a - b) =
          finiteVolumeJetChartDecode Γ k r s a - finiteVolumeJetChartDecode Γ k r s b := by
      funext n l z
      simp only [finiteVolumeJetChartDecode, lp.coeFn_sub, Pi.sub_apply, sub_div]
    have hDiff : finiteVolumeJetChartDecode Γ κ ρ s (v - plane) =
        finiteVolumeJetChartDecode Γ κ' ρ' s (u - plane') := by
      rw [hSub, hSub, hDec, hPlane]
    apply (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
    rw [← finiteVolumeJetChartDecode_norm Γ κ ρ s hρ hs (v - plane),
      ← finiteVolumeJetChartDecode_norm Γ κ' ρ' s (hρ.trans_le hρ') hs (u - plane'), hDiff]
    exact stoppedOrdinaryRowNorm_mono Γ _ hκ' hρ hρ' hs

end TiltedIsing.Impl.RG.Packet3
