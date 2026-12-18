-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUniformF54Budget
public import TiltedIsing.Impl.Transfer.LastModeMovingSampledOutgoingWinding
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # The winding comparison at the common matched shell constants -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- At the actual matched covariance and ratio, the one-shell winding
comparison only needs a bound on the incoming planar interaction in the
full exponent. The smallness, Gram, reserve, and physical grid
conditions use the shared constants of the stopped flow
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingF54Shell_winding_of_inputBound
    (F : DressedDispersionSourceExactZeroFamily)
    (H B : ℝ) (hH : 0 < H) (hB : 0 < B) (C : JetFlowConstants)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C) :
    ∃ K rate : ℝ, 0 < K ∧ 0 < rate ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi → LastModeF54ShellBudgetAt M H B C →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → H ^ 2 / 4 ≤ (T.scale : ℝ) →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖θ z‖ = 1) →
      ∀ k : ℕ,
      let D := M.infrared
      let Z := M.bulk.referenceNormalization
      let z j := if j = 0 then 0 else Z j / Z (j - 1) - 1
      let g := criticalCausalShells (criticalHalfCutoff D)
        (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) z Z false
      let s := infraredScale D.shell k
      let ζ := (Z (k + 1) : ℂ) / (Z k : ℂ)
      B ≤ (T.scale : ℝ) * s →
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      let κ := C.κ / 2
      let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
      let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
      let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
        (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
      let phase := fun (n : ℕ) (b : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) =>
        (χ (b j.succ)).compAddMonoidHom Γ.subtype
      ∀ (hτ : ∀ v x, ‖τ v x‖ = 1) (hphase : ∀ n b j γ, ‖phase n b j γ‖ = 1),
      ∀ (V : JetKernel D.shell.p) (R : ℝ), 0 ≤ R →
        V.normAt C.κ C.ρ s ≤ ENNReal.ofReal R → (C.c₁ / C.cΓ) * R ≤ 1 →
      ∃ (hV : V.FiniteAt κ C.ρ s)
        (hnext : ((sourceRGGaussianStep D g k V).normalize ζ).FiniteAt κ C.ρ (s / 2)),
        ∀ {d : ℕ}, (Fin d ≃ FiniteVolumeBBFGrid Γ) →
        let u := V.periodizedChart Γ phase hphase κ C.ρ s (half_pos C.κ_pos).le hρ hs hV
        let U := ∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g k) κ C.ρ s C.cΓ hρ hs ζ u r
        let next := (sourceRGGaussianStep D g k V).normalize ζ
        ‖witnessGridChartAlternating Γ τ hτ κ C.ρ (s / 2) hρ (half_pos hs) U -
          next.periodizedChart Γ phase hphase κ C.ρ (s / 2)
            (half_pos C.κ_pos).le hρ (half_pos hs) hnext‖ ≤
            K * R * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * (s / 2))) := by
  letI := lastMode_commonF54SamplingKernel
  obtain ⟨I, _, _, _, _, hI, _, _, _, _, hIbound⟩ :=
    lastMode_uniformMatchedCausalShellBounds_of_smallRatios F
  let κ := C.κ / 2
  let Λ := C.c₁ / C.cΓ
  have hκ : 0 < κ := half_pos C.κ_pos
  have hΛ : 0 < Λ := div_pos C.c₁_pos C.cΓ_pos
  obtain ⟨K, c, rate, hK, hc, hcκ, hrate, hw⟩ :=
    lastMode_physicalSampledShell_sub_bulkStep_winding_le κ H B I Λ hκ hH hB hI κ hκ
  refine ⟨K, rate, hK, hrate, ?_⟩
  intro a β δ w Dk M hP hcut hbudget T hshape hsize θ hθ k D Z z g s ζ hstop Γ τ κ' hs hρ χ phase
    hτ hphase V R hR hV hsmall
  obtain ⟨hmargin, hg, hlift, hline, A, W, hgram, hA, hW⟩ :=
    hbudget.2.2 T hshape θ hθ k hstop k le_rfl
  obtain ⟨S⟩ := hg.1.2
  have hInv : ‖jetAdaptedMomentumInverse D‖ ≤ I := (hIbound a M hP hcut).1
  have hsz : s ≤ 1 := by
    have hsmall := D.shell.chart_radius
    have h := infraredScale_le_dStar D.shell k
    linarith only [hsmall, h, Real.pi_lt_four]
  have hweight : κ + c ≤ C.κ := by dsimp [κ] at hcκ ⊢; linarith only [hcκ]
  have hκle : κ ≤ C.κ := by dsimp [κ]; linarith [C.κ_pos]
  have hV' : V.normAt (κ + c) C.ρ s ≤ ENNReal.ofReal R :=
    (V.normAt_le_of_spatialWeight_le hs.le hweight).trans hV
  have hV₀ : V.normAt κ C.ρ s ≤ ENNReal.ofReal R :=
    (V.normAt_le_of_spatialWeight_le hs.le hκle).trans hV
  have hρV' : V.FiniteAt (κ + c) C.ρ s := hV'.trans_lt ENNReal.ofReal_lt_top
  have hρV₀ : V.FiniteAt κ C.ρ s := hV₀.trans_lt ENNReal.ofReal_lt_top
  have hζ := hbudget.2.1 k
  have hmajor (l m : JetLeg) (x : ℤ × ℤ) :
      ‖finiteVolumeBBFLiftedUnitPairing D τ (g k) s C.cΓ (l, x) (m, 0)‖ *
        jetKernelOneStepLineWeight (κ + c) s x ≤
      ‖finiteVolumeBBFLiftedUnitPairing D τ (g k) s C.cΓ (l, x) (m, 0)‖ *
        jetKernelOneStepLineWeight C.κ s x := by
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold jetKernelOneStepLineWeight
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hweight (Real.sqrt_nonneg _))
  have hsum (l m : JetLeg) := (hlift l m).1.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (hmajor l m)
  have hsumBound (l m : JetLeg) := ((hsum l m).tsum_le_tsum (hmajor l m) (hlift l m).1).trans
    (hlift l m).2
  obtain ⟨hnext, hb⟩ :=
    hw D hInv T hshape hsize θ hθ g k C.c₁ C.cΓ C.cΓ hmargin hg le_rfl le_rfl hstop
      A W hsz hgram hA hW Λ hΛ hsum hsumBound hline V ζ C.ρ hρ hs C.cΓ_pos S hρV'
      R hR (ENNReal.toReal_le_of_le_ofReal hR hV') hsmall
      (hζ.1.trans (hcalc.radius_le.trans (by norm_num))) hζ.2.1
      ((mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hR hV₀) hΛ.le).trans hsmall)
      hζ.2.2 hτ hphase hρV₀
  exact ⟨hρV₀, hnext, fun grid => hb grid⟩

end TiltedIsing.Impl.Transfer
