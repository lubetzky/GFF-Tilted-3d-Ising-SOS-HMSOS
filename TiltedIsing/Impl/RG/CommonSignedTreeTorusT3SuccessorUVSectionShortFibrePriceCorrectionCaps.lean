-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceScalarCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePricePressureSelection
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeNativeBudget

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Weak51
open scoped Topology

/-- Choose the correction-shell constants before the degree weight and scale.
The tuned-source bound makes the compensated inverse small on a common
temperature event for every point of the selected packet. -/
theorem uvSectionS8Short_correctionCaps_of_supportBound
    (W : CoefficientRgCompactLiquidWeightSet) {support : ℝ} (hSupport : 0 < support) :
    ∃ bRate cInt cGram : ℝ, 0 < bRate ∧ 0 < cInt ∧ 0 < cGram ∧
    ∀ (ε : ConditionalRGDegreeParameter) {ρ cInt' cGram' cPoint' : ℝ},
      0 < ρ → 0 < cInt' → 0 < cGram' → 8 * Real.sqrt cGram' ≤ ρ →
      16 * Real.sqrt cGram ≤ ρ →
      ∃ δ cap : ℝ, 0 < δ ∧ 0 < cap ∧
      ∀ {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b),
        s.val ≤ cap → b ≤ 1 →
        VacuumPlanarMemberScaleCaps ε s.val b ρ δ cInt cGram cInt' cGram' cPoint' ∧
        ∀ {Cd cd Y : ℝ}, 0 < cd → ∀ᶠ β : ℝ in atTop,
          ∀ (i : W.weights) (z : DressedSourceParameter s.val b),
            ‖z.val‖ ≤ Y * coefficientRgMovingScale Cd cd β →
            let S := sourceFastSetup (P.fast i) z
            let O := P.O i z
            Nonempty (JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
              bRate S.s0.val cInt cGram) ∧
            ‖S.y‖ ≤ S.s0.val ∧ 6 * Fintype.card JetLeg * cInt * ‖S.y‖ ≤ 1 / 2 := by
  obtain ⟨cap₀, bRate, cInt, cGram, _, _, _, _, hCap₀, hbRate, hcInt, hcGram, _, _, _, _, hShell⟩ :=
    physicalVacuumFirstChange_pairingBudgets_of_supportBound support hSupport
  refine ⟨bRate, cInt, cGram, hbRate, hcInt, hcGram, ?_⟩
  intro ε ρ cInt' cGram' cPoint' hρ hcInt' hcGram' hGram' hGram
  have hτ : Real.sqrt cGram / ρ ≤ 1 / 16 := (div_le_iff₀ hρ).mpr (by linarith)
  have hTwo : (1 : ℝ) / Real.sqrt 2 ≤ 23 / 32 := by
    have h : (32 / 23 : ℝ) ≤ Real.sqrt 2 := by
      apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
      norm_num
    exact (div_le_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr (by linarith)
  obtain ⟨δ, cap, hδ, hCap, hCapLe, hCaps⟩ :=
    uvSectionS8Short_memberScaleCaps_of_fixedDegreeWeight ε
      (Cpoint' := cPoint') hρ hcInt hcGram hcInt' hcGram' hCap₀ hGram' (by linarith) (by linarith)
  refine ⟨δ, cap, hδ, hCap, ?_⟩
  intro s b P hs hb
  refine ⟨hCaps s.val b s.property hs hb, ?_⟩
  intro Cd cd Y hcd
  let q : ℝ := 6 * Fintype.card JetLeg * cInt
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hExp : Tendsto (fun β : ℝ => Real.exp (-cd * β ^ (2/5 : ℝ))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/5)).const_mul_atTop hcd)
    simpa only [Function.comp_def, neg_mul] using h
  have hSmall : Tendsto (fun β : ℝ => q * (Y * coefficientRgMovingScale Cd cd β)) atTop (𝓝 0) := by
    simpa only [coefficientRgMovingScale, Real.rpow_eq_pow, mul_zero] using
      (tendsto_const_nhds (x := q)).mul ((tendsto_const_nhds (x := Y)).mul
        ((tendsto_const_nhds (x := Cd)).mul hExp))
  filter_upwards [(tendsto_order.mp hSmall).2 (1/2) (by norm_num)] with β hSmallβ
  intro i z hz S O
  have hScale : infraredScale O.shell 0 = S.s0.val := by
    have hScaleOuter : (P.O i z).shell.dStar = s :=
      (P.chart i z).1.trans (show (P.fast i).s₀ = s from rfl)
    change infraredScale (P.O i z).shell 0 = s.val
    simp only [infraredScale, hScaleOuter, pow_zero, div_one]
  have hCtrl := (hShell i.val (P.fast i) rfl (P.support_eq i).le
    (hs.trans hCapLe) z O (P.chart i z)).1.1
  rw [hScale] at hCtrl
  refine ⟨hCtrl, ?_, (mul_le_mul_of_nonneg_left hz hq).trans hSmallβ.le⟩
  change ‖z.val‖ ≤ s.val
  exact (vacuumPlanar_memberParameter_norm_le z.val).trans
    (z.property.trans (mul_le_of_le_one_left s.property.le hb))

end TiltedIsing.Impl.RG.Packet3
