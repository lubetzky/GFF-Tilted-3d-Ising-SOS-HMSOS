-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4TaggedPrefix
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4BirthActivity

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CovarianceLinear
import Mathlib.Tactic

/-! # Observation of the ordinary initial tag at a moving positive shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Reindex a positive observation of the initial tag on the canonical
ordinary addresses. The observation can include both the fixed trim and
the dimensionless local readout. -/
theorem KernelChart.item4AddressedOut_succ_taggedObservation
    (D : KernelChart) (V : JetKernel D.p) (u : ℕ → JetFlowLocalVector × ℂ)
    (g : ℕ → JetKernelOneStepPairingData D.p) (j : ℕ) (F : JetKernel D.p → ℝ≥0∞) :
    let H : Hist (j + 1) := fun i => u i.val
    let R := (D.item4AddressedOut V u g j).map (D.rem (j + 1))
    let P := D.item4AddressedOut V u g (j + 1)
    let O := (D.rootInput H (R.insert (D.oldLocal H))).contract (g (j + 1))
    (∑' i : {i : P.Ix // P.initialR i = true}, F (P.term i.val)) =
      (∑' i : {i : O.Ix // O.initialR i = true}, F (O.term i.val)) := by
  intro H R P O
  let e : {i : P.Ix // P.initialR i = true} ≃ {i : O.Ix // O.initialR i = true} :=
    { toFun := fun i => ⟨i.val, (D.item4AddressedOut_succ_initialR V u g j i.val).symm.trans i.property⟩
      invFun := fun i => ⟨i.val, (D.item4AddressedOut_succ_initialR V u g j i.val).trans i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑' i : {i : P.Ix // P.initialR i = true}, F (O.term (e i).val) :=
      tsum_congr fun i => congrArg F (D.item4AddressedOut_succ_term V u g j R.initialR i.val)
    _ = _ := e.tsum_eq (fun i : {i : O.Ix // O.initialR i = true} => F (O.term i.val))

/-- The ordinary tag has a dimensionless observation bound at each
positive shell. Its raw bound is used only at that shell, from the
previous fixed trim. In particular a tagged ratio birth can use the
wide degree weight without losing any of the initial-tag memory. -/
theorem KernelChart.item4_taggedObservation_step_of_wideMass (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧
      ∀ b c₁ cΓ M A : ℝ, 1 ≤ b → 0 < c₁ → 0 < cΓ → 1 ≤ M → 0 ≤ A →
      Real.sqrt cΓ / b ≤ 6 / 125 →
      C * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 →
      ∃ B ε₀ : ℝ, 0 < B ∧ 0 < ε₀ ∧
      ∀ (V : JetKernel D.p) (u : ℕ → JetFlowLocalVector × ℂ)
        (g : ℕ → JetKernelOneStepPairingData D.p) (j : ℕ) (ε m : ℝ),
        0 ≤ ε → ε ≤ ε₀ → 0 ≤ m →
        let H : Hist (j + 1) := fun l => u l.val
        let s := infraredScale D.shell (j + 1)
        let G := rescalePairing (g (j + 1)) (1 + KernelChart.z H)⁻¹
        let R := (D.item4AddressedOut V u g j).map (D.rem (j + 1))
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ‖(H (Fin.last (j + 1))).1‖ ≤ ε → ‖KernelChart.z H‖ ≤ ε →
        (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal (A * ε) →
        (match D.loc with
          | .taylor => Nonempty (JetKernelTreeShellControl G (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
          | .sine => Nonempty (SineBranchShellControl G κ s c₁ cΓ M)) →
        (∑' i : {i : R.Ix // R.initialR i = true}, wickJoinedNormAt (R.term i.val) κ b s) ≤
          ENNReal.ofReal m →
        let O := D.item4AddressedOut V u g (j + 1)
        (∑' i : {i : O.Ix // O.initialR i = true}, D.item4OutputActivity (j + 1) κ b (O.term i.val)) ≤
          ENNReal.ofReal (B * m) := by
  obtain ⟨cap, hcap, hStep⟩ := D.item4_taggedTrim_decayStep_of_wideMass
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, hStep⟩ := hStep κ hκ hκcap
  obtain ⟨L, hL, hRead⟩ := D.item4_outputActivity_sum_le_of_raw_and_trim κ hκ
  refine ⟨C, hC, ?_⟩
  intro b c₁ cΓ M A hb hc₁ hcΓ hM hA hGram hSelf
  obtain ⟨ε₀, hε₀, hStep⟩ := hStep b c₁ cΓ M A hb hc₁ hcΓ hM hA hGram hSelf
  let a := (2 : ℝ) ^ (-(15 / 16 : ℝ)) + (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 + 2)
  have ha : 0 ≤ a := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    have hconst : 0 ≤ jetKernelOneStepSelfConstant := by linarith
    dsimp only [a]
    positivity
  have hDecay : 0 < jetFlowDecay := Real.rpow_pos_of_pos (by norm_num) _
  let e : ℝ := min ε₀ (1 / 96)
  let B : ℝ := jetFlowDecay + L * b⁻¹ ^ 2 * a
  have he : 0 < e := lt_min hε₀ (by norm_num)
  have hB : 0 < B := add_pos_of_pos_of_nonneg hDecay (by positivity)
  refine ⟨B, e, hB, he, ?_⟩
  intro V u g j ε m hε hε₀ hm H s G R hv hLoc hz hWide hShell hTag O
  let ζ := 1 + KernelChart.z H
  have hz' : ‖ζ - 1‖ ≤ 1 / 96 := by
    simpa only [ζ, add_sub_cancel_left] using hz.trans (hε₀.trans (min_le_right _ _))
  have hζ : ζ ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, norm_one] at hz'
    norm_num at hz'
  have hG : rescalePairing G ζ = g (j + 1) := by
    have h := item4_rescalePairing_cancel (g (j + 1)) ζ⁻¹ (inv_ne_zero hζ)
    simpa only [G, inv_inv, ζ] using h
  obtain ⟨hTrim, hRaw⟩ := hStep ε m hε (hε₀.trans (min_le_left _ _)) hm H R G hv hLoc hz hWide hShell
    (fun i => D.rem_isIrrelevant _ _) hTag
  rw [hG] at hTrim hRaw
  let O' := (D.rootInput H (R.insert (D.oldLocal H))).contract (g (j + 1))
  let K : {i : O'.Ix // O'.initialR i = true} → JetKernel D.p := fun i => O'.term i.val
  rw [D.item4AddressedOut_succ_taggedObservation V u g j (D.item4OutputActivity (j + 1) κ b)]
  exact (hRead b hb (j + 1) K (a * m) (jetFlowDecay * m)
    (mul_nonneg ha hm) (mul_nonneg hDecay.le hm) hRaw hTrim).trans_eq
      (congrArg ENNReal.ofReal (by dsimp only [B]; ring))

end TiltedIsing.Impl.RG.Packet3
