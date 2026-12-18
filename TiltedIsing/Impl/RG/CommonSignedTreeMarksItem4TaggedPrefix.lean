-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4TaggedStep

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4DegreePayment
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSinePrefixReserve
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Uniform propagation of the ordinary initial tag -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

private theorem item4_memory_mul_decay (j : ℕ) :
    jetFlowDecay * memory (3 / 4) (j + 1) 0 ≤ memory (3 / 4) (j + 2) 0 := by
  unfold jetFlowDecay memory
  rw [Nat.sub_zero, Nat.sub_zero, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

/-- The tagged part of one ordinary step contracts by `jetFlowDecay`
at the wide budget. The two charts charge their own local activity and
use the same positive bound for the tagged part. -/
theorem KernelChart.item4_taggedTrim_decayStep_of_wideMass (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧
      ∀ b c₁ cΓ M A : ℝ, 1 ≤ b → 0 < c₁ → 0 < cΓ → 1 ≤ M → 0 ≤ A →
      Real.sqrt cΓ / b ≤ 6 / 125 →
      C * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (ε m : ℝ), 0 ≤ ε → ε ≤ ε₀ → 0 ≤ m →
        ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p) (g : JetKernelOneStepPairingData D.p),
          @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
          ‖(H (Fin.last (j + 1))).1‖ ≤ ε → ‖KernelChart.z H‖ ≤ ε →
          let s := infraredScale D.shell (j + 1)
          (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal (A * ε) →
          (match D.loc with
            | .taylor => Nonempty (JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            | .sine => Nonempty (SineBranchShellControl g κ s c₁ cΓ M)) →
          (∀ i, (R.term i).IsIrrelevant) →
          (∑' i : {i : R.Ix // R.initialR i = true}, wickJoinedNormAt (R.term i.val) κ b s) ≤
            ENNReal.ofReal m →
          let O := (D.rootInput H (R.insert (D.oldLocal H))).contract
            (rescalePairing g (1 + KernelChart.z H))
          (∑' i : {i : O.Ix // O.initialR i = true}, wickJoinedNormAt (D.rem (j + 2) (O.term i.val))
            κ b (infraredScale D.shell (j + 2))) ≤ ENNReal.ofReal (jetFlowDecay * m) ∧
          (∑' i : {i : O.Ix // O.initialR i = true}, (O.term i.val).normAt κ b (infraredScale D.shell (j + 2))) ≤
            ENNReal.ofReal (((2 : ℝ) ^ (-(15 / 16 : ℝ)) +
              (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 + 2)) * m) := by
  obtain ⟨cap, hcap, hstep⟩ := D.item4_taggedTrim_step_of_pairing
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨C, hC, hstep⟩ := hstep κ hκ hk
  refine ⟨C, hC, ?_⟩
  intro b c₁ cΓ M A hb h₁ hΓ hM hA hτ hSelf
  let U := ‖D.unitJet‖
  let L₁ := (6 * b ^ 2 + b ^ 4) * (1 + 2 * U) + (b * 2) ^ 4
  let L₂ := M * (b ^ 4 * (10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖))
  let L := max L₁ L₂
  let a := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  let lam := c₁ / cΓ
  have hL₁ : 0 < L₁ := by dsimp [L₁, U]; positivity
  have hL₂ : 0 < L₂ := by dsimp [L₂]; positivity
  have hL : 0 < L := hL₁.trans_le (le_max_left _ _)
  have hlam : 0 < lam := div_pos h₁ hΓ
  have hgap : 0 < jetFlowDecay - a := sub_pos.mpr jetSharp_rate_gap
  let ε₀ := min (1 / 96 : ℝ)
    (min (1 / (lam * (A + L))) ((jetFlowDecay - a) / (4 * C * lam * (A + L))))
  have hAL : 0 < A + L := add_pos_of_nonneg_of_pos hA hL
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε m hε hεcap hm j H R g hv hLoc hz s hWide hShell hI hTag
  let x := (A + L) * ε
  have hx : 0 ≤ x := mul_nonneg hAL.le hε
  have he96 : ε ≤ 1 / 96 := hεcap.trans (min_le_left _ _)
  have hxsmall : lam * x ≤ 1 := by
    have h := (le_div_iff₀ (mul_pos hlam hAL)).mp
      ((hεcap.trans (min_le_right _ _)).trans (min_le_left _ _))
    simpa only [x, mul_assoc, mul_left_comm, mul_comm] using h
  have hbranch : C * (2 * lam * x) ≤ (jetFlowDecay - a) / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * C * lam * (A + L))).mp
      ((hεcap.trans (min_le_right _ _)).trans (min_le_right _ _))
    dsimp only [x]
    linarith only [show 2 * (C * (2 * lam * ((A + L) * ε))) ≤ jetFlowDecay - a by
      convert h using 1
      ring]
  have hrate : a + C * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 +
      2 * lam * x) ≤ jetFlowDecay := by dsimp only [a] at *; linarith only [hbranch, hSelf]
  have hRaw : a + (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 + 2 * lam * x) ≤
      a + (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 + 2) := by
    have h := mul_le_mul_of_nonneg_left hxsmall (by norm_num : 0 ≤ (2 : ℝ))
    linarith only [h]
  let ζ := 1 + KernelChart.z H
  have hz' : ‖ζ - 1‖ ≤ 1 / 96 := by
    rw [show ζ - 1 = KernelChart.z H by dsimp [ζ]; ring]
    exact hz.trans he96
  have hne : ζ ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, norm_one] at hz'
    norm_num at hz'
  have hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have hh := (item4_positive_counting_degree_margin ζ hz' b cΓ hτ).1
    linarith only [hh, hτ]
  have hnu w : ‖(H (Fin.last (j + 1))).1.1 w‖ ≤ ε :=
    (norm_le_pi_norm _ w).trans ((norm_fst_le _).trans hLoc)
  have hSlope w d : ‖(H (Fin.last (j + 1))).1.2.1 w d‖ ≤ ε :=
    (norm_le_pi_norm _ d).trans ((norm_le_pi_norm _ w).trans
        ((norm_fst_le _).trans ((norm_snd_le _).trans hLoc)))
  have hQuartic : ‖(H (Fin.last (j + 1))).1.2.2‖ ≤ ε :=
    (norm_snd_le _).trans ((norm_snd_le _).trans hLoc)
  have hfin (i : R.Ix) : wickJoinedNormAt (R.term i) κ b s < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hWide.trans_lt ENNReal.ofReal_lt_top)
  have hT (hD : D.loc = .taylor) :
      (∑' i, wickJoinedNormAt ((D.taylorMarkInput H R).term i) κ b s) ≤ ENNReal.ofReal x := by
    have h := D.taylorMarkInput_joinedMass_le hD H R κ b ε U (by positivity)
      hε (he96.trans (by norm_num)) (norm_nonneg _) (fun w d => (norm_le_pi_norm _ d).trans (norm_le_pi_norm _ w))
      hnu hSlope hQuartic hz
    refine h.trans ((add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_left L₁ L₂) hε)) hWide).trans_eq ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg hL.le hε) (mul_nonneg hA hε)]
    congr 1
    dsimp only [x]
    ring
  cases hD : D.loc
  · rw [hD] at hShell
    obtain ⟨P⟩ := hShell
    have hh := hstep H R g hv hb (by norm_num : (0 : ℝ) ≤ 0) P (hz.trans he96)
      hreserve hI hfin x m hx hm hxsmall hTag hT (fun he => Loc.noConfusion (hD.symm.trans he))
    exact ⟨hh.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hrate hm)),
      hh.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hRaw hm))⟩
  · rw [hD] at hShell
    obtain ⟨P⟩ := hShell
    have hl := sineLocalCost_le D b hb (H (Fin.last (j + 1))).1 (KernelChart.z H) ε
      (he96.trans (by norm_num)) hnu hSlope hQuartic hz
    have hlocal : M * D.oldUnitWeightedLocalCost b (H (Fin.last (j + 1))).1 (KernelChart.z H) ≤ L * ε :=
      (mul_le_mul_of_nonneg_left hl (zero_le_one.trans hM)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right L₁ L₂) hε)
    have hbMass := (D.sineInputActivity_sum_le_of_joined H R κ b P.radius M
      (zero_lt_one.trans_le hb) P.radius_nonneg hM P.radius_le hfin).trans
        (add_le_add hWide (ENNReal.ofReal_le_ofReal hlocal))
    have hbMass' := hbMass.trans_eq (by
      rw [← ENNReal.ofReal_add (mul_nonneg hA hε) (mul_nonneg hL.le hε), ← add_mul])
    have hh := hstep H R g hv hb P.radius_nonneg P.shell (hz.trans he96) hreserve hI hfin
      x m hx hm hxsmall hTag hT (fun _ => ⟨P.displacement, P.lines, hbMass'⟩)
    exact ⟨hh.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hrate hm)),
      hh.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hRaw hm))⟩

/-- The ordinary initial-tagged family on explicit prepared pairings keeps
its shell-zero activity and the (3/4) memory. Once the Gram-to-degree
margin is fixed, only one activity threshold is needed in the induction.
The untagged wide mass supplies the siblings at each branch.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_taggedTrim_prefix_of_wideMass (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧
      ∀ b c₁ cΓ M A : ℝ, 1 ≤ b → 0 < c₁ → 0 < cΓ → 1 ≤ M → 0 ≤ A →
      Real.sqrt cΓ / b ≤ 6 / 125 →
      C * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (ε m₀ : ℝ) (V : JetKernel D.p) (u : ℕ → JetFlowLocalVector × ℂ)
        (g : ℕ → JetKernelOneStepPairingData D.p) (J : ℕ),
        0 ≤ ε → ε ≤ ε₀ → 0 ≤ m₀ →
        let O j := D.item4AddressedOut V u g j
        let R j := (O j).map (D.rem (j + 1))
        (∑' i : {i : (R 0).Ix // (R 0).initialR i = true},
          wickJoinedNormAt ((R 0).term i.val) κ b (infraredScale D.shell 1)) ≤
            ENNReal.ofReal (m₀ * memory (3 / 4) 1 0) →
        (∀ j < J,
          let H : Hist (j + 1) := fun i => u i.val
          let s := infraredScale D.shell (j + 1)
          let ζ := 1 + KernelChart.z H
          let G := rescalePairing (g (j + 1)) ζ⁻¹
          @JetSamplingKernel.Valid D.sampler D.shell (j + 2) ∧
          ‖(H (Fin.last (j + 1))).1‖ ≤ ε ∧ ‖KernelChart.z H‖ ≤ ε ∧
          (∑' i, wickJoinedNormAt ((R j).term i) κ b s) ≤ ENNReal.ofReal (A * ε) ∧
          match D.loc with
          | .taylor => Nonempty (JetKernelTreeShellControl G (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
          | .sine => Nonempty (SineBranchShellControl G κ s c₁ cΓ M)) →
        ∀ j ≤ J,
          (∑' i : {i : (R j).Ix // (R j).initialR i = true},
            wickJoinedNormAt ((R j).term i.val) κ b (infraredScale D.shell (j + 1))) ≤
            ENNReal.ofReal (m₀ * memory (3 / 4) (j + 1) 0) := by
  obtain ⟨cap, hcap, hstep⟩ := D.item4_taggedTrim_decayStep_of_wideMass
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨C, hC, hstep⟩ := hstep κ hκ hk
  refine ⟨C, hC, ?_⟩
  intro b c₁ cΓ M A hb h₁ hΓ hM hA hτ hSelf
  obtain ⟨ε₀, hε₀, hstep⟩ := hstep b c₁ cΓ M A hb h₁ hΓ hM hA hτ hSelf
  refine ⟨min ε₀ (1 / 96), lt_min hε₀ (by norm_num), ?_⟩
  intro ε m₀ V u g J hε hεcap hm₀ O R hBase hData
  have he96 : ε ≤ 1 / 96 := hεcap.trans (min_le_right _ _)
  intro j hj
  induction j with
  | zero => exact hBase
  | succ j ih =>
    have hj' := Nat.lt_of_succ_le hj
    obtain ⟨hv, hLoc, hz, hWide, hShell⟩ := hData j hj'
    let H : Hist (j + 1) := fun i => u i.val
    let ζ := 1 + KernelChart.z H
    let G := rescalePairing (g (j + 1)) ζ⁻¹
    let m := m₀ * memory (3 / 4) (j + 1) 0
    have hm : 0 ≤ m := mul_nonneg hm₀ (Real.rpow_nonneg (by norm_num) _)
    have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by
      simpa only [ζ, add_sub_cancel_left] using hz.trans he96
    have hne : ζ ≠ 0 := by
      intro h
      rw [h, zero_sub, norm_neg, norm_one] at hζ
      norm_num at hζ
    have hStep := hstep ε m hε (hεcap.trans (min_le_left _ _)) hm H (R j) G hv hLoc hz hWide hShell
      (fun i => D.rem_isIrrelevant _ _) (ih hj'.le)
    have hG : rescalePairing G ζ = g (j + 1) := by
      have hv' : (rescalePairing G ζ).value = (g (j + 1)).value := by
        funext l n
        change ζ * (ζ⁻¹ * (g (j + 1)).value l n) = _
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      generalize rescalePairing G ζ = P at hv' ⊢
      generalize g (j + 1) = Q at hv' ⊢
      cases P
      cases Q
      cases hv'
      rfl
    rw [hG] at hStep
    obtain ⟨hStep, _⟩ := hStep
    refine (D.item4AddressedOut_succ_taggedTrimMass V u g j κ b).le.trans
      (hStep.trans (ENNReal.ofReal_le_ofReal ?_))
    dsimp only [m]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (item4_memory_mul_decay j) hm₀

end TiltedIsing.Impl.RG.Packet3
