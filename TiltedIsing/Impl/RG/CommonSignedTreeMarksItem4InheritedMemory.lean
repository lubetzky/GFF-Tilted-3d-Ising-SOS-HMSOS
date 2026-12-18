-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4InheritedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4BirthActivity

import Mathlib.Tactic

/-! # Short memory on the literal suffix of a marked birth -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The fixed-trim mass of an arbitrary birth propagates on the
canonical suffix with (3/4) memory. A whole family or a restricted
family of births can be supplied to this estimate. Each successor uses
its actual perturbed ordinary siblings and the covariances in the
prescribed field units. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_inheritedActivity_suffix_of_widePrefix (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧
      ∀ b c₁ cΓ M A : ℝ, 1 ≤ b → 0 < c₁ → 0 < cΓ → 1 ≤ M → 0 ≤ A →
      Real.sqrt cΓ / b ≤ 6 / 125 →
      C * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 →
      ∃ Cobs ε₀ : ℝ, 0 < Cobs ∧ 0 < ε₀ ∧
      ∀ (ε m : ℝ), 0 < ε → ε ≤ ε₀ → 0 ≤ m →
        ∀ (V : JetKernel D.p) (u : ℕ → JetFlowLocalVector × ℂ)
          (g : ℕ → JetKernelOneStepPairingData D.p) (J k : ℕ) {I : Type} (K : I → JetKernel D.p),
          let R j := (D.item4AddressedOut V u g j).map (D.rem (j + 1))
          (∀ j < J,
            let H : Hist (j + 1) := fun i => u i.val
            let s := infraredScale D.shell (j + 1)
            @JetSamplingKernel.Valid D.sampler D.shell (j + 2) ∧
            ‖(H (Fin.last (j + 1))).1‖ ≤ ε ∧ ‖KernelChart.z H‖ ≤ ε ∧
            (∑' i, wickJoinedNormAt ((R j).term i) κ b s) ≤ ENNReal.ofReal (A * ε) ∧
            ∃ G : JetKernelOneStepPairingData D.p,
              g (j + 1) = rescalePairing G (1 + KernelChart.z H) ∧
              match D.loc with
              | .taylor => Nonempty (JetKernelTreeShellControl G (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
              | .sine => Nonempty (SineBranchShellControl G κ s c₁ cΓ M)) →
          (∑' i, D.item4OutputActivity k κ b (K i)) ≤ ENNReal.ofReal m →
          ∀ n, k + n ≤ J →
            let F := D.item4Propagate V u g k K n
            (∑' i, wickJoinedNormAt (D.rem (k + n + 1) (F i)) κ b (infraredScale D.shell (k + n + 1))) ≤
              ENNReal.ofReal (m * memory (3 / 4) (k + n) k) ∧
            (∑' i, D.item4OutputActivity (k + n) κ b (F i)) ≤
              ENNReal.ofReal (Cobs * m * memory (3 / 4) (k + n) k) := by
  obtain ⟨cap, hcap, hStep⟩ := D.item4_inheritedTrim_step_of_wideMass
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨C, hC, hStep⟩ := hStep κ hκ hk
  refine ⟨C, hC, ?_⟩
  intro b c₁ cΓ M A hb h₁ hΓ hM hA hGram hSelf
  obtain ⟨ε₀, hε₀, hStep⟩ := hStep b c₁ cΓ M A hb h₁ hΓ hM hA hGram hSelf
  obtain ⟨L₀, hL₀, hRead⟩ := D.item4_outputActivity_sum_le_of_raw_and_trim κ hκ
  let Lread := L₀ * b⁻¹ ^ 2
  let a := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  let B := a + (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 + 2)
  let C₀ := jetFlowDecay + Lread * B
  let q := (2 : ℝ) ^ (3 / 4 : ℝ)
  let Cobs := max 1 (q * C₀)
  have hJ : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hB : 0 ≤ B := by dsimp only [B, a]; positivity
  have hDecay : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀, Lread]; positivity
  refine ⟨Cobs, ε₀, zero_lt_one.trans_le (le_max_left _ _), hε₀, ?_⟩
  intro ε m hε hεcap hm V u g J k I K R hData hSeed
  have hTrimSeed : (∑' i, wickJoinedNormAt (D.rem (k + 1) (K i)) κ b
      (infraredScale D.shell (k + 1))) ≤ ENNReal.ofReal m := by
    refine (ENNReal.tsum_le_tsum (g := fun i => D.item4OutputActivity k κ b (K i)) ?_).trans hSeed
    intro i
    exact le_add_of_nonneg_right bot_le
  have hMass (n : ℕ) (hn : k + n ≤ J) :
      (∑' i, wickJoinedNormAt (D.rem (k + n + 1) (D.item4Propagate V u g k K n i)) κ b
        (infraredScale D.shell (k + n + 1))) ≤ ENNReal.ofReal (m * jetFlowDecay ^ n) ∧
      (∑' i, D.item4OutputActivity (k + n) κ b (D.item4Propagate V u g k K n i)) ≤
        ENNReal.ofReal (if n = 0 then m else C₀ * (m * jetFlowDecay ^ (n - 1))) := by
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_zero, Item4SuffixIx, KernelChart.item4Propagate, pow_zero, mul_one] using hTrimSeed
      · simpa only [Nat.add_zero, Item4SuffixIx, KernelChart.item4Propagate, ite_true] using hSeed
    | succ n ih =>
      let j := k + n
      have hj : j < J := by dsimp only [j]; omega
      obtain ⟨hv, hLoc, hz, hWide, G, hG, hShell⟩ := hData j hj
      let H : Hist (j + 1) := fun i => u i.val
      let L (i : Item4SuffixIx k I n) := D.rem (j + 1) (D.item4Propagate V u g k K n i)
      have hL : ∀ i, (L i).IsIrrelevant := fun _ => D.rem_isIrrelevant _ _
      have h := hStep ε (m * jetFlowDecay ^ n) hε hεcap (mul_nonneg hm (pow_nonneg hDecay _))
        H (R j) L G hv hLoc hz hWide hShell (fun i => D.rem_isIrrelevant _ _) hL
        (ih (by dsimp only [j] at hj; exact hj.le)).1
      let U := D.rootInput H ((R j).insert (D.oldLocal H))
      let ζ := 1 + KernelChart.z H
      let Z (g' : JetKernelOneStepPairingData D.p) (i : Item4SuffixIx k I (n + 1)) :=
        U.endpointMarkedContract g' (fun a => ((L a).normalize ζ)) i
      let F := D.item4Propagate V u g k K (n + 1)
      have hTerm (i : Item4SuffixIx k I (n + 1)) : F i = Z (rescalePairing G ζ) i :=
        congrArg (fun g' => Z g' i) hG
      have hNext :
          (∑' i, wickJoinedNormAt (D.rem (j + 2) (F i)) κ b (infraredScale D.shell (j + 2))) ≤
            ENNReal.ofReal (jetFlowDecay * (m * jetFlowDecay ^ n)) := by
        simp_rw [hTerm]
        exact h.1
      have hRaw : (∑' i, (F i).normAt κ b (infraredScale D.shell (j + 2))) ≤
          ENNReal.ofReal (B * (m * jetFlowDecay ^ n)) := by
        simp_rw [hTerm]
        exact h.2
      refine ⟨hNext.trans_eq ?_, ?_⟩
      · rw [pow_succ]
        congr 1
        ring
      · have hm' := mul_nonneg hm (pow_nonneg hDecay n)
        have hOut := hRead b hb (j + 1) F _ _ (mul_nonneg hB hm') (mul_nonneg hDecay hm') hRaw hNext
        exact hOut.trans_eq (congrArg ENNReal.ofReal (by
          simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
          dsimp only [C₀, Lread]
          ring))
  intro n hn F
  have hmem (n : ℕ) : jetFlowDecay ^ n ≤ memory (3 / 4) (k + n) k := by
    unfold jetFlowDecay memory
    rw [Nat.add_sub_cancel_left, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨(hMass n hn).1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hmem n) hm)), ?_⟩
  refine (hMass n hn).2.trans (ENNReal.ofReal_le_ofReal ?_)
  cases n with
  | zero =>
    simp only [ite_true, Nat.add_zero, memory, Nat.sub_self, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    exact le_mul_of_one_le_left hm (le_max_left _ _)
  | succ n =>
    have hmem' : jetFlowDecay ^ n ≤ q * memory (3 / 4) (k + (n + 1)) k := by
      unfold jetFlowDecay memory
      rw [Nat.add_sub_cancel_left, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp only [q]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
    calc
      _ ≤ C₀ * (m * (q * memory (3 / 4) (k + (n + 1)) k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmem' hm) hC₀
      _ = (q * C₀) * m * memory (3 / 4) (k + (n + 1)) k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hm)
        (Real.rpow_nonneg (by norm_num) _)

end TiltedIsing.Impl.RG.Packet3
