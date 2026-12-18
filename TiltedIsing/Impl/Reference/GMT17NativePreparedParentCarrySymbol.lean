-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryNorm
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryNorm
import all TiltedIsing.Impl.Reference.GMT17NativeChartSampler
import TiltedIsing.Impl.RG.JetKernelLocalSymbols
import Mathlib.Tactic

/-! # Active-momentum identity for the localized carry kernel -/

public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open Classical TiltedIsing.Impl.RG GMT17Native GMT17Printed

private theorem carryPosValue (d : ℝ) (w : ℂ) (m : Fin 4 → JetMultiIndex)
    (x : RGAnchoredPositionTuple 3) :
    (preparedParentCarryKernel d w).value 4 (fun i => (i, m i)) x.val =
      if m = (fun _ => JetMultiIndex.zero) ∧ x.val 2 = 0 then
        preparedParentCarryPairRow d w (-x.val 1, -x.val 3) else 0 := by
  let a : Fin 4 → JetLeg := fun i => (i, m i)
  let f := preparedParentCarryRelative d w
  change (Nat.factorial 4 : ℂ)⁻¹ * (∑ π : Equiv.Perm (Fin 4),
    (Equiv.Perm.sign π : ℂ) * jetRestoreRelative chartCellFermi f 4 (a ∘ π) (x.val ∘ π)) = _
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 4))]
  · have hb : InfraredBalancedLabels (fun i => (a i).1) := jetQuarticWord_balanced
    have hA : a = jetQuarticWord ↔ m = (fun _ => JetMultiIndex.zero) := by
      constructor
      · intro h
        funext i
        exact congrArg Prod.snd (congrFun h i)
      · intro h
        subst m
        rfl
    have hpa : a ∘ (1 : Equiv.Perm (Fin 4)) = a := rfl
    have hpx : x.val ∘ (1 : Equiv.Perm (Fin 4)) = x.val := rfl
    rw [hpa, hpx]
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, jetRestoreRelative]
    have hb0 : 2 ≤ (3 + 1) ∧ Even (3 + 1) ∧ InfraredBalancedLabels (fun i => (a i).1) :=
      ⟨by decide, by decide, hb⟩
    rw [if_pos hb0]
    have hz : renormalizedLatticeCharacter (jetWordMomentum chartCellFermi a) (0, 0) = 1 := by
      simp [renormalizedLatticeCharacter, sourceMomentumDot, rgIntegerDisplacement]
    have hanchor : (⟨fun i => x.val i - x.val 0, sub_self _⟩ : RGAnchoredPositionTuple 3) = x := by
      apply Subtype.ext
      funext i
      change x.val i - x.val 0 = x.val i
      rw [show x.val 0 = (0 : ℤ × ℤ) from x.property, sub_zero]
    change (Nat.factorial 4 : ℂ)⁻¹ * (f 3 a
      ⟨fun i => x.val i - x.val 0, sub_self _⟩ *
        renormalizedLatticeCharacter (jetWordMomentum chartCellFermi a) (x.val 0)) = _
    rw [hanchor, x.property, hz, mul_one]
    simp only [f, preparedParentCarryRelative, hA]
    split_ifs <;> norm_num <;> ring
  · intro π _ hπ
    have hA : a ∘ π ≠ jetQuarticWord := by
      intro h
      apply hπ
      apply Equiv.ext
      intro i
      change π i = i
      exact congrArg Prod.fst (congrFun h i)
    simp only [jetRestoreRelative, f, preparedParentCarryRelative, hA, false_and,
      ite_false, mul_zero]
    split_ifs <;> simp
  · simp

/-- The sampled representative tests exactly as the carry defect on
retained cell modes. Both white phases appear on the ordered quartet. -/
theorem preparedParentCarryKernel_symbol (d : ℝ) (hd : 0 < d) (hπ : 2 * d < Real.pi)
    (w : ℂ) (q : Fin 4 → Momentum) (hq₁ : momentumNorm (q 1) ≤ d)
    (hq₃ : momentumNorm (q 3) ≤ d) :
    (preparedParentCarryKernel d w).symbol 3 id q =
      preparedParentCarryTransport w (preparedParentCarryPhase q) := by
  unfold JetKernel.symbol
  rw [Finset.sum_eq_single (fun _ => JetMultiIndex.zero)]
  · have hword : jetWordMultiplier id (fun _ : Fin 4 => JetMultiIndex.zero) q = 1 := by
      simp [jetWordMultiplier]
    rw [hword, mul_one]
    let phase (x : RGAnchoredPositionTuple 3) :=
      Complex.exp (Complex.I * ((∑ i, jetLabelSign (id i) *
        momentumPairing (q i) (rgIntegerDisplacement (x.val i))) : ℂ))
    let F (x : RGAnchoredPositionTuple 3) :=
      (if x.val 2 = 0 then preparedParentCarryPairRow d w (-x.val 1, -x.val 3) else 0) * phase x
    change (∑' x : RGAnchoredPositionTuple 3,
      (preparedParentCarryKernel d w).value 4 (fun i => (i, JetMultiIndex.zero)) x.val * phase x) = _
    have hterm (x : RGAnchoredPositionTuple 3) :
        (preparedParentCarryKernel d w).value 4 (fun i => (i, JetMultiIndex.zero)) x.val * phase x =
          F x := by
      have hv := carryPosValue d w (fun _ => JetMultiIndex.zero) x
      dsimp only [F]
      rw [hv]
      simp only [true_and]
    simp_rw [hterm]
    have hF : Function.support F ⊆ Set.range preparedParentCarryTuple := by
      intro x hx
      rw [mem_range_preparedParentCarryTuple]
      by_contra hn
      exact hx (by simp [F, hn])
    rw [← preparedParentCarryTuple_injective.tsum_eq hF]
    refine (tsum_congr fun xy => ?_).trans (preparedParentCarryPairRow_hasSum d hd hπ w q hq₁ hq₃).tsum_eq
    rcases xy with ⟨x, y⟩
    have h₁ : jetLabelSign (1 : Fin 4) = -1 := rfl
    have h₃ : jetLabelSign (3 : Fin 4) = -1 := rfl
    let X := (preparedParentCarryTuple (x, y) : RGAnchoredPositionTuple 3)
    have h0 : X.val 0 = 0 := rfl
    have hx : X.val 1 = -x := rfl
    have h2 : X.val 2 = 0 := rfl
    have hy : X.val 3 = -y := rfl
    change F X = _
    unfold F phase
    rw [Fin.sum_univ_four, h0, hx, h2, hy]
    simp only [id_eq, h₁, h₃, neg_neg, true_and, ite_true, neg_one_mul]
    have hz (q : Momentum) : momentumPairing q (rgIntegerDisplacement 0) = 0 := by
      simp [momentumPairing, rgIntegerDisplacement]
    simp only [hz, Complex.ofReal_zero, mul_zero, zero_add, add_zero]
    rw [← Complex.exp_add]
    push_cast
    ring
  · intro m _ hm
    have hv (x : RGAnchoredPositionTuple 3) :
        (preparedParentCarryKernel d w).value (3 + 1) (fun i => (id i, m i)) x.val = 0 := by
      change (preparedParentCarryKernel d w).value 4 (fun i => (i, m i)) x.val = 0
      rw [carryPosValue]
      simp [hm]
    simp only [hv, zero_mul, tsum_zero]
  · simp

private theorem chartCellSampler_includes_euclidean_inner (D : InfraredShellData) {l : ℕ}
    (hl : 1 ≤ l) (q : Momentum) (hq : cutoffLift l (-chartCellMomentum q) ≠ 0) :
    momentumNorm q < chartCellSamplingRadius D l := by
  let p := -chartCellMomentum q
  have hp : (2 : ℝ) ^ l * momentumNorm p < 2 * Real.pi / 3 := by
    apply lt_of_not_ge
    intro h
    cases l with
    | zero => omega
    | succ l =>
      apply hq
      exact theta_zero width_pos width_le_half_pi (by unfold width; linarith)
  have h' : momentumNorm p < (2 * Real.pi / 3) / (2 : ℝ) ^ l :=
    (lt_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  calc
    _ = Real.sqrt 2 * momentumNorm p := chartCellMomentum_norm q
    _ < Real.sqrt 2 * ((2 * Real.pi / 3) / (2 : ℝ) ^ l) :=
      mul_lt_mul_of_pos_left h' (by positivity)
    _ ≤ chartCellSamplingRadius D l := by
      unfold chartCellSamplingRadius
      rw [max_eq_left hl, ← mul_div_assoc]
      exact le_max_right _ _

/-- The normed representative agrees with the actual carry defect
on the active inner modes of the folded native chart. -/
theorem preparedParentCarryKernel_symbol_onActive (D : InfraredShellData) (l : ℕ)
    (hl : 1 ≤ l) (w : ℂ) (q : Fin 4 → Momentum)
    (h₁ : cutoffLift l (-chartCellMomentum (q 1)) ≠ 0)
    (h₃ : cutoffLift l (-chartCellMomentum (q 3)) ≠ 0) :
    (preparedParentCarryKernel (chartCellSamplingRadius D l) w).symbol 3 id q =
      preparedParentCarryTransport w (preparedParentCarryPhase q) :=
  preparedParentCarryKernel_symbol _ (chartCellSamplingRadius_pos D l)
    (by linarith [chartCellSamplingRadius_lt D l]) w q
    (chartCellSampler_includes_euclidean_inner D hl _ h₁).le
    (chartCellSampler_includes_euclidean_inner D hl _ h₃).le

end TiltedIsing.Impl.Reference.GMT17NativeShell
