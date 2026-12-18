-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingMassReadout
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledWideOrdinaryBudget
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkIncoming
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkSelection
import TiltedIsing.Impl.RG.JetKernelOneStepInputNormSeries
import Mathlib.Tactic

/-! # Certified child profile bounds at each labelled source allocation -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Lozenge RG
open scoped Classical ENNReal

/-- The physical winding profiles use the selected source-free input
and all labelled Taylor tuples in its certified marked history. Their
colour and complete-degree sums have exactly the two masses used by
the arity bound (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosFiniteSourceCertificate.windingInputBudgetsAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B) :
    ∃ βWind : ℝ,
      ∀ (β : ℝ) (hlarge : B.β₀ ≤ β), βWind ≤ β →
      ∀ hβ ξ hξ v hv j,
        let C := h.data
        let Q := B.bulk β hlarge hβ ξ hξ v hv
        letI := Q.ord
        let D := Q.cutoff
        let g := Q.matched.normalizedShells
        let H := Q.matched.prescribedHistory
        let V := Q.matched.initialInteraction
        let U := sourceRGSourceFreeInput D g H V j
        let s := infraredScale D.shell j
        let κ := C.reserve.κ.val
        let ρ := C.reserve.ρ.val
        let b := C.reserve.growth.val ^ j * C.reserve.B.val
        U.FiniteAt κ ρ s ∧
        ∀ {m : ℕ} (e : Fin m → CoefficientRgEdge),
        let marked (n : ℕ) (mask : (Fin (n + 2) → JetLeg) → Prop) :=
          sourceRGMixedRunningFixedMarkRow D g H V Q.kernel j κ mask e
        let cap (n : ℕ) (c : Fin (n + 2) → Bool) :=
          let mask := jetKernelOneStepWordColorMask c
          if m = 0 then (U.maskedDegreeNorm κ s n mask).toReal
          else (∑' z, marked n mask z) / ((n + 2).factorial : ℝ)
        let profile (n : ℕ) (c : Fin (n + 2) → Bool) :=
          (if m = 0 then (s ^ 2)⁻¹ else s⁻¹) * ρ ^ (n + 2) * (Real.sqrt s) ^ (n + 2) * cap n c
        (m ≠ 0 → ∀ n mask, Summable (marked n mask)) ∧
        (∀ n c, 0 ≤ profile n c) ∧
        Summable (fun n => ∑ c, profile n c) ∧
        (∑' n, ∑ c, profile n c) ≤ if m = 0 then (U.normAt κ ρ s).toReal else b / C.reserve.R.val ^ m := by
  obtain ⟨_, βWind, _, hOrd⟩ := h.ordinaryAt
  refine ⟨βWind, ?_⟩
  intro β hlarge hβWind hβ ξ hξ v hv j C Q
  let _ := Q.ord
  intro D g H V U s κ ρ b
  have hU : U.FiniteAt κ ρ s := (hOrd β hlarge hβWind hβ ξ hξ v hv j).1
  refine ⟨hU, ?_⟩
  intro m e marked cap profile
  have hs : 0 < s := div_pos D.shell.dStar.property (pow_pos zero_lt_two j)
  have hρ : 0 < ρ := C.reserve.ρ.property
  obtain ⟨_, _, _, _, _, ⟨_, _, hGrowth⟩, _⟩ := C.point β hlarge hβ ξ hξ v hv
  have hWord {p : ℕ} (hp : p ≠ 0) (tuple : Fin p → CoefficientRgEdge) :
      let T := coefficientRgSourceTupleSupport tuple
      let eT (i : Fin p) : T := ⟨tuple i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      let row := sourceRGFixedMarkWordRow D g H V Q.kernel j κ ρ eT
      Summable row ∧ ∑' z, row z ≤ b / C.reserve.R.val ^ p := by
    intro T eT row
    obtain ⟨hS, hB⟩ := hGrowth j hp T eT
    exact ⟨hS, (le_div_iff₀ (pow_pos C.reserve.R.property p)).2 hB⟩
  have hMarked₀ (n : ℕ) (mask : (Fin (n + 2) → JetLeg) → Prop) (z : Fin (n + 2) → JetLeg × (ℤ × ℤ)) :
      0 ≤ marked n mask z := by
    unfold marked sourceRGMixedRunningFixedMarkRow
    positivity
  have hProfile₀ (n : ℕ) (c : Fin (n + 2) → Bool) : 0 ≤ profile n c := by
    unfold profile cap
    apply mul_nonneg (by split_ifs <;> positivity)
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact div_nonneg (tsum_nonneg (hMarked₀ n _)) (by positivity)
  refine ⟨?_, hProfile₀, ?_⟩
  · intro hm n mask
    have hW := (sourceRGFixedMarkIncomingDegree_of_summable D g H V Q.kernel j κ hρ
      (fun hp tuple => (hWord hp tuple).1)).1 (n + 2) m e (by omega) hm
    apply hW.1.of_nonneg_of_le (hMarked₀ n mask)
    intro z
    dsimp only [marked, sourceRGMixedRunningFixedMarkRow, sourceRGMixedRunningChild]
    simp only [ite_true]
    by_cases hz : mask (fun i => (z i).1)
    · simp only [ite_eq_left hz, ite_true]
      try exact le_rfl
    · simp only [ite_eq_right hz, mul_zero, norm_zero, zero_mul]
      positivity
  by_cases hm : m = 0
  · have hRow (n : ℕ) : (∑ c, profile n c) = U.oneStepInputDegreeMass κ ρ s (n + 2) := by
      dsimp only [profile, cap]
      simp only [ite_eq_left hm, ← Finset.mul_sum, hU.sum_wordColorMask_toReal hρ hs]
      rw [JetKernel.oneStepInputDegreeMass_add_two, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
      have hp : s ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) = (s ^ 2)⁻¹ * (Real.sqrt s) ^ (n + 2) := by
        rw [Real.rpow_sub hs, Real.rpow_two, Real.rpow_div_two_eq_sqrt _ hs.le, Real.rpow_natCast]
        ring
      push_cast at hp
      rw [hp]
      ring
    have hS := hU.oneStepInputDegreeMass_summable
    refine ⟨((summable_nat_add_iff 2).mpr hS).congr (fun n => (hRow n).symm), ?_⟩
    rw [ite_eq_left hm, ← hU.tsum_oneStepInputDegreeMass, tsum_congr hRow]
    exact tsum_comp_le_tsum_of_inj hS (U.oneStepInputDegreeMass_nonneg κ ρ s)
      (fun _ _ hn => Nat.add_right_cancel hn)
  · obtain ⟨hBudget, hDegree⟩ := sourceRGFixedMarkIncomingDegree_of_summable D g H V Q.kernel j κ hρ
      (fun hp tuple => (hWord hp tuple).1)
    have hRow (n : ℕ) : (∑ c, profile n c) =
        s⁻¹ * ρ ^ (n + 2) * (Real.sqrt s) ^ (n + 2) *
          ((∑' z, marked n (fun _ => True) z) / ((n + 2).factorial : ℝ)) := by
      have hS := (hBudget (n + 2) m e (by omega) hm).1
      dsimp only [profile, cap]
      simp only [ite_eq_right hm, ← Finset.mul_sum]
      rw [(sourceRGMixedRunningFixedMarkRow_color_sum_of_summable D g H V Q.kernel j κ e hS).2]
    refine ⟨(hDegree hm e).1.congr (fun n => (hRow n).symm), ?_⟩
    rw [ite_eq_right hm, tsum_congr hRow, (hDegree hm e).2]
    exact (hWord hm e).2

end TiltedIsing.Impl.Transfer

end
