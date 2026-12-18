-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! # Uniform jets of a smooth quotient supported away from denominator zeros -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Set
open scoped ContDiff Topology

private theorem inverseJets_bounded_on_annulus (a b : ℝ) (ha : 0 < a) :
    ∃ C ≥ 1, ∀ z : ℂ, a ≤ ‖z‖ → ‖z‖ ≤ b → ∀ i : ℕ, i ≤ 3 →
      ‖iteratedFDeriv ℝ i (fun v : ℂ => v⁻¹) z‖ ≤ C := by
  let K := {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}
  let U := {z : ℂ | z ≠ 0}
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun _ h => by simpa only [Metric.mem_closedBall, dist_zero_right] using h.2)
  have hU : IsOpen U := isOpen_ne_fun continuous_id continuous_const
  have hKU : K ⊆ U := fun _ h => norm_pos_iff.mp (ha.trans_le h.1)
  have hf : ContDiffOn ℝ ∞ (fun v : ℂ => v⁻¹) U := fun z hz =>
    ((contDiffAt_inv ℂ hz).restrict_scalars ℝ).contDiffWithinAt
  have hbounded (i : ℕ) :
      ∃ C : ℝ, ∀ z ∈ K, ‖iteratedFDeriv ℝ i (fun v : ℂ => v⁻¹) z‖ ≤ C := by
    have hcont := hf.continuousOn_iteratedFDerivWithin (by simp : (i : ℕ∞ω) ≤ ∞) hU.uniqueDiffOn
    have he (z : ℂ) (hz : z ∈ U) :
        iteratedFDerivWithin ℝ i (fun v : ℂ => v⁻¹) U z =
          iteratedFDeriv ℝ i (fun v : ℂ => v⁻¹) z :=
      iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
        ((contDiffAt_inv ℂ hz (n := (i : ℕ∞ω))).restrict_scalars ℝ) hz
    exact hK.exists_bound_of_continuousOn ((hcont.congr (fun z hz => (he z hz).symm)).mono hKU)
  choose C hC using hbounded
  let c i := max 0 (C i)
  let B := 1 + ∑ i ∈ Finset.range 4, c i
  have hc (i : ℕ) : 0 ≤ c i := le_max_left _ _
  refine ⟨B, le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hc i)), ?_⟩
  intro z hlo hhi i hi
  calc
    _ ≤ C i := hC i z ⟨hlo, hhi⟩
    _ ≤ c i := le_max_right _ _
    _ ≤ ∑ k ∈ Finset.range 4, c k :=
      Finset.single_le_sum (fun k _ => hc k) (Finset.mem_range.mpr (by omega))
    _ ≤ B := by dsimp only [B]; linarith

/-- For a numerator supported on a closed region where the denominator
has a uniform gap, the first three quotient jets are bounded using the
original two symbols and their first three jets on that region. -/
theorem nativeUVQuotient_iteratedFDeriv_le_of_symbolJets
    (a M : ℝ) (ha : 0 < a) (hM : 1 ≤ M) :
    ∃ B > 0, ∀ (f D : (ℝ × ℝ) → ℂ) (U : Set (ℝ × ℝ)),
      IsClosed U → ContDiff ℝ 3 f → ContDiff ℝ 3 D →
      Function.support f ⊆ U →
      (∀ q ∈ U, a ≤ ‖D q‖) →
      (∀ q ∈ U, ∀ i : ℕ, i ≤ 3 →
        ‖iteratedFDeriv ℝ i f q‖ ≤ M ∧ ‖iteratedFDeriv ℝ i D q‖ ≤ M) →
      ∀ (i : ℕ), 1 ≤ i → i ≤ 3 → ∀ q,
        ‖iteratedFDeriv ℝ i (fun x => (2 : ℂ) * (f x / D x)) q‖ ≤ B^i := by
  obtain ⟨C, hC, hInv⟩ := inverseJets_bounded_on_annulus a M ha
  let K := 6 * C * M^3
  let B := 1 + 16 * M * K
  have hMp : 0 < M := zero_lt_one.trans_le hM
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hK : 0 < K := by dsimp only [K]; positivity
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨B, zero_lt_one.trans_le hB, ?_⟩
  intro f D U hU hf hD hSupp hGap hJets i hi hi₃ q
  by_cases hq : q ∈ U
  · let S := {v : ℂ | v ≠ 0}
    let V := {x | D x ≠ 0}
    let v := fun x => (D x)⁻¹
    have hS : IsOpen S := isOpen_ne_fun continuous_id continuous_const
    have hV : IsOpen V := isOpen_ne_fun hD.continuous continuous_const
    have hqV : q ∈ V := norm_pos_iff.mp (ha.trans_le (hGap q hq))
    have hv (x : ℝ × ℝ) (hx : x ∈ V) : ContDiffAt ℝ 3 v x :=
      ((contDiffAt_inv ℂ hx).restrict_scalars ℝ).comp x hD.contDiffAt
    have hDwithin (j : ℕ) (hj : j ≤ 3) :
        iteratedFDerivWithin ℝ j D V q = iteratedFDeriv ℝ j D q :=
      iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn
        (hD.contDiffAt.of_le (by exact_mod_cast hj)) hqV
    have hvwithin (j : ℕ) (hj : j ≤ 3) : ‖iteratedFDerivWithin ℝ j v V q‖ ≤ K := by
      have hDnorm : ‖D q‖ ≤ M := by simpa only [norm_iteratedFDeriv_zero] using (hJets q hq 0 (by omega)).2
      have hInvOn : ContDiffOn ℝ 3 (fun x : ℂ => x⁻¹) S :=
        fun x hx => ((contDiffAt_inv ℂ hx).restrict_scalars ℝ).contDiffWithinAt
      have h := norm_iteratedFDerivWithin_comp_le hInvOn hD.contDiffOn (by exact_mod_cast hj)
        hS.uniqueDiffOn hV.uniqueDiffOn (fun _ hx => hx) hqV (n := j) (C := C) (D := M)
        (fun k hk => by
          rw [iteratedFDerivWithin_eq_iteratedFDeriv hS.uniqueDiffOn
            ((contDiffAt_inv ℂ hqV).restrict_scalars ℝ) hqV]
          exact hInv (D q) (hGap q hq) hDnorm k (hk.trans hj))
        (fun k hk hk' => by
          rw [hDwithin k (hk'.trans hj)]
          exact ((hJets q hq k (hk'.trans hj)).2).trans
            (by simpa only [pow_one] using pow_le_pow_right₀ hM hk))
      change ‖iteratedFDerivWithin ℝ j v V q‖ ≤ _ at h
      refine h.trans ?_
      have hjfact : (j.factorial : ℝ) ≤ 6 := by interval_cases j <;> norm_num [Nat.factorial]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hjfact hCp.le)
        (pow_le_pow_right₀ hM hj) (by positivity) (by positivity)
    have hfwithin (j : ℕ) (hj : j ≤ 3) : ‖iteratedFDerivWithin ℝ j f V q‖ ≤ M := by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn
        (hf.contDiffAt.of_le (by exact_mod_cast hj)) hqV]
      exact (hJets q hq j hj).1
    have hprod := norm_iteratedFDerivWithin_mul_le hf.contDiffOn
      (fun x hx => (hv x hx).contDiffWithinAt) hV.uniqueDiffOn hqV (n := i)
      (by exact_mod_cast hi₃)
    let p (x : ℝ × ℝ) := f x * v x
    have hp : ContDiffAt ℝ (i : ℕ∞ω) p q :=
      (hf.contDiffAt.mul (hv q hqV)).of_le (by exact_mod_cast hi₃)
    change ‖iteratedFDerivWithin ℝ i p V q‖ ≤ _ at hprod
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn hp hqV] at hprod
    change ‖iteratedFDeriv ℝ i (fun x => (2 : ℂ) • p x) q‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' hp, norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    refine (mul_le_mul_of_nonneg_left hprod (by norm_num)).trans ?_
    have hSum :
        (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j f V q‖ *
          ‖iteratedFDerivWithin ℝ (i-j) v V q‖) ≤ 8 * (M * K) := by
      calc
        _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (M * K) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hfwithin j (hji.trans hi₃))
              (hvwithin (i-j) ((Nat.sub_le ..).trans hi₃)) (norm_nonneg _) hMp.le) (by positivity)
        _ ≤ _ := by
          interval_cases i <;> norm_num [Finset.sum_range_succ, Nat.choose] <;> linarith
    have hbase : 2 * (8 * (M * K)) ≤ B := by dsimp only [B]; linarith
    exact ((mul_le_mul_of_nonneg_left hSum (by norm_num)).trans hbase).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hB hi)
  · have hnear : ∀ᶠ x in 𝓝 q, x ∉ U := hU.isOpen_compl.mem_nhds hq
    have he : (fun x => (2 : ℂ) * (f x / D x)) =ᶠ[𝓝 q] fun _ => (0 : ℂ) :=
      hnear.mono fun x hx => by simp [Function.notMem_support.mp (fun hm => hx (hSupp hm))]
    rw [(he.iteratedFDeriv (𝕜 := ℝ) i).self_of_nhds]
    rw [iteratedFDeriv_const_of_ne (by omega : i ≠ 0)]
    simp only [Pi.zero_apply, norm_zero]
    exact pow_nonneg (zero_le_one.trans hB) _

end TiltedIsing.Impl.RG.Packet3
