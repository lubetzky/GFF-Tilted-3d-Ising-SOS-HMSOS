-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkAllocation
import Mathlib.Tactic

/-! # A coefficientwise majorant with a uniform Taylor radius -/

public section

namespace TiltedIsing.Impl.RG

/-- The radius-weighted labelled allocations at one branching arity.
The arguments of b are source orders and the ordinary mass has order
zero. One pinning factor is paid for each marked child beyond the root. -/
@[expose] noncomputable def sourceRGFixedMarkAllocationRow
    (θ U : ℝ) (b : ℕ → ℝ) (k m : ℕ) : ℝ :=
  ∑ o : Fin m → Fin k,
    ((∏ i, ((Fintype.card {a : Fin m // o a = i}).factorial : ℝ)) / (m.factorial : ℝ)) *
      θ ^ ((Finset.univ.image o).card - 1) *
      ∏ i, if i ∈ Finset.univ.image o then b (Fintype.card {a : Fin m // o a = i}) else U

/-- Multiplying each marked child coefficient by its radius power
inserts exactly the radius power of the parent order. Empty children
retain their ordinary degree mass. -/
theorem sourceRGFixedMarkAllocationRow_mul_radius
    (θ U R : ℝ) (b : ℕ → ℝ) (k m : ℕ) :
    sourceRGFixedMarkAllocationRow θ U (fun p => b p * R ^ p) k m =
      sourceRGFixedMarkAllocationRow θ U b k m * R ^ m := by
  classical
  unfold sourceRGFixedMarkAllocationRow
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro o _
  let count (i : Fin k) := Fintype.card {l : Fin m // o l = i}
  let M := Finset.univ.image o
  have hSum : ∑ i, count i = m := by
    unfold count
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv o), Fintype.card_fin]
  have hFactor (i : Fin k) : (if i ∈ M then b (count i) * R ^ count i else U) =
      (if i ∈ M then b (count i) else U) * R ^ count i := by
    by_cases hi : i ∈ M
    · simp only [hi, ite_true]
    · have hz : count i = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun t =>
        hi (Finset.mem_image.mpr ⟨t.val, Finset.mem_univ _, t.property⟩)⟩
      simp only [hi, ite_false, hz, pow_zero, mul_one]
  have hProd : (∏ i, if i ∈ M then b (count i) * R ^ count i else U) =
      (∏ i, if i ∈ M then b (count i) else U) * R ^ m := by
    simp_rw [hFactor]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hSum]
  change _ * (∏ i, if i ∈ M then b (count i) * R ^ count i else U) = _
  rw [hProd]
  ring

/-- Iterate the positive coefficientwise envelopes with all label
allocations at each step. The radius factor is already in b at each
positive order. The bound propagates the weighted sum on the same
radius, with no finite-support cardinality in the induction. -/
theorem sourceRGFixedMarkSeriesBudget_of_initial
    {Larity θ₀ U B lin growth η : ℝ}
    (hLarity : 0 ≤ Larity) (hθ : 0 < θ₀) (hB : 0 ≤ B) (hlin : 0 ≤ lin)
    (hg : 0 ≤ growth) (hg₂ : growth ≤ 2)
    (hη : η ≤ 1 / 2) (hReserve : lin + 2 * η ≤ growth)
    (hInit : Larity / 2 * (U + θ₀ * B) ≤ η)
    (u : ℕ → ℝ) (hu : ∀ j, 0 ≤ u j ∧ u j ≤ U)
    (b₀ : ℕ → ℝ) (hb₀ : ∀ m, 0 ≤ b₀ m)
    (h₀ : Summable fun m => b₀ (m + 1)) (hMass₀ : ∑' m, b₀ (m + 1) ≤ B) :
    let θ (j : ℕ) := θ₀ / (2 : ℝ) ^ j
    let a (r : ℕ) := (Larity / 2) ^ (r + 1) / ((r + 2 : ℕ) * (r + 1 : ℕ))
    ∃ b : ℕ → ℕ → ℝ, b 0 = b₀ ∧ (∀ j m, 0 ≤ b j m) ∧
      (∀ j m, b (j + 1) m = lin * b j m +
        ∑' r, a r * sourceRGFixedMarkAllocationRow (θ j) (u j) (b j) (r + 2) m) ∧
      ∀ j, (Summable fun m => b j (m + 1)) ∧ (∑' m, b j (m + 1)) ≤ growth ^ j * B ∧
        Summable (fun v : ℕ × ℕ =>
          a v.1 * sourceRGFixedMarkAllocationRow (θ j) (u j) (b j) (v.1 + 2) (v.2 + 1)) := by
  classical
  intro θ a
  let branch (j : ℕ) (v : ℕ → ℝ) (r m : ℕ) :=
    a r * sourceRGFixedMarkAllocationRow (θ j) (u j) v (r + 2) m
  let next (j : ℕ) (v : ℕ → ℝ) (m : ℕ) := lin * v m + ∑' r, branch j v r m
  let b : ℕ → ℕ → ℝ := Nat.rec b₀ next
  have hθj (j : ℕ) : 0 < θ j := by unfold θ; positivity
  have hBranch₀ (j : ℕ) (v : ℕ → ℝ) (hv : ∀ m, 0 ≤ v m) (r m : ℕ) :
      0 ≤ branch j v r m := by
    unfold branch a sourceRGFixedMarkAllocationRow
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro o _
    have hp : 0 ≤ ∏ i, if i ∈ Finset.univ.image o then
        v (Fintype.card {l : Fin m // o l = i}) else u j :=
      Finset.prod_nonneg fun i _ => by split_ifs; exacts [hv _, (hu j).1]
    positivity
  have hb (j m : ℕ) : 0 ≤ b j m := by
    induction j generalizing m with
    | zero => exact hb₀ m
    | succ j ih =>
      change 0 ≤ lin * b j m + ∑' r, branch j (b j) r m
      exact add_nonneg (mul_nonneg hlin (ih m)) (tsum_nonneg fun r => hBranch₀ j (b j) ih r m)
  have hPropagate (j : ℕ) (hj : Summable fun m => b j (m + 1))
      (hMass : (∑' m, b j (m + 1)) ≤ growth ^ j * B) :
      (Summable fun v : ℕ × ℕ => branch j (b j) v.1 (v.2 + 1)) ∧
      (Summable fun m => b (j + 1) (m + 1)) ∧
        (∑' m, b (j + 1) (m + 1)) ≤ growth ^ (j + 1) * B := by
    let V := ∑' m, b j (m + 1)
    let t := Larity / 2 * (u j + θ j * V)
    have hV : 0 ≤ V := tsum_nonneg fun m => hb j (m + 1)
    have ht₀ : 0 ≤ t := mul_nonneg (by positivity)
      (add_nonneg (hu j).1 (mul_nonneg (hθj j).le hV))
    have hθV : θ j * V ≤ θ₀ * B := by
      calc
        _ ≤ θ j * (growth ^ j * B) := mul_le_mul_of_nonneg_left hMass (hθj j).le
        _ ≤ θ j * ((2 : ℝ) ^ j * B) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg hg₂ _) hB) (hθj j).le
        _ = _ := by unfold θ; field_simp
    have ht : t ≤ η := (mul_le_mul_of_nonneg_left
      (add_le_add (hu j).2 hθV) (show 0 ≤ Larity / 2 by positivity)).trans hInit
    have hSmall : t < 1 := lt_of_le_of_lt (ht.trans hη) (by norm_num)
    have hOrder (r : ℕ) : (Summable fun m => branch j (b j) r (m + 1)) ∧
        (∑' m, branch j (b j) r (m + 1)) =
          a r * (((u j + θ j * V) ^ (r + 2) - u j ^ (r + 2)) / θ j) := by
      have h := sourceAllocation_fixedMark_tsum_of_summable (k := r + 2) (hθj j) (hu j).1 (b j)
        (hb j) hj
      change (Summable fun m => sourceRGFixedMarkAllocationRow (θ j) (u j) (b j) (r + 2) (m + 1)) ∧
        (∑' m, sourceRGFixedMarkAllocationRow (θ j) (u j) (b j) (r + 2) (m + 1)) =
          (((u j + θ j * V) ^ (r + 2) - u j ^ (r + 2)) / θ j) at h
      refine ⟨h.1.mul_left _, ?_⟩
      unfold branch
      rw [tsum_mul_left, h.2]
    have hMajor := sourceAllocation_fixedMark_branchingMajorant_le
      (hθj j) (hu j).1 hV hLarity hSmall
    change (Summable fun r => a r * (((u j + θ j * V) ^ (r + 2) - u j ^ (r + 2)) / θ j)) ∧
      (∑' r, a r * (((u j + θ j * V) ^ (r + 2) - u j ^ (r + 2)) / θ j)) ≤ V * t / (1 - t)
      at hMajor
    let f (z : ℕ × ℕ) := branch j (b j) z.1 (z.2 + 1)
    have hf : Summable f :=
      (summable_prod_of_nonneg (fun z => hBranch₀ j (b j) (hb j) z.1 (z.2 + 1))).mpr
        ⟨fun r => (hOrder r).1, by simpa only [f, hOrder] using hMajor.1⟩
    let g (m : ℕ) := ∑' r, branch j (b j) r (m + 1)
    have hgS : Summable g :=
      ((summable_prod_of_nonneg (fun z : ℕ × ℕ => hBranch₀ j (b j) (hb j) z.2 (z.1 + 1))).mp
        hf.prod_symm).2
    have hgB : ∑' m, g m ≤ V * t / (1 - t) := by
      calc
        _ = ∑' z : ℕ × ℕ, f (z.2, z.1) := hf.prod_symm.tsum_prod.symm
        _ = ∑' z, f z := (Equiv.prodComm ℕ ℕ).tsum_eq f
        _ = ∑' r, ∑' m, f (r, m) := hf.tsum_prod
        _ ≤ _ := by simpa only [f, hOrder] using hMajor.2
    have hNext : Summable (fun m => b (j + 1) (m + 1)) := (hj.mul_left lin).add hgS
    have hRat : t / (1 - t) ≤ 2 * η := by
      refine ((div_le_iff₀ (sub_pos.mpr hSmall)).mpr (?_ : t ≤ (2 * t) * (1 - t))).trans ?_
      · nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr (ht.trans hη))]
      · exact mul_le_mul_of_nonneg_left ht (by norm_num)
    refine ⟨hf, hNext, ?_⟩
    change (∑' m, (lin * b j (m + 1) + g m)) ≤ _
    rw [(hj.mul_left lin).tsum_add hgS, tsum_mul_left]
    calc
      _ ≤ lin * V + V * t / (1 - t) := add_le_add le_rfl hgB
      _ = (lin + t / (1 - t)) * V := by ring
      _ ≤ growth * V := mul_le_mul_of_nonneg_right (add_le_add le_rfl hRat |>.trans hReserve) hV
      _ ≤ growth ^ (j + 1) * B := by
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left hMass hg).trans_eq (mul_assoc _ _ _).symm

  have hBudget (j : ℕ) : (Summable fun m => b j (m + 1)) ∧
      (∑' m, b j (m + 1)) ≤ growth ^ j * B := by
    induction j with
    | zero =>
      exact ⟨h₀, by simpa only [b, Nat.rec_zero, pow_zero, one_mul] using hMass₀⟩
    | succ j ih => exact (hPropagate j ih.1 ih.2).2
  exact ⟨b, rfl, hb, fun _ _ => rfl, fun j =>
    ⟨(hBudget j).1, (hBudget j).2, (hPropagate j (hBudget j).1 (hBudget j).2).1⟩⟩

/-- Passing from one fixed tuple to all the tuples in a finite support
uses only the cardinality in the analytic radius. The bound applies
to the combined diagram and Taylor order series. -/
theorem sourceRGFixedMarkSupport_majorant_summable {I E : Type*} [Fintype E]
    {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hPack : (Fintype.card E : ℝ) * r ≤ R)
    (a : (m : ℕ) → (Fin m → E) → I → ℝ) (B : ℕ → ℝ)
    (ha : ∀ m e i, 0 ≤ a m e i) (hB : ∀ m, 0 ≤ B m)
    (hSum : Summable fun m => B (m + 1))
    (hRow : ∀ m (e : Fin (m + 1) → E), Summable (a (m + 1) e) ∧
      (∑' i, a (m + 1) e i) * R ^ (m + 1) ≤ B (m + 1)) :
    Summable fun u : I × ℕ =>
      (∑ e : Fin (u.2 + 1) → E, a (u.2 + 1) e u.1) * r ^ (u.2 + 1) := by
  classical
  let f (m : ℕ) (i : I) := (∑ e : Fin (m + 1) → E, a (m + 1) e i) * r ^ (m + 1)
  have h₀ (m : ℕ) (i : I) : 0 ≤ f m i :=
    mul_nonneg (Finset.sum_nonneg fun e _ => ha _ e i) (pow_nonneg hr _)
  have hf (m : ℕ) : Summable (f m) :=
    (summable_sum fun e _ => (hRow m e).1).mul_right _
  have hle (m : ℕ) : (∑' i, f m i) ≤ B (m + 1) := by
    have hRpow : 0 < R ^ (m + 1) := pow_pos hR _
    have hrpow : 0 ≤ r ^ (m + 1) := pow_nonneg hr _
    have hsum (e : Fin (m + 1) → E) := (le_div_iff₀ hRpow).mpr (hRow m e).2
    unfold f
    rw [tsum_mul_right, Summable.tsum_finsetSum (fun e _ => (hRow m e).1)]
    calc
      _ ≤ (∑ _ : Fin (m + 1) → E, B (m + 1) / R ^ (m + 1)) * r ^ (m + 1) :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun e _ => hsum e) hrpow
      _ = (B (m + 1) / R ^ (m + 1)) * ((Fintype.card E : ℝ) * r) ^ (m + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, mul_pow]
        ring
      _ ≤ (B (m + 1) / R ^ (m + 1)) * R ^ (m + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hr) hPack _)
          (div_nonneg (hB _) hRpow.le)
      _ = _ := div_mul_cancel₀ _ hRpow.ne'
  have hg : Summable fun m => ∑' i, f m i :=
    hSum.of_nonneg_of_le (fun m => tsum_nonneg (h₀ m)) hle
  exact ((summable_prod_of_nonneg (fun u : ℕ × I => h₀ u.1 u.2)).mpr ⟨hf, hg⟩).prod_symm

end TiltedIsing.Impl.RG

end
