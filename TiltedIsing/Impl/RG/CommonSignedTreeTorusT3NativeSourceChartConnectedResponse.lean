-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartOrderResponse
import Mathlib.Tactic

/-! # Summation of sourced replacements over the connected orders -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Replacing the inputs in order lets each summand use the product
of the costs at the other slots. -/
private theorem norm_sub_le_sum_update {n : ℕ} {X Y : Type*} [SeminormedAddCommGroup Y]
    (f : (Fin n → X) → Y) (x y : Fin n → X) (B : Fin n → ℝ)
    (h : ∀ i (c : Fin n → X), (∀ j, c j = x j ∨ c j = y j) →
      ‖f (Function.update c i (x i)) - f (Function.update c i (y i))‖ ≤ B i) :
    ‖f x - f y‖ ≤ ∑ i, B i := by
  let p (k : ℕ) (i : Fin n) := if i.val < k then x i else y i
  have h0 : p 0 = y := by funext i; simp [p]
  have hn : p n = x := by funext i; simp [p, i.isLt]
  have hp (i : Fin n) :
      p (i.val + 1) = Function.update (p i.val) i (x i) ∧
      p i.val = Function.update (p i.val) i (y i) := by
    constructor <;> funext j
    · by_cases hji : j = i
      · subst j
        simp [p]
      · rw [Function.update_of_ne hji]
        have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
        simp only [p, show j.val < i.val + 1 ↔ j.val < i.val by omega]
    · by_cases hji : j = i
      · subst j
        simp [p]
      · rw [Function.update_of_ne hji]
  have he : (∑ i : Fin n, (f (p (i.val + 1)) - f (p i.val))) = f x - f y := by
    rw [Fin.sum_univ_eq_sum_range (fun k => f (p (k + 1)) - f (p k)),
      Finset.sum_range_sub (fun k => f (p k)), h0, hn]
  rw [← he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hi := h i (p i.val) (fun j => by dsimp only [p]; split_ifs <;> simp)
  rw [← (hp i).1, ← (hp i).2] at hi
  exact hi

private theorem sum_source_allocations {n : ℕ} (root : Fin n) (p q : ℝ) :
    (∑ a : Fin n → Bool,
      if a root then ∏ i : {j : Fin n // j ≠ root}, if a i.val then p else q else 0) =
      (p + q) ^ (n - 1) := by
  let F (i : Fin n) (a : Bool) := if i = root then (if a then (1 : ℝ) else 0)
    else if a then p else q
  have hprod (a : Fin n → Bool) :
      (∏ i, F i (a i)) =
        if a root then ∏ i : {j : Fin n // j ≠ root}, if a i.val then p else q else 0 := by
    let f (i : Fin n) := F i (a i)
    have he : (∏ i : {j : Fin n // j ≠ root}, f i.val) = ∏ i ∈ Finset.univ.erase root, f i :=
      (Finset.prod_subtype _ (fun i => by simp) f).symm
    change (∏ i, f i) = _
    rw [← Finset.mul_prod_erase _ f (Finset.mem_univ root), ← he]
    have hf (i : {j : Fin n // j ≠ root}) : f i.val = if a i.val then p else q := by
      simp only [f, F, ite_eq_right i.property]
    simp_rw [hf]
    cases h : a root <;> simp [f, F, h]
  simp_rw [← hprod]
  rw [← Fintype.prod_sum F, ← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
  have hr : (∑ b, F root b) = 1 := by simp [F]
  rw [hr, one_mul]
  calc
    _ = ∏ _ ∈ Finset.univ.erase root, (p + q) := Finset.prod_congr rfl fun i hi => by
      simp [F, Finset.ne_of_mem_erase hi]
    _ = _ := by simp

/-- The connected chart response sums over every allocation and degree
at each order. Sourced slots in intermediate configurations spend the
larger of the two sourced input masses. -/
theorem sourcedBBFGridOrderChart_centered_sub_norm_le_of_point
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {cap m r : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (e : Fin m → Q[Γ]) (κ ρ s cg Λ P : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (hcg : 0 < cg) (hΛ : 0 ≤ Λ) (hP : 0 ≤ P)
    (ζ : ℂ) (hζ : ζ ≠ 0) (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (U V : JetLeg × Q[Γ] → H) (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2)
    (hPoint : ∀ l m, ‖g l m‖ * finiteVolumeJetBBFLineWeight Γ κ s (l.2 - m.2) ≤ P)
    (b : FiniteVolumeJetChart Γ) (u v : SourcedJetChart Γ)
    (hsmall : Λ * ‖b‖ + s ^ 2 * P * max ‖u‖ ‖v‖ ≤ 1)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cg / ρ) ≤ 1) :
    let f := sourcedBBFGridOrderChart Γ cap τ e κ ρ s cg hρ hs ζ g (r := r)
    let center (w : SourcedJetChart Γ) :=
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        f (fun i => if a i then .sourced m e w else .bulk b)
    ‖center u - center v‖ ≤
      (if r = 0 then 4 else 4 / ((r + 1 : ℕ) * (r : ℝ)) * (1 / 2 : ℝ) ^ (r + 1)) *
        ((r + 1 : ℕ) * ‖u - v‖) := by
  intro f center
  let K : ℝ := if r = 0 then 4 else 4 / ((r + 1 : ℕ) * (r : ℝ)) * (1 / 2 : ℝ) ^ (r + 1)
  let p := s ^ 2 * P * max ‖u‖ ‖v‖
  let q := Λ * ‖b‖
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  let c (w : SourcedJetChart Γ) (a : Fin (r + 1) → Bool) (i : Fin (r + 1)) : SourcedBBFChild Γ :=
    if a i then .sourced m e w else .bulk b
  let B (a : Fin (r + 1) → Bool) (i : Fin (r + 1)) :=
    if a i then (∏ j : {j : Fin (r + 1) // j ≠ i}, if a j.val then p else q) else 0
  have hpartial (w : SourcedBBFChild Γ) (N : ℝ)
      (hN : ∑' d, w.degreeMass d = N) (hSum : Summable w.degreeMass) :
      (∑ d : Fin cap, w.degreeMass d.val) ≤ N := by
    let emb : Fin cap ↪ ℕ := ⟨Fin.val, fun _ _ => Fin.ext⟩
    rw [← hN]
    change (∑ d : Fin cap, w.degreeMass (emb d)) ≤ _
    rw [← Finset.sum_map]
    exact hSum.sum_le_tsum _ (fun d _ => w.degreeMass_nonneg d)
  have hv (w : SourcedJetChart Γ) :
      (∑ d : Fin cap, (SourcedBBFChild.sourced m e w).degreeMass d.val) ≤ ‖w‖ := by
    obtain ⟨hsum, heq⟩ := sourcedJetChartDegreeMass_tsum Γ w
    exact hpartial (.sourced m e w) ‖w‖ heq hsum
  have hb : (∑ d : Fin cap, (SourcedBBFChild.bulk b).degreeMass d.val) ≤ ‖b‖ := by
    obtain ⟨hsum, heq⟩ := finiteVolumeJetChartDegreeMass_tsum Γ b
    exact hpartial (.bulk b) ‖b‖ heq hsum
  have hbound (a : Fin (r + 1) → Bool) :
      ‖f (c u a) - f (c v a)‖ ≤ ∑ i, (K * ‖u - v‖) * B a i := by
    apply norm_sub_le_sum_update
    intro i z hz
    cases ha : a i
    · simp [c, B, ha]
    · have hl := sourcedBBFGridOrderChart_sub_update_norm_le_of_point Γ (cap := cap) τ hτ e κ ρ s cg Λ P
        hκ hρ hs hcg hΛ hP ζ hζ g ht U V hg hU hV hgl hPoint z i e u v Set.Subset.rfl hreserve
      simp only [c, ha, ite_true]
      apply hl.trans
      simp only [B, ha, ite_true, K, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by split_ifs <;> positivity)
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
      · split_ifs <;> exact mul_nonneg (by positivity)
          (Finset.sum_nonneg fun d _ => (z j.val).degreeMass_nonneg d.val)
      · rcases hz j.val with hj | hj
        all_goals
          rw [hj]
          cases h : a j.val
          · simpa only [c, h, Bool.false_eq_true, ite_false, SourcedBBFChild.IsSourced, q] using
              mul_le_mul_of_nonneg_left hb hΛ
          · simp only [c, h, ite_true, SourcedBBFChild.IsSourced, p]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            first
            | exact (hv u).trans (le_max_left _ _)
            | exact (hv v).trans (le_max_right _ _)
  have he : center u - center v = ∑ a, (f (c u a) - f (c v a)) := by
    change (∑ a ∈ Finset.univ.erase (fun _ => false), f (c u a)) -
      (∑ a ∈ Finset.univ.erase (fun _ => false), f (c v a)) = _
    rw [← Finset.sum_sub_distrib]
    have he := Finset.sum_erase_add Finset.univ
      (fun a => f (c u a) - f (c v a)) (Finset.mem_univ (fun _ => false))
    simpa only [c, Bool.false_eq_true, ite_false, sub_self, add_zero] using he
  rw [he]
  calc
    _ ≤ ∑ a, ‖f (c u a) - f (c v a)‖ := norm_sum_le _ _
    _ ≤ ∑ a, ∑ i, (K * ‖u - v‖) * B a i := Finset.sum_le_sum fun a _ => hbound a
    _ = ∑ i : Fin (r + 1), (K * ‖u - v‖) * (p + q) ^ r := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, B, sum_source_allocations, Nat.add_sub_cancel]
    _ ≤ ∑ _ : Fin (r + 1), (K * ‖u - v‖) := by
      refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_right ?_ ?_
      · have hK : 0 ≤ K := by dsimp only [K]; split_ifs <;> positivity
        positivity
      · apply pow_le_one₀ (add_nonneg hp hq)
        exact (add_comm p q).trans_le hsmall
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K]
      ring

end TiltedIsing.Impl.RG
