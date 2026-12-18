-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartBulkOrderResponse
import Mathlib.Tactic

/-! # Summation of bulk replacements over the connected orders -/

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

private theorem parentCosts_eq_prod {r : ℕ} (root : Fin (r + 1))
    (sourced : Fin (r + 1) → Prop) [DecidablePred sourced] (p q : ℝ) :
    let pins := Finset.univ.filter (fun i : {j : Fin (r + 1) // j ≠ root} => sourced i.val)
    p ^ pins.card * q ^ (r - pins.card) =
      ∏ i : {j : Fin (r + 1) // j ≠ root}, if sourced i.val then p else q := by
  intro pins
  have hcard : Fintype.card {i : Fin (r + 1) // i ≠ root} = r := by
    rw [← Finset.card_univ]
    have he : (Finset.univ : Finset {i : Fin (r + 1) // i ≠ root}) =
        (Finset.univ : Finset (Fin (r + 1))).subtype (fun i => i ≠ root) := by ext i; simp
    rw [he, Finset.card_subtype]
    rw [show Finset.univ.filter (fun i : Fin (r + 1) => i ≠ root) =
      Finset.univ.erase root by ext i; simp]
    simp
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset {i : Fin (r + 1) // i ≠ root})) (fun i => sourced i.val)
  rw [Finset.card_univ, hcard] at h
  have he : r - pins.card =
      (Finset.univ.filter (fun i : {j : Fin (r + 1) // j ≠ root} => ¬sourced i.val)).card := by
    change pins.card + _ = r at h
    omega
  rw [he]

private def bulkReplacementSlotCost {r : ℕ} (mark source p q : ℝ) (i root j : Fin (r + 2)) (a : Bool) : ℝ :=
    if j = i then (if a then 0 else mark)
    else if j = root then (if a then source else 0) else if a then p else q

private theorem bulkReplacementSlotCost_sum {r : ℕ} (mark source p q : ℝ)
    (i root : Fin (r + 2)) (hmem : root ∈ Finset.univ.erase i) :
    (∑ a : Fin (r + 2) → Bool, ∏ j, bulkReplacementSlotCost mark source p q i root j (a j)) =
      mark * source * (p + q) ^ r := by
  have hri := Finset.ne_of_mem_erase hmem
  rw [← Fintype.prod_sum (bulkReplacementSlotCost mark source p q i root), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase _ _ hmem, ← mul_assoc]
  simp only [bulkReplacementSlotCost, ite_true, hri, Bool.false_eq_true, ite_false, Fintype.sum_bool, add_zero, zero_add]
  congr 1
  calc
    _ = ∏ _ ∈ (Finset.univ.erase i).erase root, (p + q) :=
      Finset.prod_congr rfl fun j hj => by
        have hjr := Finset.ne_of_mem_erase hj
        have hji := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
        simp [hjr, hji]
    _ = _ := by simp [Finset.card_erase_of_mem hmem]

/-- Sum the bulk replacements while keeping a sourced root in the
centered allocations. Each ordered root and changed slot contributes
one branching bound. -/
theorem sourcedBBFGridOrderChart_centered_sub_bulk_norm_le_of_point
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
    (u v : FiniteVolumeJetChart Γ) (w : SourcedJetChart Γ)
    (hsmall : Λ * max ‖u‖ ‖v‖ + s ^ 2 * P * ‖w‖ ≤ 1)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cg / ρ) ≤ 1) :
    let f := sourcedBBFGridOrderChart Γ cap τ e κ ρ s cg hρ hs ζ g (r := r + 1)
    let center (b : FiniteVolumeJetChart Γ) :=
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 2) => false),
        f (fun j => if a j then .sourced m e w else .bulk b)
    ‖center u - center v‖ ≤
      4 * (1 / 2 : ℝ) ^ (r + 2) * (Λ * ‖u - v‖ * ‖w‖) := by
  intro f center
  let K : ℝ := 4 / ((r + 2 : ℕ) * ((r + 1 : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ (r + 2)
  let p := s ^ 2 * P * ‖w‖
  let q := Λ * max ‖u‖ ‖v‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let c (b : FiniteVolumeJetChart Γ) (a : Fin (r + 2) → Bool) (j : Fin (r + 2)) :
      SourcedBBFChild Γ :=
    if a j then .sourced m e w else .bulk b
  let F := @bulkReplacementSlotCost r (Λ * ‖u - v‖) ‖w‖ p q
  have hF (i root j : Fin (r + 2)) (a : Bool) : 0 ≤ F i root j a := by
    dsimp [F, bulkReplacementSlotCost, p, q]
    split_ifs <;> positivity
  let B (a : Fin (r + 2) → Bool) (i : Fin (r + 2)) :=
    K * ∑ root ∈ Finset.univ.erase i, ∏ j, F i root j (a j)
  have hpartial (x : SourcedBBFChild Γ) (N : ℝ)
      (hN : ∑' d, x.degreeMass d = N) (hSum : Summable x.degreeMass) :
      (∑ d : Fin cap, x.degreeMass d.val) ≤ N := by
    let emb : Fin cap ↪ ℕ := ⟨Fin.val, fun _ _ => Fin.ext⟩
    rw [← hN]
    change (∑ d : Fin cap, x.degreeMass (emb d)) ≤ _
    rw [← Finset.sum_map]
    exact hSum.sum_le_tsum _ (fun d _ => x.degreeMass_nonneg d)
  have hw : (∑ d : Fin cap, (SourcedBBFChild.sourced m e w).degreeMass d.val) ≤ ‖w‖ := by
    obtain ⟨hsum, heq⟩ := sourcedJetChartDegreeMass_tsum Γ w
    exact hpartial (.sourced m e w) ‖w‖ heq hsum
  have hb (b : FiniteVolumeJetChart Γ) :
      (∑ d : Fin cap, (SourcedBBFChild.bulk b).degreeMass d.val) ≤ ‖b‖ := by
    obtain ⟨hsum, heq⟩ := finiteVolumeJetChartDegreeMass_tsum Γ b
    exact hpartial (.bulk b) ‖b‖ heq hsum
  have hbound (a : Fin (r + 2) → Bool) (ha : a ∈ Finset.univ.erase (fun _ => false)) :
      ‖f (c u a) - f (c v a)‖ ≤ ∑ i, B a i := by
    obtain ⟨root, hroot⟩ : ∃ j, a j = true := by
      by_contra! h
      exact (Finset.ne_of_mem_erase ha) (funext fun j => Bool.eq_false_of_not_eq_true (h j))
    apply norm_sub_le_sum_update
    intro i z hz
    by_cases hi : a i = true
    · simp only [c, hi, ite_true, sub_self, norm_zero]
      exact mul_nonneg hK (Finset.sum_nonneg fun root _ => Finset.prod_nonneg fun j _ => hF i root j (a j))
    have hfalse : a i = false := Bool.eq_false_of_not_eq_true hi
    have hri : root ≠ i := by rintro rfl; exact hi hroot
    have hzroot : z root = .sourced m e w := by
      rcases hz root with h | h <;> simpa only [c, hroot, ite_true] using h
    have hr : (z root).IsSourced := by rw [hzroot]; trivial
    have hOut : Set.range e ⊆ ⋃ j, Set.range ((Function.update z i (.bulk (u - v))) j).src := by
      refine Set.Subset.trans ?_ (Set.subset_iUnion _ root)
      rw [Function.update_of_ne hri, hzroot]
      exact Set.Subset.rfl
    have hl := sourcedBBFGridOrderChart_sub_update_bulk_norm_le_of_point Γ (cap := cap)
      τ hτ e κ ρ s cg Λ P hκ hρ hs hcg hΛ hP ζ hζ g ht U V hg hU hV hgl hPoint
      z root i hri hr u v hreserve hOut
    let L (j : Fin (r + 2)) : ℝ := if j = root then 1 else if a j then s ^ 2 * P else Λ
    let M (j : Fin (r + 2)) : ℝ := if j = i then ‖u - v‖ else ∑ d : Fin cap, (z j).degreeMass d.val
    have hline :
        (s ^ 2 * P) ^ (Finset.univ.filter (fun j : {j : Fin (r + 2) // j ≠ root} =>
          ((Function.update z i (.bulk (u - v))) j.val).IsSourced)).card *
          Λ ^ (r + 1 - (Finset.univ.filter (fun j : {j : Fin (r + 2) // j ≠ root} =>
            ((Function.update z i (.bulk (u - v))) j.val).IsSourced)).card) = ∏ j, L j := by
      classical
      rw [parentCosts_eq_prod root (fun j => ((Function.update z i (.bulk (u - v))) j).IsSourced)]
      rw [← Finset.mul_prod_erase _ L (Finset.mem_univ root)]
      have hRest : (∏ j : {j : Fin (r + 2) // j ≠ root}, L j.val) =
          ∏ j ∈ Finset.univ.erase root, L j :=
        (Finset.prod_subtype _ (fun j => by simp) L).symm
      rw [← hRest, show L root = 1 by simp [L], one_mul]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [L, ite_eq_right j.property]
      by_cases hji : j.val = i
      · simp [hji, hfalse, SourcedBBFChild.IsSourced]
      · rw [Function.update_of_ne hji]
        rcases hz j.val with h | h <;> rw [h] <;> cases hj : a j.val <;> simp [c, hj, SourcedBBFChild.IsSourced]
    have hmass :
        ‖u - v‖ * (∏ j : {j : Fin (r + 2) // j ≠ i}, ∑ d : Fin cap, (z j.val).degreeMass d.val) =
          ∏ j, M j := by
      rw [← Finset.mul_prod_erase _ M (Finset.mem_univ i)]
      have hRest : (∏ j : {j : Fin (r + 2) // j ≠ i}, M j.val) =
          ∏ j ∈ Finset.univ.erase i, M j :=
        (Finset.prod_subtype _ (fun j => by simp) M).symm
      rw [← hRest, show M i = ‖u - v‖ by simp [M]]
      have hOther (j : {j : Fin (r + 2) // j ≠ i}) :
          M j.val = ∑ d : Fin cap, (z j.val).degreeMass d.val := by
        simp only [M, ite_eq_right j.property]
      simp_rw [hOther]
    simp only [c, hfalse, Bool.false_eq_true, ite_false]
    refine hl.trans (mul_le_mul_of_nonneg_left ?_ hK)
    change _ ≤ ∑ root ∈ Finset.univ.erase i, ∏ j, F i root j (a j)
    rw [hline, hmass, ← Finset.prod_mul_distrib]
    refine (Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)).trans
      (Finset.single_le_sum (fun root _ => Finset.prod_nonneg fun j _ => hF i root j (a j))
        (Finset.mem_erase.mpr ⟨hri, Finset.mem_univ root⟩))
    · dsimp only [L, M]
      apply mul_nonneg
      · split_ifs <;> positivity
      · split_ifs
        · exact norm_nonneg _
        · exact Finset.sum_nonneg fun d _ => (z j).degreeMass_nonneg d.val
    · by_cases hji : j = i
      · subst j
        simp [L, M, F, bulkReplacementSlotCost, hri.symm, hfalse]
      · by_cases hjr : j = root
        · subst j
          simpa [L, M, F, bulkReplacementSlotCost, hri, hroot, hzroot] using hw
        · simp only [L, M, F, bulkReplacementSlotCost, hji, hjr, ite_false]
          rcases hz j with h | h
          all_goals
            rw [h]
            cases hj : a j
            · simp only [c, hj, Bool.false_eq_true, ite_false, q]
              exact mul_le_mul_of_nonneg_left ((hb _).trans (by first | exact le_max_left _ _ | exact le_max_right _ _)) hΛ
            · simpa [c, hj, p] using mul_le_mul_of_nonneg_left hw (mul_nonneg (sq_nonneg s) hP)
  change ‖(∑ a ∈ Finset.univ.erase (fun _ => false), f (c u a)) -
    (∑ a ∈ Finset.univ.erase (fun _ => false), f (c v a))‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ Finset.univ.erase (fun _ => false), ‖f (c u a) - f (c v a)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ Finset.univ.erase (fun _ => false), ∑ i, B a i :=
      Finset.sum_le_sum hbound
    _ ≤ ∑ a, ∑ i, B a i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun a _ _ => Finset.sum_nonneg fun i _ => mul_nonneg hK
        (Finset.sum_nonneg fun root _ => Finset.prod_nonneg fun j _ => hF i root j (a j)))
    _ = ∑ i : Fin (r + 2), K * ∑ root ∈ Finset.univ.erase i,
        Λ * ‖u - v‖ * ‖w‖ * (p + q) ^ r := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [B]
      rw [← Finset.mul_sum, Finset.sum_comm]
      exact congrArg (K * ·) (Finset.sum_congr rfl fun root hroot =>
        bulkReplacementSlotCost_sum _ _ _ _ i root hroot)
    _ ≤ ∑ i : Fin (r + 2), K * ∑ _root ∈ Finset.univ.erase i, Λ * ‖u - v‖ * ‖w‖ := by
      have hpq : 0 ≤ p + q := by dsimp [p, q]; positivity
      have hpq' : p + q ≤ 1 := (add_comm p q).trans_le hsmall
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => ?_) hK
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hpq hpq')
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_cast
      dsimp [K]
      field_simp
      <;> ring

end TiltedIsing.Impl.RG
