-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Finset.Max

/-! # Absolute tree sums with child positions pinned at selected slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

private abbrev FixedOutside {V : Type*} (A : V → Type*) (S : Finset V) (x : ∀ i, A i) :=
  {y : (i : V) → A i // ∀ i ∉ S, y i = x i}

private def fixedOutsideEraseEquiv {V : Type*} [DecidableEq V] {A : V → Type*}
    {S : Finset V} {x : ∀ i, A i} (v : V) (hv : v ∈ S) :
    FixedOutside A S x ≃ FixedOutside A (S.erase v) x × A v where
  toFun y := ⟨⟨Function.update y.val v (x v), by
    intro i hi
    by_cases he : i = v
    · subst i
      simp
    · rw [Function.update_of_ne he]
      exact y.property i fun hm => hi (Finset.mem_erase.mpr ⟨he, hm⟩)⟩, y.val v⟩
  invFun yz := ⟨Function.update yz.1.val v yz.2, by
    intro i hi
    have he : i ≠ v := fun he => hi (he ▸ hv)
    rw [Function.update_of_ne he]
    exact yz.1.property i fun hm => hi (Finset.mem_of_mem_erase hm)⟩
  left_inv y := Subtype.ext (by simp)
  right_inv := by
    rintro ⟨y,z⟩
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (by simp)
    by_cases he : i = v
    · subst i
      simpa using (y.property v (Finset.notMem_erase v S)).symm
    · simp [Function.update_of_ne he]

/-- Integrate a family with fixed outside coordinates by eliminating a
maximal-rank vertex at every step. The incidence bound uses its absolute
parent configuration. It therefore applies to masked child rows with
uniform bounds at all sites even when the masks depend on absolute sites. -/
private theorem fixedOutside_sum_le_of_incidence
    {V : Type*} [DecidableEq V] (A : V → Type*) (root : V)
    (parent : V → V) (rank : V → ℕ)
    (hRank : ∀ i ≠ root, rank (parent i) < rank i)
    (row : (i : V) → A (parent i) → A i → ℝ≥0∞)
    (B : V → ℝ≥0∞) (hB : ∀ i ≠ root, ∀ a, (∑' b, row i a b) ≤ B i)
    (S : Finset V) (hS : root ∉ S) (x : ∀ i, A i) :
    (∑' y : FixedOutside A S x, ∏ i ∈ S, row i (y.val (parent i)) (y.val i)) ≤
      ∏ i ∈ S, B i := by
  induction hCard : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · let fixedOutsideUnique : Unique (FixedOutside A ∅ x) :=
        ⟨⟨x, fun _ _ => rfl⟩, fun y => Subtype.ext (funext fun i => y.property i (by simp))⟩
      simp
    obtain ⟨v, hv, hmax⟩ := S.exists_max_image rank hne
    have hvroot : v ≠ root := fun he => hS (he ▸ hv)
    have hvparent : parent v ≠ v := ne_of_apply_ne rank (hRank _ hvroot).ne
    have hParent (i : V) (hi : i ∈ S) : parent i ≠ v := by
      intro he
      have hlt := hRank i (fun h => hS (h ▸ hi))
      rw [he] at hlt
      exact (not_lt_of_ge (hmax i hi)) hlt
    let E := fixedOutsideEraseEquiv (A := A) (x := x) v hv
    rw [← E.symm.tsum_eq, ENNReal.tsum_prod']
    calc
      _ = ∑' y : FixedOutside A (S.erase v) x, ∑' z : A v,
          (∏ i ∈ S.erase v, row i (y.val (parent i)) (y.val i)) *
            row v (y.val (parent v)) z := by
        apply tsum_congr
        intro y
        apply tsum_congr
        intro z
        rw [← Finset.prod_erase_mul _ _ hv]
        change (∏ i ∈ S.erase v, row i ((Function.update y.val v z) (parent i))
          ((Function.update y.val v z) i)) *
            row v ((Function.update y.val v z) (parent v)) ((Function.update y.val v z) v) = _
        rw [Function.update_self, Function.update_of_ne hvparent]
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        rw [Function.update_of_ne (hParent i (Finset.mem_of_mem_erase hi)),
          Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      _ ≤ ∑' y : FixedOutside A (S.erase v) x,
          (∏ i ∈ S.erase v, row i (y.val (parent i)) (y.val i)) * B v := by
        apply ENNReal.tsum_le_tsum
        intro y
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl (hB v hvroot (y.val (parent v)))
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_right, ← Finset.prod_erase_mul _ B hv]
        have hLt : (S.erase v).card < k := hCard ▸ Finset.card_erase_lt_of_mem hv
        exact mul_le_mul' (ih _ hLt _ (fun he => hS (Finset.mem_of_mem_erase he)) rfl) le_rfl

/-- Sum the absolute rows of a rooted tree on its pinned configurations.
The root mass uses its own outgoing pin. Every other child uses the
incidence bound for its selected line at the parent's literal word. -/
theorem uvPlaneRootedRows_sum_le_of_incidence
    {V : Type*} [Fintype V] [DecidableEq V] (A : V → Type*) (root : V)
    (parent : V → V) (rank : V → ℕ)
    (hRank : ∀ i ≠ root, rank (parent i) < rank i)
    (base : ∀ i, A i) (pin : A root → Prop) (mass : A root → ℝ≥0∞)
    (row : (i : V) → A (parent i) → A i → ℝ≥0∞)
    (B : V → ℝ≥0∞) (hB : ∀ i ≠ root, ∀ a, (∑' b, row i a b) ≤ B i) :
    (∑' y : {y : (i : V) → A i // pin (y root)},
      mass (y.val root) * ∏ i ∈ Finset.univ.erase root, row i (y.val (parent i)) (y.val i)) ≤
      (∑' z : {z // pin z}, mass z.val) * ∏ i ∈ Finset.univ.erase root, B i := by
  let S := (Finset.univ : Finset V).erase root
  let P := {z : A root // pin z}
  let x (z : P) := Function.update base root z.val
  have hroot (z : P) (y : FixedOutside A S (x z)) : y.val root = z.val := by
    exact (y.property root (Finset.notMem_erase _ _)).trans (Function.update_self _ _ _)
  let E : {y : (i : V) → A i // pin (y root)} ≃ (Σ z : P, FixedOutside A S (x z)) :=
    { toFun := fun y => ⟨⟨y.val root, y.property⟩, ⟨y.val, by
        intro i hi
        have he : i = root := by simpa [S] using hi
        subst i
        simp [x]⟩⟩
      invFun := fun y => ⟨y.2.val, (hroot y.1 y.2).symm ▸ y.1.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨z,y⟩
        have he : (⟨y.val root, (hroot z y).symm ▸ z.property⟩ : P) = z :=
          Subtype.ext (hroot z y)
        refine Sigma.ext he ?_
        refine (Subtype.heq_iff_coe_eq (fun w => ?_)).mpr rfl
        change (∀ i ∉ S, w i = x ⟨y.val root, _⟩ i) ↔ ∀ i ∉ S, w i = x z i
        rw [he] }
  rw [← E.symm.tsum_eq, ENNReal.tsum_sigma']
  calc
    _ = ∑' z : P, mass z.val * ∑' y : FixedOutside A S (x z),
        ∏ i ∈ S, row i (y.val (parent i)) (y.val i) := by
      apply tsum_congr
      intro z
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun y => by
        change mass (y.val root) * _ = mass z.val * _
        rw [hroot]
        rfl
    _ ≤ _ := by
      rw [← ENNReal.tsum_mul_right]
      exact ENNReal.tsum_le_tsum fun z => mul_le_mul' le_rfl
        (fixedOutside_sum_le_of_incidence A root parent rank hRank row B hB S
          (Finset.notMem_erase _ _) (x z))

/-- Sum one incoming selected line against the full absolute child
mass at its receiving slot. The line estimate uses all positions,
while the child estimate is evaluated on the fibre at each position. -/
theorem uvPlaneIncomingRow_sum_le_of_pinnedMass
    {A X : Type*} (pivot : A → X) (line : X → ℝ≥0∞) (mass : A → ℝ≥0∞)
    {C M : ℝ≥0∞} (hC : (∑' x, line x) ≤ C)
    (hM : ∀ x, (∑' y : {y // pivot y = x}, mass y.val) ≤ M) :
    (∑' y, line (pivot y) * mass y) ≤ C * M := by
  let E : (Σ x : X, {y // pivot y = x}) ≃ A :=
    { toFun := fun y => y.2.val
      invFun := fun y => ⟨pivot y, y, rfl⟩
      left_inv := by
        rintro ⟨x, y, hy⟩
        subst x
        rfl
      right_inv := fun _ => rfl }
  rw [← E.tsum_eq, ENNReal.tsum_sigma']
  calc
    _ = ∑' x : X, line x * ∑' y : {y // pivot y = x}, mass y.val := by
      apply tsum_congr
      intro x
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun y => by
        change line (pivot y.val) * mass y.val = _
        rw [y.property]
    _ ≤ ∑' x, line x * M :=
      ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (hM x)
    _ ≤ _ := by rw [ENNReal.tsum_mul_right]; exact mul_le_mul' hC le_rfl

end TiltedIsing.Impl.RG.Packet3
