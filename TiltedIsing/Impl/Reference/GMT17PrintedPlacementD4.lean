-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementInduction
public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementSummation
import Mathlib.Tactic

/-! # Absolute placement summability for every fixed printed GN tree -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem fieldMass_sum_le {I : Type*} (s : Finset I) (F : I → PlaneField) :
    fieldMass (∑ i ∈ s, F i) ≤ ∑ i ∈ s, fieldMass (F i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [fieldMass]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (fieldMass_add_le _ _).trans (add_le_add le_rfl ih)

private theorem fieldMass_bareFieldAt_le (x : Position) : fieldMass (bareFieldAt x) ≤ 4 := by
  unfold bareFieldAt
  refine (fieldMass_sum_le _ _).trans ?_
  have he (c : Fin 4) : ‖fermiPrefactor c * fermiPhase c x‖ = 1 := by
    rw [norm_mul, show ‖fermiPhase c x‖ = 1 from by
      simp [fermiPhase, positionCharacter, Complex.norm_exp, Complex.mul_re], mul_one]
    fin_cases c <;> simp [fermiPrefactor]
  simp only [fieldMass_smul, fieldMass_planeFieldAt, mul_one, he, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, le_refl]

private theorem bareFieldAt_support_position {x : Position} {a : Leg}
    (ha : a ∈ (bareFieldAt x).support) : a.1 = x := by
  classical
  by_contra h
  apply Finsupp.mem_support_iff.mp ha
  simp only [bareFieldAt, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, planeFieldAt]
  apply Finset.sum_eq_zero
  intro c _
  rw [Finsupp.single_apply, ite_eq_right (fun e => h (congrArg Prod.fst e).symm), mul_zero]

private theorem bare_control (a : ℝ) (e : BareEndpoint) :
    PlacedWordControl (fun _ : Unit => 1) (fun x _ => e.words a x) (e.degree + 1) := by
  let K := 4 + ∑ i, ‖realPosition (e.sites i)‖
  have hK : 4 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  refine ⟨fun _ => le_rfl, ?_, ⟨K, by linarith, ?_⟩, ?_⟩
  · intro x u M hm
    obtain rfl := List.mem_singleton.mp hm
    exact le_rfl
  · intro x u M hm i
    obtain rfl := List.mem_singleton.mp hm
    simp only [mul_one]
    refine ⟨?_, (fieldMass_bareFieldAt_le _).trans hK⟩
    intro b hb
    have he := bareFieldAt_support_position hb
    rw [he, dist_comm, ← norm_realPosition_sub, add_sub_cancel_left]
    have hi : ‖realPosition (e.sites i)‖ ≤ ∑ t, ‖realPosition (e.sites t)‖ :=
      Finset.single_le_sum (fun t _ => norm_nonneg (realPosition (e.sites t))) (Finset.mem_univ i)
    exact hi.trans (le_add_of_nonneg_left (show (0 : ℝ) ≤ 4 by norm_num))
  · intro m
    exact ⟨‖e.activity a‖, norm_nonneg _, fun x _ => by
      simp [BareEndpoint.words, TreeWords.weightMass]⟩

private theorem local_control (w : ℝ) :
    PlacedWordControl (fun _ : Unit => 1) (fun x _ => localWord w x) 2 := by
  refine ⟨fun _ => le_rfl, ?_, ⟨1, le_rfl, ?_⟩, ?_⟩
  · intro x u M hm
    obtain rfl := List.mem_singleton.mp hm
    exact le_rfl
  · intro x u M hm i
    obtain rfl := List.mem_singleton.mp hm
    simp only [mul_one]
    exact ⟨FieldWithin.at _ (by simp), (fieldMass_planeFieldAt _).le⟩
  · intro m
    exact ⟨‖(w : ℂ)‖, norm_nonneg _, fun x _ => by simp [localWord, TreeWords.weightMass]⟩

private theorem PlacedWordControl.contractUnary {P : Type} {w : P → ℝ}
    {F : Position → P → TreeWords} {n j : ℕ} {z : ℝ}
    (h : PlacedWordControl w F n) (hd : dressingDefined j z) (hz : 1 + z ≠ 0) :
    PlacedWordControl w (fun x p => contractChildren j z (s := 0) fun _ => F x p) n := by
  let q : P → ChildPositions (fun _ : Fin 1 => P) := fun p => (p, Fin.elim0)
  have hq p : childPlacementWeight (fun _ : Fin 1 => w) (q p) = w p := by
    simp [q, childPlacementWeight]
  have he x p : placedChildren j z x (q p) (fun _ : Fin 1 => F) =
      contractChildren j z (s := 0) (fun _ => F x p) := by
    unfold placedChildren
    congr 1
    funext i
    have hi : i = 0 := by
      apply Fin.ext
      have hlt := i.isLt
      change i.val = 0
      omega
    subst i
    rfl
  have hc := placedChildControl_of_children (s := 0) hd hz (fun _ : Fin 1 => w)
    (fun _ => F) (fun _ => n) (fun _ => h)
  obtain ⟨_, hv, ⟨K, hK, hf⟩, hm⟩ := hc
  refine ⟨h.weight_ge_one, ?_, ⟨K, hK, ?_⟩, ?_⟩
  · intro x p M hh
    rw [← he] at hh
    have hh' := hv x (q p) M hh
    change M.1 + 1 ≤ ∑ _i : Fin 1, n at hh'
    rwa [Fin.sum_univ_one] at hh'
  · intro x p M hh i
    rw [← he] at hh
    simpa only [hq] using hf x (q p) M hh i
  · intro m
    obtain ⟨C, hC, hM⟩ := hm m
    exact ⟨C, hC, fun x p => by simpa only [hq, he] using hM x (q p)⟩

/-- The exact placed word recursion of (6.58), p. 58, has every
polynomial placement moment at every guarded scale. The constants
are for a fixed tree, whose bare contours are fixed finite words. -/
theorem ShellTree.words_placedWordControl (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2) :
    PlacedWordControl (τ.placementWeight j) (τ.words a j s) (τ.valenceCap j) := by
  induction j with
  | zero =>
    obtain ⟨k, cs⟩ := τ
    simp only [ShellTree.words, ShellTree.placementWeight, ShellTree.valenceCap]
    exact placedChildControl_of_children (hD 0) (hZ 0) (fun _ _ => 1)
      (fun i x _ => (cs i).words a x) (fun i => (cs i).degree + 1) (fun i => bare_control a (cs i))
  | succ j ih =>
    have hZ' (i : Fin (j + 1)) : 1 + ((s ∘ Fin.castSucc) i).2 ≠ 0 := hZ i.castSucc
    have hD' (i : Fin (j + 1)) : dressingDefined i.val ((s ∘ Fin.castSucc) i).2 := hD i.castSucc
    let here := s (Fin.last (j + 1))
    have hZhere : 1 + here.2 ≠ 0 := hZ (Fin.last _)
    have hDhere : dressingDefined (j + 1) here.2 := hD (Fin.last _)
    rcases τ with τ | ⟨k, cs⟩
    · simp only [ShellTree.words, ShellTree.placementWeight, ShellTree.valenceCap]
      exact ((ih (s ∘ Fin.castSucc) τ hZ' hD').prepare here.2).contractUnary hDhere hZhere
    · let P := fun c : Unit ⊕ ShellTree j => match c with
        | .inl _ => Unit
        | .inr τ => τ.Positions j
      let w : ∀ c, P c → ℝ
        | .inl _ => fun _ => 1
        | .inr τ => τ.placementWeight j
      let F : ∀ c, Position → P c → TreeWords
        | .inl _ => fun x _ => localWord here.1 x
        | .inr τ => fun x p => (τ.words a j (s ∘ Fin.castSucc) x p).flatMap (prepareWord here.2)
      let N : Unit ⊕ ShellTree j → ℕ
        | .inl _ => 2
        | .inr τ => τ.valenceCap j
      have h (c : Unit ⊕ ShellTree j) : PlacedWordControl (w c) (F c) (N c) := by
        cases c with
        | inl => exact local_control here.1
        | inr τ => exact (ih (s ∘ Fin.castSucc) τ hZ' hD').prepare here.2
      simp only [ShellTree.words, ShellTree.placementWeight, ShellTree.valenceCap]
      exact placedChildControl_of_children (s := k + 1) hDhere hZhere
        (fun i => w (cs i)) (fun i => F (cs i)) (fun i => N (cs i)) (fun i => h (cs i))

private theorem TreeWords.symbolMass_le_weightMass_of_field_bound
    (P : TreeWords) (d : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (h : ∀ M ∈ P, ∀ i, fieldMass (M.2.field i) ≤ A) :
    P.symbolMass d ≤ P.weightMass * (((2 * (d + 1)).factorial : ℝ) * A ^ (2 * (d + 1))) := by
  induction P with
  | nil => simp [TreeWords.symbolMass, TreeWords.weightMass]
  | cons M P ih =>
    simp only [TreeWords.symbolMass, TreeWords.weightMass, List.map_cons, List.sum_cons, add_mul]
    apply add_le_add _ (ih fun L hL => h L (List.mem_cons_of_mem _ hL))
    split
    · obtain ⟨n, M⟩ := M
      rename_i hn
      change n = d at hn
      subst n
      have hh : ∏ i, fieldMass (M.field i) ≤ A ^ (2 * (d + 1)) := by
        refine (Finset.prod_le_prod₀ (fun _ _ => fieldMass_nonneg _) (fun i _ =>
          h ⟨d, M⟩ List.mem_cons_self i)).trans_eq ?_
        simp
      exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
    · positivity

/-- The uniform bound feeding the test interchange and the fourth
inverse-power placement sum. -/
theorem ShellTree.symbolMass_placement_bound (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x (p : τ.Positions j),
      (τ.words a j s x p).symbolMass d * (τ.placementWeight j p) ^ 4 ≤ C := by
  let h := τ.words_placedWordControl a j s hZ hD
  obtain ⟨K, hK, hF⟩ := h.fields
  let n := 2 * (d + 1)
  obtain ⟨C, hC, hm⟩ := h.moments (n + 4)
  refine ⟨((n.factorial : ℝ) * K ^ n) * C, by
    have := zero_le_one.trans hK
    positivity, fun x p => ?_⟩
  let w := τ.placementWeight j p
  have hw : 0 ≤ w := zero_le_one.trans (h.weight_ge_one p)
  have hK₀ := zero_le_one.trans hK
  refine (mul_le_mul_of_nonneg_right (TreeWords.symbolMass_le_weightMass_of_field_bound _ d
    (K * w) (mul_nonneg hK₀ hw) (fun M hh i => (hF x p M hh i).2)) (pow_nonneg hw _)).trans ?_
  calc
    _ = ((n.factorial : ℝ) * K ^ n) * ((τ.words a j s x p).weightMass * w ^ (n + 4)) := by
      change _ * ((n.factorial : ℝ) * (K * w) ^ n) * w ^ 4 = _
      simp only [mul_pow, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hm x p) (by positivity)

/-- Tree-by-tree placement summability for (6.58), pp. 58–59, and
(6.64)–(6.65), p. 61. A fixed tree even admits this for every real
plaquette coupling. All constants in the proof may depend on the tree
and on the guarded history. -/
theorem treePlacement_summable_at (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2) (d : ℕ)
    (τ : GN j d) (q : Probe (j + 1) (2 * (d + 1))) :
    Summable (fun p : GN.Placements j d τ => ‖placedTreeTest a j s d τ q p‖) ∧
      ∃! t, TreeValue a j s d τ q t := by
  have hs (tree : ShellTree j) :
      Summable (fun p : tree.Positions j =>
        ‖torusPairing q ((tree.words a j s 0 p).symbol d q.color)‖) := by
    obtain ⟨C, _, h⟩ := tree.symbolMass_placement_bound a j s hZ hD d
    exact (tree.hasSum_torusPairing_of_placement_bound a j s 0 d q (h 0)).summable.norm
  have h : Summable (fun p : GN.Placements j d τ => ‖placedTreeTest a j s d τ q p‖) := by
    cases j with
    | zero => exact hs τ
    | succ j =>
      rcases τ with he | tree
      · have hd := he.down
        subst d
        cases he
        exact summable_trivial_placedTreeTest_norm a j s q
      · exact hs tree
  exact ⟨h, (summable_placedTreeTest_norm_iff_existsUnique hD).mp h⟩

/-- The placement assertion removed from the Proposition 10 statement follows internally throughout a single plaquette-coupling interval. -/
theorem treePlacement_summable :
    ∃ r > 0, ∀ a : ℝ, |a| < r →
      ∀ (j : ℕ) (s : ShellHistory j),
        (∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0) →
        (∀ i : Fin (j + 1), dressingDefined i.val (s i).2) →
        ∀ (d : ℕ) (τ : GN j d) (q : Probe (j + 1) (2 * (d + 1))),
          Summable (fun p : GN.Placements j d τ => ‖placedTreeTest a j s d τ q p‖) ∧
          ∃! t, TreeValue a j s d τ q t :=
  ⟨1, one_pos, fun a _ j s hZ hD d τ q => treePlacement_summable_at a j s hZ hD d τ q⟩

end TiltedIsing.Impl.Reference.GMT17Printed
