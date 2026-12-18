-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeWickAnchors
public import TiltedIsing.Impl.RG.DiracParityWickGraphs
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator

/-! # Momentum routing on a rooted Wick tree

The transpose of the rooted position reconstruction solves vertex
momentum conservation for every tree line. The corresponding finite
sum reindexing keeps the sign and weight of each contraction term.
This is the change of variables used for the loop integrals in the
fixed-order limit, following GMT20 Appendix B (arXiv:1904.07526).
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Type*} [AddCommGroup A]

/-- Signed momentum entering at the child and leaving at its parent. -/
@[expose] noncomputable def treeMomentumDivergence
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (p : {v : V // v ≠ root} → A) (v : V) : A :=
  ∑ e : {v : V // v ≠ root},
    ((if e.val = v then p e else 0) -
      if renormalizedAnchorParent G hc root e = v then p e else 0)

private theorem sum_zsmul_treeMomentumDivergence
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (p : {v : V // v ≠ root} → A) (x : V → ℤ) :
    ∑ v, x v • treeMomentumDivergence G hc root p v =
      ∑ e : {v : V // v ≠ root},
        (x e.val - x (renormalizedAnchorParent G hc root e)) • p e := by
  simp only [treeMomentumDivergence, Finset.smul_sum, smul_sub]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_sub_distrib, sub_zsmul]
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_eq_add_neg]

/-- The tree momentum on an edge is the sum of vertex charges on its
child side. The rooted position of an edge impulse is its indicator. -/
@[expose] noncomputable def routeTreeMomentum
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (b : V → A) (e : {v : V // v ≠ root}) : A :=
  ∑ v, renormalizedGraphAnchorPosition G hc root
    (fun f => if f = e then (1 : ℤ) else 0) v • b v

private theorem sum_zsmul_routeTreeMomentum
    (G : SimpleGraph V) (hc : G.Connected) (root : V) (b : V → A)
    (d : {v : V // v ≠ root} → ℤ) :
    ∑ e, d e • routeTreeMomentum G hc root b e =
      ∑ v, renormalizedGraphAnchorPosition G hc root d v • b v := by
  have hpos (v : V) :
      (∑ e : {v : V // v ≠ root}, d e *
        renormalizedGraphAnchorPosition G hc root (fun f => if f = e then (1 : ℤ) else 0) v) =
        renormalizedGraphAnchorPosition G hc root d v := by
    induction hdist : G.dist v root using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases hv : v = root
      · subst v
        simp
      · let w : {v : V // v ≠ root} := ⟨v, hv⟩
        have hp := renormalizedAnchorParent_decreases G hc root w
        change G.dist (renormalizedAnchorParent G hc root w) root < G.dist v root at hp
        rw [hdist] at hp
        change _ = renormalizedGraphAnchorPosition G hc root d w.val
        simp only [← show w.val = v from rfl, renormalizedGraphAnchorPosition_child,
          mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [ih _ hp _ rfl]
  simp only [routeTreeMomentum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_smul, hpos]

/-- With zero total charge, the routed momenta satisfy every vertex
constraint, including the one at the root. -/
theorem treeMomentumDivergence_routeTreeMomentum
    (G : SimpleGraph V) (hc : G.Connected) (root : V) (b : V → A)
    (hb : ∑ v, b v = 0) :
    treeMomentumDivergence G hc root (routeTreeMomentum G hc root b) = b := by
  funext u
  let x (v : V) : ℤ := if u = v then 1 else 0
  let y (v : V) : ℤ := x v - x root
  have hy : y root = 0 := sub_self _
  have hdiff (e : {v : V // v ≠ root}) :
      x e.val - x (renormalizedAnchorParent G hc root e) =
        y e.val - y (renormalizedAnchorParent G hc root e) := by
    dsimp only [y]
    abel
  have h := sum_zsmul_treeMomentumDivergence G hc root (routeTreeMomentum G hc root b) x
  simp_rw [hdiff] at h
  rw [sum_zsmul_routeTreeMomentum] at h
  simp_rw [renormalizedGraphAnchorPosition_reconstruct G hc root y hy] at h
  change _ = ∑ v, (x v - x root) • b v at h
  simp_rw [sub_zsmul, ← sub_eq_add_neg] at h
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hb, smul_zero, sub_zero] at h
  simpa only [x, ite_smul, one_zsmul, zero_zsmul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] using h

/-- The vertex equations determine the tree momenta uniquely. -/
theorem treeMomentumDivergence_injective
    (G : SimpleGraph V) (hc : G.Connected) (root : V) :
    Function.Injective (treeMomentumDivergence G hc root (A := A)) := by
  intro p q he
  funext e
  let d (f : {v : V // v ≠ root}) : ℤ := if f = e then 1 else 0
  let x := renormalizedGraphAnchorPosition G hc root d
  have hx (f : {v : V // v ≠ root}) :
      x f.val - x (renormalizedAnchorParent G hc root f) = d f := by
    dsimp only [x]
    rw [renormalizedGraphAnchorPosition_child, add_sub_cancel_left]
  have h := (sum_zsmul_treeMomentumDivergence G hc root p x).symm.trans
    ((congrArg (fun b : V → A => ∑ v, x v • b v) he).trans
      (sum_zsmul_treeMomentumDivergence G hc root q x))
  simp only [hx, d, ite_smul, one_zsmul, zero_zsmul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

/-- Reindex a finite constrained graph sum by the independent line
assignments. The weight is evaluated at the uniquely routed momenta.
The admissibility predicate can impose the shell support, the
antiperiodic coset, and any remaining fixed-order line restrictions. -/
theorem sum_treeMomentum_eq_sum_routed
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    {I : Type*} [Fintype I] {B : Type*} [AddCommMonoid B]
    (b : I → V → A) (hb : ∀ i, ∑ v, b i v = 0)
    (admissible : I → ({v : V // v ≠ root} → A) → Prop)
    (W : I → ({v : V // v ≠ root} → A) → B)
    [Fintype {a : I × ({v : V // v ≠ root} → A) //
      admissible a.1 a.2 ∧ treeMomentumDivergence G hc root a.2 = b a.1}]
    [DecidablePred fun i => admissible i (routeTreeMomentum G hc root (b i))] :
    ∑ a : {a : I × ({v : V // v ≠ root} → A) //
        admissible a.1 a.2 ∧ treeMomentumDivergence G hc root a.2 = b a.1}, W a.1.1 a.1.2 =
      ∑ i ∈ Finset.univ.filter (fun i => admissible i (routeTreeMomentum G hc root (b i))),
        W i (routeTreeMomentum G hc root (b i)) := by
  let e : {a : I × ({v : V // v ≠ root} → A) //
        admissible a.1 a.2 ∧ treeMomentumDivergence G hc root a.2 = b a.1} ≃
      {i // i ∈ Finset.univ.filter (fun i => admissible i (routeTreeMomentum G hc root (b i)))} :=
    { toFun := fun a => ⟨a.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have he := treeMomentumDivergence_injective (A := A) G hc root
          ((treeMomentumDivergence_routeTreeMomentum G hc root (b a.1.1) (hb a.1.1)).trans a.2.2.symm)
        exact he.symm ▸ a.2.1⟩⟩
      invFun := fun i => ⟨(i.1,routeTreeMomentum G hc root (b i.1)),
        (Finset.mem_filter.mp i.2).2, treeMomentumDivergence_routeTreeMomentum G hc root (b i.1) (hb i.1)⟩
      left_inv := fun a => Subtype.ext (Prod.ext rfl (treeMomentumDivergence_injective (A := A) G hc root
        ((treeMomentumDivergence_routeTreeMomentum G hc root (b a.1.1) (hb a.1.1)).trans a.2.2.symm)))
      right_inv := fun i => Subtype.ext rfl }
  calc
    _ = ∑ i : {i // i ∈ Finset.univ.filter (fun i => admissible i (routeTreeMomentum G hc root (b i)))},
        W i.1 (routeTreeMomentum G hc root (b i.1)) := by
      refine Fintype.sum_equiv e (fun a => W a.1.1 a.1.2)
        (fun i => W i.1 (routeTreeMomentum G hc root (b i.1))) (fun a => ?_)
      have he := congrArg (fun x => W x.1.1 x.1.2) (e.left_inv a)
      exact he.symm
    _ = _ := Finset.sum_coe_sort
      (Finset.univ.filter (fun i => admissible i (routeTreeMomentum G hc root (b i))))
      (fun i => W i (routeTreeMomentum G hc root (b i)))

/-- A connected Wick matching can be split into one line for each
rooted tree edge and the independent loop lines. The indices are the
original pairing slots, so parallel lines and self-contractions
remain distinct. The loop count is the internal line count minus
the vertex count plus one. -/
theorem exists_wickTreeLoopEquiv {q : ℕ}
    (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (root : V)
    (hc : (diracWickContractionGraph b w σ).Connected) :
    let G := diracWickContractionGraph b w σ
    ∃ e : ({v : V // v ≠ root} ⊕ Fin (q+1-Fintype.card V)) ≃ Fin q,
      (∀ v : {v : V // v ≠ root},
        let p := renormalizedAnchorParent G hc root v
        let i := e (.inl v)
        (b (σ i) = v.val ∧ w i = p) ∨ (b (σ i) = p ∧ w i = v.val)) ∧
      ∀ (p : Fin q → A) (v : V),
        let line (i : Fin q) := (if b (σ i) = v then p i else 0) - if w i = v then p i else 0
        let oriented (u : {u : V // u ≠ root}) :=
          if b (σ (e (.inl u))) = u.val then p (e (.inl u)) else -p (e (.inl u))
        ∑ i, line i = treeMomentumDivergence G hc root oriented v +
          ∑ j : Fin (q+1-Fintype.card V), line (e (.inr j)) := by
  classical
  intro G
  let U := {v : V // v ≠ root}
  have hline (v : U) : ∃ i : Fin q,
      (b (σ i) = v.val ∧ w i = renormalizedAnchorParent G hc root v) ∨
        (b (σ i) = renormalizedAnchorParent G hc root v ∧ w i = v.val) :=
    (renormalizedAnchorParent_adj G hc root v).2
  let f (v : U) : Fin q := (hline v).choose
  have hf := fun v => (hline v).choose_spec
  have hpair (v : U) :
      (renormalizedAnchorParentEdge G hc root v).val = s(b (σ (f v)), w (f v)) := by
    apply Sym2.eq_iff.mpr
    rcases hf v with h | h
    · exact Or.inl ⟨h.1.symm,h.2.symm⟩
    · exact Or.inr ⟨h.2.symm,h.1.symm⟩
  have hfi : Function.Injective f := by
    intro v u h
    apply renormalizedAnchorParentEdge_injective G hc root
    apply Subtype.ext
    rw [hpair v,hpair u,h]
  let selected := Set.range f
  have hcard : Fintype.card (selectedᶜ : Set (Fin q)) = q+1-Fintype.card V := by
    have hcount : Fintype.card selected = Fintype.card U :=
      (Fintype.card_congr (Equiv.ofInjective f hfi)).symm
    have hsub : Fintype.card U + 1 = Fintype.card V := by
      dsimp only [U]
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have hV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
      omega
    change Fintype.card {i : Fin q // i ∉ selected} = _
    rw [Fintype.card_subtype_compl,hcount,Fintype.card_fin]
    omega
  let e := ((Equiv.ofInjective f hfi).sumCongr (Fintype.equivFinOfCardEq hcard).symm).trans
    (Equiv.Set.sumCompl selected)
  refine ⟨e,fun v => hf v,?_⟩
  intro p v line oriented
  have he := Fintype.sum_equiv e (fun j => line (e j)) line (fun _ => rfl)
  rw [← he, Fintype.sum_sum_type, treeMomentumDivergence]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  let i := e (.inl u)
  let a := renormalizedAnchorParent G hc root u
  have hne : a ≠ u.val := (renormalizedAnchorParent_adj G hc root u).ne.symm
  have hi : (b (σ i) = u.val ∧ w i = a) ∨ (b (σ i) = a ∧ w i = u.val) := hf u
  change ((if b (σ i) = v then p i else 0) - if w i = v then p i else 0) =
    (if u.val = v then oriented u else 0) - if a = v then oriented u else 0
  have hor : oriented u = if b (σ i) = u.val then p i else -p i := rfl
  rcases hi with hi | hi
  · simp only [hor,hi.1,hi.2,ite_true]
  · rw [hor,hi.1,ite_eq_right hne,hi.2]
    by_cases hv : a = v <;> by_cases hu : u.val = v <;> simp [hv,hu]

end TiltedIsing.Impl.Reference.GMT20Parameters
