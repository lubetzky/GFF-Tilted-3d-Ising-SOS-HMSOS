-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorMomentumRouting
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSignedModeGraphs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Routing the lines of the signed mode graphs

The finite Wick coefficient identifies the labels of the two ends of
each diagonal line. The rooted solver preserves the antiperiodic
coset whenever the vertex incidences, including the external legs,
are even. These are finite-sum steps of the GMT20 Appendix B limit
(arXiv:1904.07526).
-/

public section

open Classical

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- The diagonal Wick weight is a signed product of one factor per
line, supported on equality of the paired endpoint labels. -/
theorem gaussianMomentCoefficient_diagonal_lines {d q : ℕ} (g : Fin d → ℂ)
    (b w : Fin q → Fin d) (σ : Equiv.Perm (Fin q)) :
    gaussianMomentCoefficient ((Matrix.diagonal g).submatrix b w) σ =
      if ∀ i, b (σ i) = w i then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, g (w i)
      else 0 := by
  classical
  by_cases h : ∀ i, b (σ i) = w i
  · rw [ite_eq_left h]
    simp only [gaussianMomentCoefficient, Matrix.submatrix_apply, h, Matrix.diagonal_apply_eq]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    simp only [gaussianMomentCoefficient, Matrix.submatrix_apply, h, ite_false]
    have hz : (∏ j, Matrix.diagonal g (b (σ j)) (w j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne g hi)
    rw [hz, mul_zero]

/-- In the actual signed polynomial of a fixed occurrence choice,
discard unequal endpoint labels before evaluating the line product.
The connectedness test and both permutation signs are retained. -/
theorem balancedWickGraphPolynomial_diagonal_lines {d m r n : ℕ}
    {colour : Fin n → Bool} (g : Fin m → ℂ)
    (a : GaussianOccurrenceFamily (Fin (r+1)) n)
    (E : SiteCluster.BalancedWickChoice colour) (b w : Fin n → Fin m)
    (v : Fin n → Grassmann.GeneratorSpace d) :
    let role := firstTreeChoiceRole colour E.val
    let f := SiteCluster.balancedWickFamily a E
    let B := b ∘ firstTreeRoleBlackSlot role E.property
    let W := w ∘ firstTreeRoleWhiteSlot role E.property
    SiteCluster.balancedWickGraphPolynomial (Matrix.diagonal g) a E b w v =
      (f.wickSign * ∑ σ : Equiv.Perm (Fin (firstTreeRoleCount role .fastBlack)),
        if (diracWickContractionGraph f.blackVertex f.whiteVertex σ).reachableSetoid = ⊤ then
          if ∀ i, B (σ i) = W i then ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, g (W i)
          else 0
        else 0) • ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external)
          (v ∘ firstTreeRoleExternalSlot role E.property) := by
  classical
  intro role f B W
  unfold SiteCluster.balancedWickGraphPolynomial
  dsimp only
  simp only [role, f, B, W, gaussianMomentCoefficient_diagonal_lines]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The divergence of a complete set of oriented contraction lines,
with black and white vertex maps on the original Wick slots. -/
@[expose] noncomputable def wickLineDivergence {q : ℕ} {A : Type*} [AddCommGroup A]
    (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (p : Fin q → A) (v : V) : A :=
  ∑ i, ((if b (σ i) = v then p i else 0) - if w i = v then p i else 0)

private theorem wickLineDivergence_map {q : ℕ} {A B : Type*}
    [AddCommGroup A] [AddCommGroup B]
    (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (p : Fin q → A)
    (f : A →+ B) (v : V) :
    wickLineDivergence b w σ (f ∘ p) v = f (wickLineDivergence b w σ p v) := by
  simp only [wickLineDivergence, map_sum, map_sub, Function.comp_apply, apply_ite, map_zero]

private theorem wickLineDivergence_sum {q : ℕ} {A : Type*} [AddCommGroup A]
    (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (p : Fin q → A) :
    ∑ v, wickLineDivergence b w σ p v = 0 := by
  unfold wickLineDivergence
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self,
    Finset.sum_const_zero]

/-- Each connected matching admits a routing of its full line momenta
for every assignment to the independent loop slots. The solution is
unique. For doubled integer momenta, if the prescribed external
charge has the unsigned internal incidence parity at each vertex,
odd loop labels give odd labels on every routed line. -/
theorem exists_wickAntiperiodicRouting {q : ℕ}
    (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (root : V)
    (hc : (diracWickContractionGraph b w σ).Connected) :
    ∃ e : ({v : V // v ≠ root} ⊕ Fin (q+1-Fintype.card V)) ≃ Fin q,
      ∀ (charge : V → ℤ), (∑ v, charge v = 0) →
        ∀ m : Fin (q+1-Fintype.card V) → ℤ,
        ∃! p : Fin q → ℤ,
          wickLineDivergence b w σ p = charge ∧
          (∀ j, p (e (.inr j)) = m j) ∧
          ((∀ v, (charge v : ZMod 2) = wickLineDivergence b w σ (fun _ => (1 : ZMod 2)) v) →
            (∀ j, Odd (m j)) → ∀ i, Odd (p i)) := by
  classical
  let G := diracWickContractionGraph b w σ
  obtain ⟨e, hedge, hsplit⟩ := exists_wickTreeLoopEquiv (A := ℤ) b w σ root hc
  refine ⟨e, ?_⟩
  intro charge hcharge m
  let free (j : Fin q) : ℤ := Sum.elim (fun _ => 0) m (e.symm j)
  let rhs (v : V) : ℤ := charge v - wickLineDivergence b w σ free v
  have hrhs : ∑ v, rhs v = 0 := by
    simp only [rhs, Finset.sum_sub_distrib, hcharge, wickLineDivergence_sum, sub_zero]
  let r := routeTreeMomentum G hc root rhs
  let orient (u : {v : V // v ≠ root}) (x : ℤ) :=
    if b (σ (e (.inl u))) = u.val then x else -x
  let p (j : Fin q) := Sum.elim (fun u => orient u (r u)) m (e.symm j)
  have hpfree j : p (e (.inr j)) = m j := by simp [p]
  have hptree u : orient u (p (e (.inl u))) = r u := by
    simp only [p, e.symm_apply_apply, Sum.elim_inl, orient]
    split_ifs
    · rfl
    · exact neg_neg _
  have hsplit' (a : Fin q → ℤ) (v : V) :
      wickLineDivergence b w σ a v =
        treeMomentumDivergence G hc root (fun u => orient u (a (e (.inl u)))) v +
          ∑ j, ((if b (σ (e (.inr j))) = v then a (e (.inr j)) else 0) -
            if w (e (.inr j)) = v then a (e (.inr j)) else 0) := hsplit a v
  have hfree v := hsplit' free v
  simp only [free, e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, orient,
    neg_zero, ite_self, treeMomentumDivergence, sub_zero, Finset.sum_const_zero,
    zero_add] at hfree
  have hpdiv : wickLineDivergence b w σ p = charge := by
    funext v
    rw [hsplit', show (fun u => orient u (p (e (.inl u)))) = r from funext hptree,
      treeMomentumDivergence_routeTreeMomentum G hc root rhs hrhs]
    simp only [hpfree, ← hfree v]
    exact sub_add_cancel _ _
  have hunique (a : Fin q → ℤ) (ha : wickLineDivergence b w σ a = charge)
      (haf : ∀ j, a (e (.inr j)) = m j) : a = p := by
    have ht : (fun u => orient u (a (e (.inl u)))) = r := by
      apply treeMomentumDivergence_injective G hc root
      funext v
      have hv := hsplit' a v
      rw [ha] at hv
      simp only [haf, ← hfree v] at hv
      rw [treeMomentumDivergence_routeTreeMomentum G hc root rhs hrhs]
      exact eq_sub_iff_add_eq.mpr hv.symm
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    cases i with
    | inl u =>
      have he := (congrFun ht u).trans (hptree u).symm
      dsimp only [orient] at he
      split_ifs at he with h
      · exact he
      · exact neg_injective he
    | inr j => exact (haf j).trans (hpfree j).symm
  refine ⟨p, ⟨hpdiv, hpfree, ?_⟩, fun a ha => hunique a ha.1 ha.2.1⟩
  intro hpar hm i
  let a : Fin q → ZMod 2 := fun j => (p j : ZMod 2)
  have haf j : a (e (.inr j)) = 1 := by
    change (p (e (.inr j)) : ZMod 2) = 1
    rw [hpfree]
    exact (hm j).intCast_zmod_two
  have ha v : wickLineDivergence b w σ a v =
      wickLineDivergence b w σ (fun _ => (1 : ZMod 2)) v := by
    change wickLineDivergence b w σ ((Int.castAddHom (ZMod 2)) ∘ p) v = _
    rw [wickLineDivergence_map, hpdiv]
    exact hpar v
  have hsplit₂ (s : Fin q → ZMod 2) (v : V) :
      wickLineDivergence b w σ s v =
        treeMomentumDivergence G hc root (fun u => s (e (.inl u))) v +
          ∑ j, ((if b (σ (e (.inr j))) = v then s (e (.inr j)) else 0) -
              if w (e (.inr j)) = v then s (e (.inr j)) else 0) := by
    let line (j : Fin q) := (if b (σ j) = v then s j else 0) -
      if w j = v then s j else 0
    change ∑ j, line j = _
    rw [← Fintype.sum_equiv e (fun j => line (e j)) line (fun _ => rfl),
      Fintype.sum_sum_type, treeMomentumDivergence]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    dsimp only [line]
    rcases hedge u with h | h
    · rw [h.1,h.2]
    · rw [h.1,h.2]
      simp only [CharTwo.sub_eq_add]
      apply add_comm
  have hat : (fun u => a (e (.inl u))) = fun _ => 1 := by
    apply treeMomentumDivergence_injective G hc root
    funext v
    have h := ha v
    rw [hsplit₂ a, hsplit₂ (fun _ => 1)] at h
    simp only [haf] at h
    exact add_right_cancel h
  apply ZMod.intCast_eq_one_iff_odd.mp
  change a i = 1
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | inl u => exact congrFun hat u
  | inr j => exact haf j

/-- The two doubled momentum components of a square-torus
graph route using the same selected tree edges. The routed momenta
are in the antiperiodic coset in both components. -/
theorem exists_wickAntiperiodicPlaneRouting {q : ℕ}
    (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (root : V)
    (hc : (diracWickContractionGraph b w σ).Connected) :
    ∃ e : ({v : V // v ≠ root} ⊕ Fin (q+1-Fintype.card V)) ≃ Fin q,
      ∀ (charge : V → ℤ × ℤ), (∑ v, charge v = 0) →
        (∀ v, ((charge v).1 : ZMod 2) = wickLineDivergence b w σ (fun _ => (1 : ZMod 2)) v ∧
          ((charge v).2 : ZMod 2) = wickLineDivergence b w σ (fun _ => (1 : ZMod 2)) v) →
        ∀ m : Fin (q+1-Fintype.card V) → ℤ × ℤ,
          (∀ j, Odd (m j).1 ∧ Odd (m j).2) →
          ∃! p : Fin q → ℤ × ℤ,
            wickLineDivergence b w σ p = charge ∧
            (∀ j, p (e (.inr j)) = m j) ∧ (∀ i, Odd (p i).1 ∧ Odd (p i).2) := by
  obtain ⟨e, he⟩ := exists_wickAntiperiodicRouting b w σ root hc
  refine ⟨e, ?_⟩
  intro charge hcharge hpar m hm
  let f := AddMonoidHom.fst ℤ ℤ
  let g := AddMonoidHom.snd ℤ ℤ
  have hf : ∑ v, f (charge v) = 0 := by rw [← map_sum, hcharge, map_zero]
  have hg : ∑ v, g (charge v) = 0 := by rw [← map_sum, hcharge, map_zero]
  obtain ⟨x, ⟨hxb,hxf,hxo⟩, hx⟩ := he (f ∘ charge) hf (f ∘ m)
  obtain ⟨y, ⟨hyb,hyf,hyo⟩, hy⟩ := he (g ∘ charge) hg (g ∘ m)
  let p (i : Fin q) := (x i,y i)
  have hfx : f ∘ p = x := rfl
  have hgy : g ∘ p = y := rfl
  have hb : wickLineDivergence b w σ p = charge := by
    funext v
    apply Prod.ext
    · change f (wickLineDivergence b w σ p v) = f (charge v)
      rw [← wickLineDivergence_map, hfx, hxb]
      rfl
    · change g (wickLineDivergence b w σ p v) = g (charge v)
      rw [← wickLineDivergence_map, hgy, hyb]
      rfl
  refine ⟨p, ⟨hb, fun j => Prod.ext (hxf j) (hyf j), fun i => ?_⟩, ?_⟩
  · exact ⟨hxo (fun v => (hpar v).1) (fun j => (hm j).1) i,
      hyo (fun v => (hpar v).2) (fun j => (hm j).2) i⟩
  · intro a ha
    have hax : f ∘ a = x := by
      apply hx
      refine ⟨?_, fun j => congrArg f (ha.2.1 j), fun _ _ i => (ha.2.2 i).1⟩
      funext v
      rw [wickLineDivergence_map, ha.1]
      rfl
    have hay : g ∘ a = y := by
      apply hy
      refine ⟨?_, fun j => congrArg g (ha.2.1 j), fun _ _ i => (ha.2.2 i).2⟩
      funext v
      rw [wickLineDivergence_map, ha.1]
      rfl
    exact funext fun i => Prod.ext (congrFun hax i) (congrFun hay i)

end TiltedIsing.Impl.Reference.GMT20Parameters
