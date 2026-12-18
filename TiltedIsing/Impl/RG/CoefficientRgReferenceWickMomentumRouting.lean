-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRoutingTree
import Mathlib.Tactic

/-! # Momentum constraints in the original Wick incidence graph -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Integer coefficients of the inverse incidence matrix for the selected
tree. Using integers lets the same routing act on real momenta and on
momenta taken modulo the reciprocal lattice. -/
@[expose] noncomputable def DiracConnectedIncidence.anchorCoefficient
    {V : Type*} {q : ℕ} (G : DiracConnectedIncidence V q)
    (u : V) (v : {v : V // v ≠ G.root}) : ℤ :=
  (G.orientedAnchorEquiv (Pi.single v (1 : ℤ))).val u

@[simp] theorem DiracConnectedIncidence.anchorCoefficient_root
    {V : Type*} {q : ℕ} (G : DiracConnectedIncidence V q)
    (v : {v : V // v ≠ G.root}) :
    G.anchorCoefficient G.root v = 0 :=
  (G.orientedAnchorEquiv (Pi.single v (1 : ℤ))).property

/-- The selected oriented edge differences are the integer coordinate
projections; this identity retains the original direction of each
contraction. -/
@[simp] theorem DiracConnectedIncidence.anchorCoefficient_parentLine
    {V : Type*} {q : ℕ} (G : DiracConnectedIncidence V q)
    (u v : {v : V // v ≠ G.root}) :
    G.anchorCoefficient (G.source (G.parentLine u)) v -
      G.anchorCoefficient (G.target (G.parentLine u)) v = if u = v then 1 else 0 := by
  let x := G.orientedAnchorEquiv (Pi.single v (1 : ℤ))
  change x.val _ - x.val _ = _
  rw [← G.orientedAnchorEquiv_symm_apply x u]
  change G.orientedAnchorEquiv.symm (G.orientedAnchorEquiv (Pi.single v (1 : ℤ))) u = _
  simp [Pi.single_apply]

/-- The anchored center is the integer linear combination of the
oriented spanning-line increments. -/
theorem DiracConnectedIncidence.orientedAnchorEquiv_apply
    {V X : Type*} [Fintype V] [AddCommGroup X] {q : ℕ} (G : DiracConnectedIncidence V q)
    (d : {v : V // v ≠ G.root} → X) (u : V) :
    (G.orientedAnchorEquiv d).val u = ∑ v, G.anchorCoefficient u v • d v := by
  let x : {x : V → X // x G.root = 0} :=
    ⟨fun u => ∑ v, G.anchorCoefficient u v • d v, by simp⟩
  suffices G.orientedAnchorEquiv d = x from congrArg (fun z => z.val u) this
  apply G.orientedAnchorEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  funext v
  rw [G.orientedAnchorEquiv_symm_apply]
  change d v = (∑ t, G.anchorCoefficient (G.source (G.parentLine v)) t • d t) -
    ∑ t, G.anchorCoefficient (G.target (G.parentLine v)) t • d t
  rw [← Finset.sum_sub_distrib]
  have h (t : {u : V // u ≠ G.root}) :
      G.anchorCoefficient (G.source (G.parentLine v)) t • d t -
        G.anchorCoefficient (G.target (G.parentLine v)) t • d t =
          (if v = t then (1 : ℤ) else 0) • d t := by
    rw [sub_eq_add_neg, ← sub_zsmul, G.anchorCoefficient_parentLine]
  simp_rw [h]
  rw [Finset.sum_eq_single v]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

/-- The signed momentum at a vertex is the sum of outgoing momenta
minus incoming momenta. Self lines cancel in this sum. -/
@[expose] noncomputable def DiracConnectedIncidence.momentumDivergence
    {V X : Type*} [AddCommGroup X] {q : ℕ} (G : DiracConnectedIncidence V q)
    (k : Fin q → X) (u : V) : X :=
  ∑ e, ((if G.source e = u then k e else 0) - (if G.target e = u then k e else 0))

private theorem reference_incidence_sum {V X : Type*} [Fintype V] [AddCommGroup X]
    {q : ℕ} (G : DiracConnectedIncidence V q) (x : V → ℤ) (k : Fin q → X) :
    (∑ u, x u • G.momentumDivergence k u) =
      ∑ e, (x (G.source e) - x (G.target e)) • k e := by
  unfold DiracConnectedIncidence.momentumDivergence
  simp only [Finset.smul_sum, smul_sub, Finset.sum_sub_distrib, sub_zsmul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun u e => x u • if G.source e = u then k e else 0),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun u e => x u • if G.target e = u then k e else 0)]
  simp [smul_ite, sub_eq_add_neg, Finset.sum_add_distrib]

/-- Exact oriented route at arbitrary loop momenta and external vertex
charges. The parent line absorbs the sum of the charges in its subtree
and the signed loop contributions. -/
@[expose] noncomputable def DiracConnectedIncidence.routeMomenta
    {V X : Type*} [Fintype V] [AddCommGroup X] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → X) (k : {e : Fin q // e ∉ Set.range G.parentLine} → X) : Fin q → X :=
  Sum.elim (fun v =>
    -(∑ u, G.anchorCoefficient u v • a u) -
      ∑ e : {e : Fin q // e ∉ Set.range G.parentLine},
        (G.anchorCoefficient (G.source e.val) v - G.anchorCoefficient (G.target e.val) v) • k e) k
    ∘ G.treeLoopEquiv.symm

@[simp] theorem DiracConnectedIncidence.routeMomenta_loop
    {V X : Type*} [Fintype V] [AddCommGroup X] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → X) (k : {e : Fin q // e ∉ Set.range G.parentLine} → X)
    (e : {e : Fin q // e ∉ Set.range G.parentLine}) :
    G.routeMomenta a k e.val = k e := by
  change (Sum.elim _ k) (G.treeLoopEquiv.symm e.val) = k e
  have h : G.treeLoopEquiv.symm e.val = Sum.inr e :=
    G.treeLoopEquiv.symm_apply_eq.mpr (G.treeLoopEquiv_inr e)
  rw [h]
  rfl

/-- A tree line is fixed by the external charges and independent loop
momenta in its cut. -/
theorem DiracConnectedIncidence.routeMomenta_parentLine
    {V X : Type*} [Fintype V] [AddCommGroup X] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → X) (k : {e : Fin q // e ∉ Set.range G.parentLine} → X)
    (v : {v : V // v ≠ G.root}) :
    G.routeMomenta a k (G.parentLine v) =
      -(∑ u, G.anchorCoefficient u v • a u) -
        ∑ e : {e : Fin q // e ∉ Set.range G.parentLine},
          (G.anchorCoefficient (G.source e.val) v - G.anchorCoefficient (G.target e.val) v) • k e := by
  have h : G.treeLoopEquiv.symm (G.parentLine v) = Sum.inl v :=
    G.treeLoopEquiv.symm_apply_eq.mpr (G.treeLoopEquiv_inl v)
  simp only [routeMomenta, Function.comp_apply, h, Sum.elim_inl]

private theorem reference_route_dual {V X : Type*} [Fintype V] [AddCommGroup X]
    {q : ℕ} (G : DiracConnectedIncidence V q) (a : V → X)
    (k : {e : Fin q // e ∉ Set.range G.parentLine} → X)
    (v : {v : V // v ≠ G.root}) :
    ∑ u, G.anchorCoefficient u v • (a u + G.momentumDivergence (G.routeMomenta a k) u) = 0 := by
  simp only [smul_add, Finset.sum_add_distrib, reference_incidence_sum]
  rw [← G.treeLoopEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [G.treeLoopEquiv_inl, G.treeLoopEquiv_inr, G.anchorCoefficient_parentLine,
    G.routeMomenta_loop]
  have htree :
      ∑ u, (if u = v then (1 : ℤ) else 0) • G.routeMomenta a k (G.parentLine u) =
        G.routeMomenta a k (G.parentLine v) := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro u _ hu
      simp [hu]
    · simp
  rw [htree, G.routeMomenta_parentLine]
  abel

/-- The independent loop momenta force exact conservation at every
unpinned vertex. The constraints hold in the group of physical momenta
and in the quotient by reciprocal shifts
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem DiracConnectedIncidence.routeMomenta_conserves
    {V X : Type*} [Fintype V] [AddCommGroup X] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → X) (k : {e : Fin q // e ∉ Set.range G.parentLine} → X)
    (u : V) (hu : u ≠ G.root) :
    a u + G.momentumDivergence (G.routeMomenta a k) u = 0 := by
  let x : {x : V → ℤ // x G.root = 0} := ⟨Pi.single u 1, by simp [Ne.symm hu]⟩
  let d := G.orientedAnchorEquiv.symm x
  let A (w : V) := a w + G.momentumDivergence (G.routeMomenta a k) w
  have hx (w : V) : x.val w = ∑ v, G.anchorCoefficient w v • d v := by
    rw [← G.orientedAnchorEquiv_apply, G.orientedAnchorEquiv.apply_symm_apply]
  have hz : (∑ w, x.val w • A w) = 0 := by
    calc
      _ = ∑ w, ∑ v, d v • (G.anchorCoefficient w v • A w) := by
        apply Finset.sum_congr rfl
        intro w _
        rw [hx, Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro v _
        rw [Int.zsmul_eq_mul, smul_smul, mul_comm]
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [← Finset.smul_sum, A, reference_route_dual, smul_zero, Finset.sum_const_zero]
  change A u = 0
  rw [Finset.sum_eq_single u] at hz
  · simpa [x] using hz
  · intro w _ hw
    simp [x, hw]
  · simp

/-- The total divergence is zero because every original line
contributes once at each end. -/
theorem DiracConnectedIncidence.sum_momentumDivergence
    {V X : Type*} [Fintype V] [AddCommGroup X] {q : ℕ} (G : DiracConnectedIncidence V q)
    (k : Fin q → X) :
    ∑ u, G.momentumDivergence k u = 0 := by
  unfold momentumDivergence
  rw [Finset.sum_comm]
  simp [Finset.sum_sub_distrib]

/-- A neutral external word gives exact momentum conservation also at
the pinned root. -/
theorem DiracConnectedIncidence.routeMomenta_conserves_root
    {V X : Type*} [Fintype V] [AddCommGroup X] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → X) (k : {e : Fin q // e ∉ Set.range G.parentLine} → X)
    (ha : ∑ u, a u = 0) :
    a G.root + G.momentumDivergence (G.routeMomenta a k) G.root = 0 := by
  have h : (∑ u, (a u + G.momentumDivergence (G.routeMomenta a k) u)) = 0 := by
    rw [Finset.sum_add_distrib, ha, G.sum_momentumDivergence, add_zero]
  rw [Finset.sum_eq_single G.root
    (fun u _ hu => G.routeMomenta_conserves a k u hu) (by simp)] at h
  exact h

/-- The routed momenta are the unique solution of the unpinned
conservation equations with those prescribed loop momenta. This
identifies the same constraints on both sides of a symbol comparison. -/
theorem DiracConnectedIncidence.eq_routeMomenta_of_conserves
    {V X : Type*} [Fintype V] [AddCommGroup X] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → X) (k : Fin q → X)
    (h : ∀ u, u ≠ G.root → a u + G.momentumDivergence k u = 0) :
    k = G.routeMomenta a (fun e => k e.val) := by
  apply G.treeLoopEquiv.surjective.injective_comp_right
  funext i
  cases i with
  | inr e => simp
  | inl v =>
    change k (G.parentLine v) = G.routeMomenta a _ (G.parentLine v)
    have hz : ∑ u, G.anchorCoefficient u v • (a u + G.momentumDivergence k u) = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      by_cases hu : u = G.root
      · simp [hu]
      · rw [h u hu, smul_zero]
    simp only [smul_add, Finset.sum_add_distrib, reference_incidence_sum] at hz
    rw [← G.treeLoopEquiv.sum_comp, Fintype.sum_sum_type] at hz
    simp only [G.treeLoopEquiv_inl, G.treeLoopEquiv_inr, G.anchorCoefficient_parentLine,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hz
    rw [G.routeMomenta_parentLine]
    exact eq_of_sub_eq_zero (show k (G.parentLine v) - _ = 0 from by
      rw [← hz]
      abel)

end TiltedIsing.Impl.RG
