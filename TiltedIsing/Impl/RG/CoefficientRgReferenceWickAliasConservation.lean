-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickAliases
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickAliases
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickSchwartzRouting
import Mathlib.Tactic

/-! # Conservation of physical momentum on each reciprocal branch -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The divergence commutes with conversion of the edge momenta. -/
theorem DiracConnectedIncidence.momentumDivergence_map
    {V X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {q : ℕ}
    (G : DiracConnectedIncidence V q) (F : X →+ Y) (p : Fin q → X) (u : V) :
    G.momentumDivergence (F ∘ p) u = F (G.momentumDivergence p u) := by
  unfold momentumDivergence
  simp only [map_sum, map_sub, apply_ite, map_zero, Function.comp_apply]

/-- The divergence of the shifted route splits into the divergence of
the original route and that of the shifts. -/
theorem DiracConnectedIncidence.momentumDivergence_add
    {V X : Type*} [AddCommGroup X] {q : ℕ} (G : DiracConnectedIncidence V q)
    (p h : Fin q → X) (u : V) :
    G.momentumDivergence (p + h) u = G.momentumDivergence p u + G.momentumDivergence h u := by
  unfold momentumDivergence
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hb : G.source e = u <;> by_cases hw : G.target e = u <;>
    simp only [hb, hw, ite_true, ite_false, Pi.add_apply] <;> abel

/-- The unpinned vertex residual is zero. The pinned residual
is the total external charge. -/
theorem DiracConnectedIncidence.routeMomenta_rootResidual
    {V X : Type*} [Fintype V] [AddCommGroup X] {q : ℕ}
    (G : DiracConnectedIncidence V q) (a : V → X)
    (k : {e : Fin q // e ∉ Set.range G.parentLine} → X) :
    a G.root + G.momentumDivergence (G.routeMomenta a k) G.root = ∑ v, a v := by
  have h : (∑ v, (a v + G.momentumDivergence (G.routeMomenta a k) v)) = ∑ v, a v := by
    rw [Finset.sum_add_distrib, G.sum_momentumDivergence, add_zero]
  rw [Finset.sum_eq_single G.root
    (fun v _ hv => G.routeMomenta_conserves a k v hv) (by simp)] at h
  exact h

private noncomputable def referenceWickAngularMomentumHom :
    ReferenceSamplingPlane →+ (ℝ × ℝ) where
  toFun := referenceWickAngularMomentum
  map_zero' := by simp [referenceWickAngularMomentum]
  map_add' := referenceWickAngularMomentum_add

private theorem referenceWickAngularMomentum_injective :
    Function.Injective referenceWickAngularMomentum := by
  intro p q hp
  apply neg_injective
  apply (smul_right_injective ReferenceSamplingPlane (show (2 * Real.pi : ℝ) ≠ 0 by positivity))
  exact referencePairCoordinates.injective hp

private theorem referenceReciprocal_add {p q : ℝ × ℝ}
    (hp : InfraredReciprocalMomentum p) (hq : InfraredReciprocalMomentum q) :
    InfraredReciprocalMomentum (p + q) := by
  obtain ⟨j, k, rfl⟩ := hp
  obtain ⟨l, m, rfl⟩ := hq
  exact ⟨j + l, k + m, by ext <;> simp [mul_add]⟩

/-- Full routed line momenta on one reciprocal branch. Loop momenta
are preserved and only the selected tree momenta are periodized. -/
@[expose] noncomputable def DiracConnectedIncidence.imageRoute
    {V : Type*} [Fintype V] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → ReferenceSamplingPlane)
    (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane)
    (s : {v : V // v ≠ G.root} → ReferenceShift × ReferenceShift) : Fin q → ReferenceSamplingPlane :=
  Sum.elim (fun v => referenceShiftAt (G.routeMomenta a k (G.parentLine v)) (s v)) k ∘
    G.treeLoopEquiv.symm

/-- The physical charges of the reciprocal branch conserve modulo the
reciprocal lattice. This holds at each unpinned vertex and also at
the root when its total angular charge is reciprocal. The same black-to-white divergence is
used before and after conversion to angular momentum. -/
theorem DiracConnectedIncidence.imageRoute_reciprocal_of_totalReciprocal
    {V : Type*} [Fintype V] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → ReferenceSamplingPlane)
    (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane)
    (s : {v : V // v ≠ G.root} → ReferenceShift × ReferenceShift) (u : V)
    (hu : u ≠ G.root ∨ InfraredReciprocalMomentum (referenceWickAngularMomentum (∑ v, a v))) :
    InfraredReciprocalMomentum (referenceWickAngularMomentum (a u) +
      G.momentumDivergence (referenceWickAngularMomentum ∘ G.imageRoute a k s) u) := by
  let p := G.routeMomenta a k
  let F := referenceWickAngularMomentumHom
  let Λ : (Fin 2 → ℤ) →+ ReferenceSamplingPlane :=
    { toFun := referenceLatticePoint
      map_zero' := referenceLatticePoint_zero
      map_add' := referenceLatticePoint_add }
  have h (e : Fin q) : ∃ z : Fin 2 → ℤ, G.imageRoute a k s e = p e + Λ z := by
    obtain ⟨t, rfl⟩ := G.treeLoopEquiv.surjective e
    cases t with
    | inl v =>
      have hv : G.imageRoute a k s (G.parentLine v) =
          referenceShiftAt (p (G.parentLine v)) (s v) := by
        have hv : G.treeLoopEquiv.symm (G.parentLine v) = Sum.inl v :=
          G.treeLoopEquiv.symm_apply_eq.mpr (G.treeLoopEquiv_inl v)
        simp only [imageRoute, Function.comp_apply, hv, Sum.elim_inl, p]
      rw [G.treeLoopEquiv_inl, hv]
      exact referenceShiftAt_reciprocal (p (G.parentLine v)) (s v)
    | inr e =>
      have he : G.treeLoopEquiv.symm e.val = Sum.inr e :=
        G.treeLoopEquiv.symm_apply_eq.mpr (G.treeLoopEquiv_inr e)
      refine ⟨0, ?_⟩
      simp only [G.treeLoopEquiv_inr, imageRoute, Function.comp_apply, he,
        Sum.elim_inr, p, G.routeMomenta_loop, map_zero, add_zero]
  choose z hz using h
  have hr : G.imageRoute a k s = p + Λ ∘ z := funext hz
  change InfraredReciprocalMomentum (F (a u) + G.momentumDivergence (F ∘ G.imageRoute a k s) u)
  rw [hr, G.momentumDivergence_map F, G.momentumDivergence_add, G.momentumDivergence_map Λ,
    ← map_add, ← add_assoc, F.map_add]
  apply referenceReciprocal_add _ (referenceWickAngularMomentum_reciprocal _)
  change InfraredReciprocalMomentum (F (a u + G.momentumDivergence (G.routeMomenta a k) u))
  by_cases hv : u = G.root
  · subst u
    rw [G.routeMomenta_rootResidual a k]
    exact hu.resolve_left (fun h => h rfl)
  · rw [G.routeMomenta_conserves a k u hv, map_zero]
    exact ⟨0, 0, by norm_num; rfl⟩

@[simp] theorem DiracConnectedIncidence.imageRoute_loop
    {V : Type*} [Fintype V] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → ReferenceSamplingPlane)
    (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane)
    (s : {v : V // v ≠ G.root} → ReferenceShift × ReferenceShift)
    (e : {e : Fin q // e ∉ Set.range G.parentLine}) :
    G.imageRoute a k s e.val = k e := by
  have he : G.treeLoopEquiv.symm e.val = Sum.inr e :=
    G.treeLoopEquiv.symm_apply_eq.mpr (G.treeLoopEquiv_inr e)
  simp only [imageRoute, Function.comp_apply, he, Sum.elim_inr]

/-- A nonzero incoming product that conserves ordinary physical momentum
at each unpinned vertex can contribute only on the unshifted route.
This criterion applies to inherited vertices of arbitrary valence
once their symbols are known to conserve ordinary momentum. -/
theorem DiracConnectedIncidence.imageRoute_eq_of_exactAngularConservation
    {V : Type*} [Fintype V] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → ReferenceSamplingPlane)
    (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane)
    (s : {v : V // v ≠ G.root} → ReferenceShift × ReferenceShift)
    (h : ∀ u, u ≠ G.root → referenceWickAngularMomentum (a u) +
      G.momentumDivergence (referenceWickAngularMomentum ∘ G.imageRoute a k s) u = 0) :
    G.imageRoute a k s = G.routeMomenta a k := by
  let F := referenceWickAngularMomentumHom
  have hF : Function.Injective F := referenceWickAngularMomentum_injective
  refine (G.eq_routeMomenta_of_conserves a (G.imageRoute a k s) ?_).trans ?_
  · intro u hu
    apply hF
    rw [map_add, ← G.momentumDivergence_map F, map_zero]
    exact h u hu
  · congr 1
    funext e
    exact G.imageRoute_loop a k s e

/-- Exact conservation at all vertices forces a neutral total charge.
This applies to a reciprocal branch even when the initial carrier only
asserts conservation modulo the reciprocal lattice. -/
theorem DiracConnectedIncidence.totalCharge_eq_zero_of_exactAngularConservation
    {V : Type*} [Fintype V] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → ReferenceSamplingPlane) (p : Fin q → ℝ × ℝ)
    (h : ∀ u, referenceWickAngularMomentum (a u) + G.momentumDivergence p u = 0) :
    ∑ v, a v = 0 := by
  let F := referenceWickAngularMomentumHom
  have hs : (∑ v, (F (a v) + G.momentumDivergence p v)) = 0 := Finset.sum_eq_zero (fun v _ => h v)
  rw [Finset.sum_add_distrib, G.sum_momentumDivergence, add_zero, ← map_sum, ← F.map_zero] at hs
  exact referenceWickAngularMomentum_injective hs

end TiltedIsing.Impl.RG
