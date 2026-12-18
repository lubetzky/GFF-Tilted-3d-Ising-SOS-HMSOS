-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopBareOrdering
import all TiltedIsing.Impl.Reference.GMT17PrintedTopCanonicalMass
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMass
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareSupport
import Mathlib.Tactic

/-! # Rooted bare placements with the vertex determinant permutations -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The permutations of all slots at each of the incoming vertices. -/
abbrev TopContourRelabeling {s : ℕ} (endpoints : Fin (s + 1) → BareEndpoint) :=
  ∀ i, Equiv.Perm (Fin (2 * ((endpoints i).degree + 1)))

/-- Retained slots, colors and relative placements, with the vertex
determinant orderings made explicit. -/
abbrev TopPlacedOrdering (s d : ℕ) :=
  Σ endpoints : Fin (s + 1) → BareEndpoint,
    TopContourPlacement endpoints d × TopContourRelabeling endpoints

/-- The complete rooted word in the permuted native vertex order. -/
noncomputable def topPlacedOrderingContour {s d : ℕ} (v : TopPlacedOrdering s d) :
    PlaneTopContourDatum (fun i => (v.1 i).degree) d :=
  planeTopContourPermute (Equiv.sigmaCongrRight v.2.2)
    (topContourPlacementWord v.1 v.2.1).val

private theorem topPlacedOrderingContour_output {s d : ℕ} (v : TopPlacedOrdering s d) :
    planeTopContourOutput (topPlacedOrderingContour v) =
      (topContourPlacementDatum v.1 v.2.1).1.val := by
  funext i
  exact congrArg (topContourPlacementWord v.1 v.2.1).val.1
    ((Equiv.sigmaCongrRight v.2.2).symm_apply_apply (v.2.1.1 i))

/-- Restore the native rooted datum by transporting the retained and
fast occurrences together through each vertex permutation. -/
noncomputable def topPlacedOrderingDatum {s d : ℕ} (v : TopPlacedOrdering s d) :
    RootedTopWord d × PlaneWickDatum (s + 1) d :=
  ((topContourPlacementDatum v.1 v.2.1).1, planeTopContourWick (topPlacedOrderingContour v))

private noncomputable def topFullContour {s d : ℕ}
    (R : RootedTopWord d × PlaneWickDatum (s + 1) d) :
    Σ degree : Fin (s + 1) → ℕ, PlaneTopContourDatum degree d :=
  ⟨R.2.degree, (planeDatumLeg R.2 R.1.val, R.2.external)⟩

private theorem topFullContour_ordering {s d : ℕ} (v : TopPlacedOrdering s d) :
    topFullContour (topPlacedOrderingDatum v) = ⟨_, topPlacedOrderingContour v⟩ := by
  refine congrArg (Sigma.mk _) (Prod.ext ?_ rfl)
  change planeDatumLeg (planeTopContourWick (topPlacedOrderingContour v))
    (topContourPlacementDatum v.1 v.2.1).1.val = _
  rw [← topPlacedOrderingContour_output, planeTopContourWick_restore]

private theorem range_topPlacedOrderingDatum_word {s d : ℕ} (v : TopPlacedOrdering s d)
    (i : Fin (s + 1)) {x : Position}
    (hx : ∀ b : Fin (2 * ((v.1 i).degree + 1)),
      ((topContourPlacementWord v.1 v.2.1).val.1 ⟨i, b⟩).1 = x + (v.1 i).sites b) :
    Set.range (fun b : Fin (2 * ((v.1 i).degree + 1)) => x + (v.1 i).sites b) =
    Set.range (fun b : Fin (2 * ((topPlacedOrderingDatum v).2.degree i + 1)) =>
      (planeDatumLeg (topPlacedOrderingDatum v).2 (topPlacedOrderingDatum v).1.val ⟨i, b⟩).1) := by
  let rangeAt (R : Σ degree : Fin (s + 1) → ℕ, PlaneTopContourDatum degree d) :=
    Set.range (fun b : Fin (2 * (R.1 i + 1)) => (R.2.1 ⟨i, b⟩).1)
  change _ = rangeAt (topFullContour (topPlacedOrderingDatum v))
  rw [topFullContour_ordering]
  change _ = Set.range (fun b => ((topContourPlacementWord v.1 v.2.1).val.1
    ⟨i, (v.2.2 i).symm b⟩).1)
  simp_rw [hx]
  ext y
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨v.2.2 i b, congrArg (fun j => x + (v.1 i).sites j) ((v.2.2 i).symm_apply_apply b)⟩
  · rintro ⟨b, rfl⟩
    exact ⟨(v.2.2 i).symm b, rfl⟩

/-- A rooted native word and its selection determine the shape,
the relative placements, and every incoming permutation. This counts
each placed determinant term exactly once. -/
theorem topPlacedOrderingDatum_injective {s d : ℕ} :
    Function.Injective (topPlacedOrderingDatum (s := s) (d := d)) := by
  rintro ⟨endpoints, u, σ⟩ ⟨other, v, τ⟩ h
  let A : TopPlacedOrdering s d := ⟨endpoints, u, σ⟩
  let B : TopPlacedOrdering s d := ⟨other, v, τ⟩
  change topPlacedOrderingDatum A = topPlacedOrderingDatum B at h
  obtain ⟨x, hx⟩ := (topContourPlacementWord endpoints u).property.2
  obtain ⟨y, hy⟩ := (topContourPlacementWord other v).property.2
  have hd (i : Fin (s + 1)) : (endpoints i).degree = (other i).degree :=
    congrArg (fun R : RootedTopWord d × PlaneWickDatum (s + 1) d => R.2.degree i) h
  have hshape (i : Fin (s + 1)) : endpoints i = other i ∧ x i = y i := by
    apply BareEndpoint.eq_and_anchor_eq_of_placed_sites (hd i)
    calc
      _ = _ := range_topPlacedOrderingDatum_word A i (fun b => hx ⟨i, b⟩)
      _ = Set.range (fun b : Fin (2 * ((topPlacedOrderingDatum B).2.degree i + 1)) =>
        (planeDatumLeg (topPlacedOrderingDatum B).2 (topPlacedOrderingDatum B).1.val ⟨i, b⟩).1) :=
        congrArg (fun R : RootedTopWord d × PlaneWickDatum (s + 1) d =>
          Set.range (fun b : Fin (2 * (R.2.degree i + 1)) =>
            (planeDatumLeg R.2 R.1.val ⟨i, b⟩).1)) h
      _ = _ := (range_topPlacedOrderingDatum_word B i (fun b => hy ⟨i, b⟩)).symm
  have he : endpoints = other := funext fun i => (hshape i).1
  subst other
  have hq := congrArg topFullContour h
  rw [topFullContour_ordering, topFullContour_ordering] at hq
  have hq' : topPlacedOrderingContour A = topPlacedOrderingContour B := by
    exact eq_of_heq (Sigma.mk.inj_iff.mp hq).2
  have hp (i : Fin (s + 1)) : (σ i).symm = (τ i).symm := by
    apply (endpoints i).perm_eq_of_site_eq
    intro b
    have hh := congrArg (fun q : PlaneTopContourDatum (fun j => (endpoints j).degree) d =>
      (q.1 ⟨i, b⟩).1) hq'
    change ((topContourPlacementWord endpoints u).val.1 ⟨i, (σ i).symm b⟩).1 =
      ((topContourPlacementWord endpoints v).val.1 ⟨i, (τ i).symm b⟩).1 at hh
    rw [hx, hy, (hshape i).2] at hh
    exact add_left_cancel hh
  have hστ : σ = τ := funext fun i => by simpa only [Equiv.symm_symm] using congrArg Equiv.symm (hp i)
  subst τ
  have hq'' := (planeTopContourPermute (Equiv.sigmaCongrRight σ)).injective hq'
  have huv : u = v := by
    let E := planeTopRelativeContourEquiv (fun b : PlaneSlot (fun i => (endpoints i).degree) =>
      (endpoints b.1).sites b.2) (m := d)
    apply E.injective
    apply Subtype.ext
    exact hq'' 
  subst v
  rfl

/-- A nonzero rooted Wick datum is represented by a placed bare
contour with its vertex orderings. All slots, including the fast
complement, travel through the relabelling. -/
theorem mem_range_topPlacedOrderingDatum_of_ne_zero {s d : ℕ}
    (a : ℝ) (R : RootedTopWord d × PlaneWickDatum (s + 1) d)
    (h : planeWickTerm (planeCovariance 0 0) (planeBare a) R.1.val R.2 ≠ 0) :
    R ∈ Set.range (topPlacedOrderingDatum (s := s) (d := d)) := by
  classical
  obtain ⟨w, D⟩ := R
  change planeWickTerm _ _ w.val D ≠ 0 at h
  have hv (i : Fin (s + 1)) :
      planeBare a (D.degree i) (fun b => planeDatumLeg D w.val ⟨i, b⟩) ≠ 0 := by
    intro hz
    apply h
    unfold planeWickTerm
    split_ifs
    · rfl
    · rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      rw [hz, zero_mul]
  obtain ⟨degree, e, c⟩ := D
  let D : PlaneWickDatum (s + 1) d := ⟨degree, e, c⟩
  let q : PlaneTopContourDatum degree d := (planeDatumLeg D w.val, e)
  have hout : planeTopContourOutput q = w.val := funext (planeDatumLeg_external D w.val)
  have hw : planeTopContourWick q = D := by
    change (⟨degree, e, fun b => planeDatumLeg D w.val b.val⟩ : PlaneWickDatum (s + 1) d) =
      ⟨degree, e, c⟩
    exact congrArg (fun co => (⟨degree, e, co⟩ : PlaneWickDatum (s + 1) d))
      (funext (planeDatumLeg_internal D w.val))
  have hex (i : Fin (s + 1)) :
      ∃ (e : BareEndpoint) (he : e.degree = degree i) (x : Position)
        (σ : Equiv.Perm (Fin (2 * (degree i + 1)))),
        ∀ b, (q.1 ⟨i, b⟩).1 = x + e.sites (Fin.cast (by rw [he]) (σ b)) := by
    obtain ⟨⟨e, he⟩, x, σ, hσ⟩ := exists_bareOrdering_of_planeBare_ne_zero a _ (hv i)
    exact ⟨e, he, x, σ, hσ⟩
  choose endpoints he anchor ρ hρ using hex
  have hdegree : degree = fun i => (endpoints i).degree := (funext he).symm
  subst degree
  let q' := planeTopContourPermute (Equiv.sigmaCongrRight ρ) q
  have hpout : planeTopContourOutput q' = planeTopContourOutput q := by
    funext i
    exact congrArg q.1 ((Equiv.sigmaCongrRight ρ).symm_apply_apply (q.2 i))
  have hroot : (planeTopContourOutput q' 0).1 = 0 := by rw [hpout, hout]; exact w.property
  have hgeom (b : PlaneSlot (fun i => (endpoints i).degree)) :
      (q'.1 b).1 = anchor b.1 + (endpoints b.1).sites b.2 := by
    obtain ⟨i, b⟩ := b
    have hh := hρ i ((ρ i).symm b)
    change (q.1 ⟨i, (ρ i).symm b⟩).1 = _
    simpa only [Equiv.apply_symm_apply, Fin.cast_eq_self] using hh
  let E := planeTopRelativeContourEquiv (fun b : PlaneSlot (fun i => (endpoints i).degree) =>
    (endpoints b.1).sites b.2) (m := d)
  let u := E.symm ⟨q', hroot, ⟨anchor, hgeom⟩⟩
  have hu : (topContourPlacementWord endpoints u).val = q' :=
    congrArg Subtype.val (E.apply_symm_apply _)
  refine ⟨⟨endpoints, u, fun i => (ρ i).symm⟩, ?_⟩
  have hperm : planeTopContourPermute (Equiv.sigmaCongrRight (fun i => (ρ i).symm)) q' = q :=
    (planeTopContourPermute (Equiv.sigmaCongrRight ρ)).symm_apply_apply q
  apply Prod.ext
  · apply Subtype.ext
    change planeTopContourOutput (topContourPlacementWord endpoints u).val = _
    rw [hu, hpout, hout]
  · change planeTopContourWick (planeTopContourPermute (Equiv.sigmaCongrRight
      (fun i => (ρ i).symm)) (topContourPlacementWord endpoints u).val) = _
    rw [hu, hperm, hw]

end TiltedIsing.Impl.Reference.GMT17Printed
