-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourPositions
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopExpandedMass
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMass
import Mathlib.Tactic

/-! # Summability on the low-order canonical contour coordinates

The rooted one-vertex choices are finite. For two plaquettes the
spatial sum is controlled separately for each of the three expanded
Pfaffian pairings, using a summable cross line.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical

private theorem planeTopContourTerm_zero_off_rooted {s m : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (offset : PlaneSlot degree → Position)
    (weight : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (hw : ∀ w, (w 0).1 ≠ 0 → weight w = 0)
    (q : PlaneTopContourDatum degree m)
    (hq : ¬ ((planeTopContourOutput q 0).1 = 0 ∧
      ∃ a : Fin (s + 1) → Position, ∀ b, (q.1 b).1 = a b.1 + offset b)) :
    planeTopContourTerm C offset weight (fun _ => 1) q = 0 := by
  by_cases h : (planeTopContourOutput q 0).1 = 0
  · have ha : ¬ ∃ a : Fin (s + 1) → Position, ∀ b, (q.1 b).1 = a b.1 + offset b :=
      fun h' => hq ⟨h, h'⟩
    simp only [planeTopContourTerm, show ∀ b : PlaneSlot degree,
      Equiv.sigmaCongrRight (fun _ => 1) b = b from fun _ => rfl, ite_eq_right ha]
  · simp [planeTopContourTerm, hw _ h]

private theorem summable_of_fin_fibers {A B X : Type*} [Finite A]
    {S : Set X} (e : A × B ≃ S) (f : X → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hz : ∀ x ∉ S, f x = 0)
    (hf : ∀ a, Summable (fun b => f (e (a, b)).val)) :
    Summable f := by
  have hprod : Summable (fun u : A × B => f (e u).val) :=
    (summable_prod_of_nonneg (fun u => hn (e u).val)).mpr ⟨hf, Summable.of_finite⟩
  refine (summable_subtype_iff_indicator.mp (e.summable_iff.mp hprod)).congr fun x => ?_
  by_cases hx : x ∈ S
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx, hz x hx]

private theorem planeTopContourTerm_norm_summable_of_relative {s m : ℕ}
    {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (offset : PlaneSlot degree → Position)
    (weight : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (hw : ∀ w, (w 0).1 ≠ 0 → weight w = 0)
    (h : ∀ u : (Fin (2 * (m + 1)) ↪ PlaneSlot degree) × (PlaneSlot degree → Fin 4),
      Summable (fun t : Fin s → Position => ‖planeTopContourTerm C offset weight (fun _ => 1)
        (planeTopRelativeContourEquiv offset (m := m) (u.1, u.2, t)).val‖)) :
    Summable (fun q : PlaneTopContourDatum degree m =>
      ‖planeTopContourTerm C offset weight (fun _ => 1) q‖) := by
  let S : Set (PlaneTopContourDatum degree m) := {q |
    (planeTopContourOutput q 0).1 = 0 ∧
        ∃ a : Fin (s + 1) → Position, ∀ b, (q.1 b).1 = a b.1 + offset b}
  let E := (Equiv.prodAssoc (Fin (2 * (m + 1)) ↪ PlaneSlot degree)
    (PlaneSlot degree → Fin 4) (Fin s → Position)).trans
    (planeTopRelativeContourEquiv offset (m := m))
  refine summable_of_fin_fibers (S := S) E _ (fun _ => norm_nonneg _) ?_ h
  intro q hq
  rw [planeTopContourTerm_zero_off_rooted C offset weight hw q hq, norm_zero]

/-- All expanded terms of a rooted one-vertex order are absolutely
summable. This applies both to the kinetic plaquette and to either
orientation of the sextic vertex. -/
theorem planeTopContourOne_norm_summable {m : ℕ} {degree : Fin 1 → ℕ}
    (C : Leg → Leg → ℂ) (offset : PlaneSlot degree → Position)
    (weight : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (hw : ∀ w, (w 0).1 ≠ 0 → weight w = 0) :
    Summable (fun q : PlaneTopContourDatum degree m =>
      ‖planeTopContourTerm C offset weight (fun _ => 1) q‖) := by
  apply planeTopContourTerm_norm_summable_of_relative C offset weight hw
  intro u
  let : Fintype (Fin 0 → Position) := Fintype.ofSubsingleton (fun i => Fin.elim0 i)
  exact Summable.of_finite

private theorem planeTopTwoQuartic_fast_length
    (D : PlaneWickDatum 2 1) (hd : D.degree = fun _ => 1) :
    (planeInternalSlots D).length = 4 := by
  have h := (planeSlots_perm_selected D).length_eq
  have h₈ : (planeSlots D.degree).length = 8 :=
    (congrArg (fun δ : Fin 2 → ℕ => (planeSlots δ).length) hd).trans (by decide)
  simp only [h₈, List.length_append, List.length_ofFn] at h
  omega

private theorem exists_list_four {α : Type*} (l : List α) (h : l.length = 4) :
    ∃ a b c d : α, l = [a, b, c, d] := by
  cases l with
  | nil => simp at h
  | cons a l =>
    cases l with
    | nil => simp at h
    | cons b l =>
      cases l with
      | nil => simp at h
      | cons c l =>
        cases l with
        | nil => simp at h
        | cons d l =>
          have hnil : l = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h; omega)
          exact ⟨a, b, c, d, by rw [hnil]⟩

private theorem planeTopRelativeTwo_site {degree : Fin 2 → ℕ}
    (offset : PlaneSlot degree → Position) (b : PlaneSlot degree) (t : Position) :
    Fin.cases 0 (fun _ : Fin 1 => t) b.1 + offset b =
      relativeVertexSite b.1 (offset b) t := by
  obtain ⟨i, j⟩ := b
  rcases Fin.eq_zero_or_eq_succ i with h | ⟨k, h⟩
  · subst i
    simp [relativeVertexSite]
  · subst i
    simp [relativeVertexSite, add_comm]

/-- The two-plaquette order is absolutely summable after expanding the
three fast pairings, separately from the grouped-order majorant. -/
theorem planeTopContourTwoPlaquettes_norm_summable
    (offset : PlaneSlot (fun _ : Fin 2 => 1) → Position)
    (weight : (Fin 4 → Leg) → ℂ)
    (hw : ∀ w, (w 0).1 ≠ 0 → weight w = 0)
    (L : ℝ) (hL : ∀ w, ‖weight w‖ ≤ L) :
    Summable (fun q : PlaneTopContourDatum (fun _ : Fin 2 => 1) 1 =>
      ‖planeTopContourTerm (planeCovariance 0 0) offset weight (fun _ => 1) q‖) := by
  refine planeTopContourTerm_norm_summable_of_relative (s := 1) (m := 1)
    (planeCovariance 0 0) offset weight hw ?_
  rintro ⟨e, color⟩
  let E : Position ≃ (Fin 1 → Position) :=
    { toFun := fun t _ => t
      invFun := fun t => t 0
      left_inv := fun _ => rfl
      right_inv := fun t => funext fun i => congrArg t (Subsingleton.elim 0 i) }
  refine E.summable_iff.mp ?_
  let q (t : Position) := (planeTopRelativeContourEquiv offset (m := 1) (e, color, E t)).val
  let D (t : Position) := planeTopContourWick (q t)
  let w (t : Position) := planeTopContourOutput (q t)
  obtain ⟨a, b, c, d, hslots⟩ := exists_list_four (planeInternalSlots (D 0))
    (planeTopTwoQuartic_fast_length (D 0) rfl)
  have hfast (t : Position) : planeInternalSlots (D t) = [a, b, c, d] := hslots
  let K (t : Position) (i j : PlaneSlot (fun _ : Fin 2 => 1)) :=
    planeCovariance 0 0 (relativeVertexSite i.1 (offset i) t, color i)
      (relativeVertexSite j.1 (offset j) t, color j)
  let f (t : Position) := weight (w t) * planeExternalSign (D t) *
    ∏ i, constantSiteVector ((q t).1 i).1 ((q t).1 i).2
  have hf (t : Position) : ‖f t‖ ≤ L := by
    have hsign : ‖planeExternalSign (D t)‖ = 1 := by
      simp [planeExternalSign]
    simp only [f, norm_mul, hsign, mul_one, norm_prod, norm_constantSiteVector_eq_one,
      Finset.prod_const_one]
    exact hL (w t)
  let P (t : Position) (i j k l : PlaneSlot (fun _ : Fin 2 => 1)) :=
    if i.1 = j.1 ∧ k.1 = l.1 then 0 else f t * (K t i j * K t k l)
  have hP (i j k l : PlaneSlot (fun _ : Fin 2 => 1)) : Summable (fun t => ‖P t i j k l‖) :=
    planeTopCrossPair_norm_summable Sigma.fst offset color i j k l f L hf
  have hK (t : Position) (i j : PlaneSlot (fun _ : Fin 2 => 1)) :
      planeCovariance 0 0 (planeDatumLeg (D t) (w t) i) (planeDatumLeg (D t) (w t) j) =
        K t i j := by
    simp only [D, w, planeTopContourWick_restore]
    change planeCovariance 0 0 (planeTopRelativePositions offset (e 0) (E t) i, color i)
        (planeTopRelativePositions offset (e 0) (E t) j, color j) = _
    rw [planeCovariance_top_eq_displacement, planeTopRelativePositions_sub]
    rw [show E t = fun _ : Fin 1 => t from rfl, planeTopRelativeTwo_site, planeTopRelativeTwo_site]
    exact (planeCovariance_top_eq_displacement _ _ _ _).symm
  have hterm (t : Position) :
      planeTopContourTerm (planeCovariance 0 0) offset weight (fun _ => 1) (q t) =
        P t a b c d - P t a c b d + P t a d b c := by
    have hp : ∃ anchor : Fin 2 → Position, ∀ i, ((q t).1 i).1 = anchor i.1 + offset i :=
      (planeTopRelativeContourEquiv offset (m := 1) (e, color, E t)).property.2
    have hx := planeConnectedPfaffian_two_eq_crossPairings (planeCovariance 0 0)
      (D t) (w t) a b c d (hfast t)
    dsimp only at hx
    simp_rw [hK] at hx
    simp only [planeTopContourTerm, show ∀ i : PlaneSlot (fun _ : Fin 2 => 1),
      Equiv.sigmaCongrRight (fun _ => 1) i = i from fun _ => rfl, if_pos hp, map_one,
      Units.val_one, Int.cast_one, Finset.prod_const_one, one_mul]
    change weight (w t) * (planeExternalSign (D t) *
      planeConnectedPfaffian (planeCovariance 0 0) (D t) (w t)) * _ = _
    rw [hx]
    unfold P f
    split_ifs <;> ring
  apply ((hP a b c d).add (hP a c b d) |>.add (hP a d b c)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro t
  change ‖planeTopContourTerm (planeCovariance 0 0) offset weight (fun _ => 1) (q t)‖ ≤ _
  rw [hterm]
  exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)

end TiltedIsing.Impl.Reference.GMT17Native
