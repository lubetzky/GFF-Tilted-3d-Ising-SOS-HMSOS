-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWeightedReadout
import all TiltedIsing.Impl.Reference.GMT17NativeFixedPlacementLimit
import all TiltedIsing.Impl.Reference.GMT17NativePlaneBareKernels
import Mathlib.Tactic

/-! # Support of a rooted bare top-shell insertion

A nonzero ordered coefficient of one bare contour matches the field
positions to the contour sites by a permutation. In particular, fixing
any one field fixes the contour translation up to its finitely many
site offsets. This gives a finite spatial sum at each bare degree for
the single-insertion part of GMT17 (6.52).
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- Each nonzero ordered bare word has a matching of its sites with
the positions of the ordered field labels. -/
theorem planeBareWordKernel_exists_perm_of_ne_zero {n : ℕ}
    {p : Fin n → Position} {w : Fin n → Leg} (h : planeBareWordKernel p w ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, p (σ j) = (w j).1 := by
  classical
  unfold planeBareWordKernel at h
  have hd := right_ne_zero_of_mul h
  rw [Matrix.det_apply'] at hd
  by_contra! hn
  apply hd
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨j, hj⟩ := hn σ
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]

/-- The root anchor in the bare kernel can be placed at any contour
site. The list of possible rooted displacements needs only the
differences of the contour offsets. -/
noncomputable def planeBareDisplacements : ℕ → Finset Position
  | 0 => ∅
  | 1 => Finset.univ.image fun ij : Fin 4 × Fin 4 =>
      plaquetteOffset ij.1 - plaquetteOffset ij.2
  | k + 2 => Finset.univ.image fun b : Bool × (Fin (2 * (k + 3)) × Fin (2 * (k + 3))) =>
      contourOffset b.1 (k + 3) b.2.1 - contourOffset b.1 (k + 3) b.2.2

/-- A bare insertion has bounded relative support with any distinguished
field as the root. -/
theorem planeBareUnit_sub_mem_displacements {k : ℕ} {w : Fin (2 * (k + 1)) → Leg}
    (h : planeBareUnit k w ≠ 0) (i j : Fin (2 * (k + 1))) :
    (w i).1 - (w j).1 ∈ planeBareDisplacements k := by
  classical
  cases k with
  | zero => exact (h rfl).elim
  | succ k =>
    cases k with
    | zero =>
      simp only [planeBareUnit, planeBare, planeBareQuarticKernel] at h
      have hs := right_ne_zero_of_mul h
      obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
      obtain ⟨σ, hσ⟩ := planeBareWordKernel_exists_perm_of_ne_zero ha
      apply Finset.mem_image.mpr
      refine ⟨(σ i, σ j), Finset.mem_univ _, ?_⟩
      rw [← hσ i, ← hσ j]
      abel
    | succ k =>
      simp only [planeBareUnit, planeBare, planeBareHigherKernel] at h
      obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hb)
      obtain ⟨σ, hσ⟩ := planeBareWordKernel_exists_perm_of_ne_zero ha
      apply Finset.mem_image.mpr
      refine ⟨(b, σ i, σ j), Finset.mem_univ _, ?_⟩
      rw [← hσ i, ← hσ j]
      abel

/-- Each nonzero bare word visits distinct positions. In particular its
physical leg labels are distinct within the insertion. -/
theorem planeBareUnit_injective_positions {k : ℕ} {w : Fin (2 * (k + 1)) → Leg}
    (h : planeBareUnit k w ≠ 0) : Function.Injective (fun i => (w i).1) := by
  classical
  have hmatch {n : ℕ} {v : Fin n → Leg} {o : Fin n → Position}
      (ho : Function.Injective o) {x : Position}
      (hz : planeBareWordKernel (fun i => x + o i) v ≠ 0) :
      Function.Injective (fun i => (v i).1) := by
    obtain ⟨σ, hσ⟩ := planeBareWordKernel_exists_perm_of_ne_zero hz
    intro i j hij
    apply σ.injective
    apply ho
    apply add_left_cancel (a := x)
    rw [hσ i, hσ j]
    exact hij
  cases k with
  | zero => exact (h rfl).elim
  | succ k =>
    cases k with
    | zero =>
      simp only [planeBareUnit, planeBare, planeBareQuarticKernel] at h
      obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
      exact hmatch (show Function.Injective plaquetteOffset by decide) ha
    | succ k =>
      simp only [planeBareUnit, planeBare, planeBareHigherKernel] at h
      obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hb)
      exact hmatch (contourOffset_injective b (k + 3)) ha

/-- Restoring a selected slot returns exactly its specified output leg. -/
theorem planeDatumLeg_external {s m : ℕ} (D : PlaneWickDatum s m)
    (w : Fin (2 * (m + 1)) → Leg) (i : Fin (2 * (m + 1))) :
    planeDatumLeg D w (D.external i) = w i := by
  classical
  have hi : D.external i ∈ Set.range D.external := Set.mem_range_self i
  rw [planeDatumLeg, dite_eq_left hi,
    D.external.injective (Classical.choose_spec hi)]

/-- Restoring an unselected slot returns the datum's original internal leg. -/
theorem planeDatumLeg_internal {s m : ℕ} (D : PlaneWickDatum s m)
    (w : Fin (2 * (m + 1)) → Leg) (i : {b // b ∉ Set.range D.external}) :
    planeDatumLeg D w i.1 = D.internal i := by
  classical
  rw [planeDatumLeg, dite_eq_right i.2]

/-- Each vertex of a nonzero top datum has a nonzero bare coefficient. -/
theorem planeBareUnit_vertex_ne_zero_of_wickTerm {s m : ℕ} {D : PlaneWickDatum s m}
    {w : Fin (2 * (m + 1)) → Leg}
    (h : planeWickTerm (planeCovariance 0 0) planeBareUnit w D ≠ 0) (i : Fin s) :
    planeBareUnit (D.degree i) (fun b => planeDatumLeg D w ⟨i, b⟩) ≠ 0 := by
  unfold planeWickTerm at h
  split at h
  · exact (h rfl).elim
  · exact left_ne_zero_of_mul
      ((Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h)) i (Finset.mem_univ i))

/-- For a single bare insertion with a rooted output word, all input
positions lie among the offsets of that same rooted contour. -/
theorem planeDatumLeg_mem_displacements_of_one {m : ℕ} {D : PlaneWickDatum 1 m}
    {w : Fin (2 * (m + 1)) → Leg} (hw : (w 0).1 = 0)
    (h : planeWickTerm (planeCovariance 0 0) planeBareUnit w D ≠ 0)
    (u : PlaneSlot D.degree) :
    (planeDatumLeg D w u).1 ∈ planeBareDisplacements (D.degree 0) := by
  have hv := planeBareUnit_vertex_ne_zero_of_wickTerm h 0
  obtain ⟨i, u⟩ := u
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have he : (D.external 0).1 = 0 := Subsingleton.elim _ _
  obtain ⟨e, heq⟩ : ∃ e : Fin (2 * (D.degree 0 + 1)), D.external 0 = ⟨0, e⟩ := by
    cases h' : D.external 0 with
    | mk a e =>
      have ha : a = (0 : Fin 1) := Subsingleton.elim _ _
      subst a
      exact ⟨e, rfl⟩
  have hroot : (planeDatumLeg D w ⟨0, e⟩).1 = 0 := by
    rw [← heq, planeDatumLeg_external, hw]
  simpa only [hroot, sub_zero] using planeBareUnit_sub_mem_displacements hv u e

end TiltedIsing.Impl.Reference.GMT17Native
