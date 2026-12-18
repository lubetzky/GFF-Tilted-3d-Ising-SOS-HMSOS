-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourAverage
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopPairColors
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopLowPfaffian
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSelectedWick
import Mathlib.Tactic

/-! # The restored color evaluation at one contour and one fast pair

At fixed locations and retained occurrences, the external color
assignment and the two fast colors are independent. The original
fast slot order fixes the sign of the resulting line displacement.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical

private noncomputable def planeTopOnePairSlots {m : ℕ} (D : PlaneWickDatum 1 m)
    (a b : PlaneSlot D.degree) (h : planeInternalSlots D = [a, b]) :
    Fin (2 * (m + 1)) ⊕ Fin 2 ≃ PlaneSlot D.degree := by
  let f : Fin 2 → PlaneSlot D.degree := ![a, b]
  have ha : a ∉ Set.range D.external :=
    (planeInternalSlots_mem D a).mp (by rw [h]; simp)
  have hb : b ∉ Set.range D.external :=
    (planeInternalSlots_mem D b).mp (by rw [h]; simp)
  have hab : a ≠ b := by
    have hh := (planeSlots_nodup D.degree).filter
      (fun j => decide (j ∉ Set.range D.external))
    change (planeInternalSlots D).Nodup at hh
    rw [h] at hh
    simpa using hh
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hab hij).elim
    · exact (hab hij.symm).elim
    · rfl
  have hfin (i : Fin 2) : f i ∉ Set.range D.external := by
    fin_cases i
    · exact ha
    · exact hb
  refine Equiv.ofBijective (Sum.elim D.external f) ⟨?_, ?_⟩
  · rintro (i | i) (j | j) hij
    · exact congrArg Sum.inl (D.external.injective hij)
    · exact (hfin j ⟨i, hij⟩).elim
    · exact (hfin i ⟨j, hij.symm⟩).elim
    · exact congrArg Sum.inr (hfinj hij)
  · intro i
    by_cases hi : i ∈ Set.range D.external
    · obtain ⟨k, rfl⟩ := hi
      exact ⟨Sum.inl k, rfl⟩
    · have hm := (planeInternalSlots_mem D i).mpr hi
      rw [h] at hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨Sum.inr 0, rfl⟩
      · obtain rfl := List.mem_singleton.mp hm
        exact ⟨Sum.inr 1, rfl⟩

/-- The one-vertex canonical term with two fast slots is its external
color sum times the physical fast line, including the shuffle sign.
The kinetic plaquette and both sextic orientations have this form. -/
theorem planeTopContourOnePair_colorSum {m : ℕ} {degree : Fin 1 → ℕ}
    (offset pos : PlaneSlot degree → Position)
    (e : Fin (2 * (m + 1)) ↪ PlaneSlot degree)
    (hpos : ∃ t : Fin 1 → Position, ∀ j, pos j = t j.1 + offset j)
    (weight : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (a b : PlaneSlot degree)
    (hfast : planeInternalSlots (⟨degree, e, fun j => (pos j.val, 0)⟩ :
      PlaneWickDatum 1 m) = [a, b]) :
    let D : PlaneWickDatum 1 m := ⟨degree, e, fun j => (pos j.val, 0)⟩
    (∑ c : PlaneSlot degree → Fin 4,
      planeTopContourTerm (planeCovariance 0 0) offset weight (fun _ => 1)
        (⟨fun j => (pos j, c j), e⟩ : PlaneTopContourDatum degree m)) =
    planeExternalSign D *
      (∑ color : Fin (2 * (m + 1)) → Fin 4,
        weight (fun i => (pos (e i), color i)) *
          ∏ i, constantSiteVector (pos (e i)) (color i)) *
      planeTopPhysicalLine (pos a - pos b) := by
  intro D
  let E := planeTopOnePairSlots D a b hfast
  have hE (i : Fin (2 * (m + 1))) : E (Sum.inl i) = e i := rfl
  have hEa : E (Sum.inr 0) = a := rfl
  have hEb : E (Sum.inr 1) = b := rfl
  have hcolor := planeTopSinglePair_fullColorSum E pos
    (fun c => weight (fun i => (pos (e i), c i)))
  simp only [hE, hEa, hEb] at hcolor
  rw [mul_assoc, ← hcolor, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  let q : PlaneTopContourDatum degree m := ⟨fun j => (pos j, c j), e⟩
  have hf : planeInternalSlots (planeTopContourWick q) = [a, b] := hfast
  have hk := planeConnectedPfaffian_one_eq_pair (planeCovariance 0 0)
    (planeTopContourWick q) (planeTopContourOutput q) a b hf
  rw [show (⟨fun j => (pos j, c j), e⟩ : PlaneTopContourDatum degree m) = q from rfl]
  simp only [planeTopContourTerm, show ∀ i : PlaneSlot degree,
    Equiv.sigmaCongrRight (fun _ => 1) i = i from fun _ => rfl,
    show (∃ anchor : Fin 1 → Position, ∀ j, (q.1 j).1 = anchor j.1 + offset j) from hpos,
    ite_true, map_one, Units.val_one, Int.cast_one, Finset.prod_const_one, one_mul]
  rw [hk, planeTopContourWick_restore]
  have hsign : planeExternalSign (planeTopContourWick q) = planeExternalSign D := rfl
  rw [hsign]
  change weight (fun i => (pos (e i), c (e i))) *
    (planeExternalSign D * planeCovariance 0 0 (pos a, c a) (pos b, c b)) *
      (∏ j, constantSiteVector (pos j) (c j)) = _
  ring

end TiltedIsing.Impl.Reference.GMT17Native
