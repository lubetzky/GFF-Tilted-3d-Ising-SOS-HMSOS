-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopCanonicalCoordinates
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopFlatSlots
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopLowPfaffian
import Mathlib.Tactic

/-! # Restoring the colors of the connected two-plaquette term -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- Sum the color of each slot, after resolving the four fast
occurrences into the three signed Pfaffian pairings. -/
theorem planeTopContourTwoPairs_colorSum {m : ℕ} {degree : Fin 2 → ℕ}
    (offset pos : PlaneSlot degree → Position)
    (e : Fin (2 * (m + 1)) ↪ PlaneSlot degree)
    (hpos : ∃ t : Fin 2 → Position, ∀ j, pos j = t j.1 + offset j)
    (weight : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (a b c d : PlaneSlot degree)
    (hfast : planeInternalSlots (⟨degree, e, fun j => (pos j.val, 0)⟩ :
      PlaneWickDatum 2 m) = [a, b, c, d]) :
    let D : PlaneWickDatum 2 m := ⟨degree, e, fun j => (pos j.val, 0)⟩
    let P (i j k l : PlaneSlot degree) :=
      if i.1 = j.1 ∧ k.1 = l.1 then 0 else
        planeTopPhysicalLine (pos i - pos j) * planeTopPhysicalLine (pos k - pos l)
    (∑ color : PlaneSlot degree → Fin 4,
      planeTopContourTerm (planeCovariance 0 0) offset weight (fun _ => 1)
        (⟨fun j => (pos j, color j), e⟩ : PlaneTopContourDatum degree m)) =
    planeExternalSign D *
      (∑ color : Fin (2 * (m + 1)) → Fin 4,
        weight (fun i => (pos (e i), color i)) *
          ∏ i, constantSiteVector (pos (e i)) (color i)) *
      (P a b c d - P a c b d + P a d b c) := by
  classical
  intro D P
  let T := planeTopSplitSlots D (by change (planeInternalSlots D).length = 4; rw [hfast]; rfl)
  let l : Fin 4 → PlaneSlot degree := ![a, b, c, d]
  have hT (j : Fin (2 * (m + 1))) : T (.inl j) = e j :=
    planeTopSplitSlots_inl D _ j
  have hl (j : Fin 4) : T (.inr j) = l j := by
    rw [show T (.inr j) = (planeInternalSlots D).get (Fin.cast _ j) from
      planeTopSplitSlots_inr D _ j]
    rw [List.get_eq_getElem]
    simp only [Fin.val_cast]
    have hD : planeInternalSlots D = [a, b, c, d] := hfast
    simp only [hD]
    fin_cases j <;> rfl
  let Q (color : PlaneSlot degree → Fin 4) (i j k l : PlaneSlot degree) :=
    if i.1 = j.1 ∧ k.1 = l.1 then 0 else
      weight (fun r => (pos (e r), color (e r))) *
        (∏ r, constantSiteVector (pos r) (color r)) *
        (planeCovariance 0 0 (pos i, color i) (pos j, color j) *
          planeCovariance 0 0 (pos k, color k) (pos l, color l))
  let W := ∑ color : Fin (2 * (m + 1)) → Fin 4,
    weight (fun i => (pos (e i), color i)) *
      ∏ i, constantSiteVector (pos (e i)) (color i)
  have hQ (σ : Equiv.Perm (Fin 4)) :
      (∑ color, Q color (l (σ 0)) (l (σ 1)) (l (σ 2)) (l (σ 3))) =
      W * P (l (σ 0)) (l (σ 1)) (l (σ 2)) (l (σ 3)) := by
    by_cases h : (l (σ 0)).1 = (l (σ 1)).1 ∧ (l (σ 2)).1 = (l (σ 3)).1
    · simp only [Q, P, ite_eq_left h, Finset.sum_const_zero, mul_zero]
    · simp only [Q, P, ite_eq_right h]
      have hs (j : Fin (2 * (m + 1))) :
          ((Equiv.sumCongr (Equiv.refl _) σ).trans T) (.inl j) = e j := hT j
      have ht (j : Fin 4) :
          ((Equiv.sumCongr (Equiv.refl _) σ).trans T) (.inr j) = l (σ j) := hl (σ j)
      have hf := planeTopDoublePair_fullColorSum ((Equiv.sumCongr (Equiv.refl _) σ).trans T)
        pos (fun color => weight (fun i => (pos (e i), color i)))
      dsimp only at hf
      simp only [ht, hs] at hf
      exact hf
  have h1 : (∑ color, Q color a b c d) = W * P a b c d :=
    hQ (Equiv.refl _)
  have h2 : (∑ color, Q color a c b d) = W * P a c b d :=
    hQ (Equiv.swap 1 2)
  have h3 : (∑ color, Q color a d b c) = W * P a d b c :=
    hQ ((Equiv.swap 1 3).trans (Equiv.swap 1 2))
  calc
    _ = ∑ color, planeExternalSign D *
        (Q color a b c d - Q color a c b d + Q color a d b c) := by
      apply Finset.sum_congr rfl
      intro color _
      let q : PlaneTopContourDatum degree m := ⟨fun j => (pos j, color j), e⟩
      have hf : planeInternalSlots (planeTopContourWick q) = [a, b, c, d] := hfast
      have hk := planeConnectedPfaffian_two_eq_crossPairings (planeCovariance 0 0)
        (planeTopContourWick q) (planeTopContourOutput q) a b c d hf
      simp only [planeTopContourWick_restore] at hk
      simp only [planeTopContourTerm, show ∀ j : PlaneSlot degree,
        Equiv.sigmaCongrRight (fun _ => 1) j = j from fun _ => rfl,
        map_one, Units.val_one, Int.cast_one, Finset.prod_const_one, one_mul]
      rw [ite_eq_left hpos]
      change weight (planeTopContourOutput q) *
        (planeExternalSign D * planeConnectedPfaffian (planeCovariance 0 0)
          (planeTopContourWick q) (planeTopContourOutput q)) * _ = _
      rw [hk]
      change weight (fun i => (pos (e i), color (e i))) * _ * _ = _
      dsimp only [Q, q]
      split_ifs <;> ring
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3]
      change _ = planeExternalSign D * W * _
      ring

end TiltedIsing.Impl.Reference.GMT17Native
