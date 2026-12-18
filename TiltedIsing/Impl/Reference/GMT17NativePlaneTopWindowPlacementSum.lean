-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowAverage
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareSupport
import Mathlib.Tactic

/-! # Canonical clipped contour terms on a finite placement family -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical

/-- Each contour placement has its own allowed start and all of the
original Majorana colors and retained occurrences. -/
abbrev TopBoxContourPlacement {s : ℕ} (degree : Fin s → ℕ) (N m : ℕ) :=
  (Fin s → ↥(topReadoutBox N)) ×
    ((PlaneSlot degree → Fin 4) × (Fin (2 * (m + 1)) ↪ PlaneSlot degree))

/-- Recover the complete physical word from fixed offsets, the
contour starts, and the color choices. -/
def TopBoxContourPlacement.word {s N m : ℕ} {degree : Fin s → ℕ}
    (offset : PlaneSlot degree → Position) (u : TopBoxContourPlacement degree N m) :
    PlaneTopContourDatum degree m :=
  ⟨fun b => ((u.1 b.1).val + offset b, u.2.1 b), u.2.2⟩

private theorem topBoxContourPlacement_word_injective {s N m : ℕ} {degree : Fin s → ℕ}
    (offset : PlaneSlot degree → Position) :
    Function.Injective (TopBoxContourPlacement.word (N := N) (m := m) offset) := by
  intro u v h
  have hword (b : PlaneSlot degree) :
      ((u.1 b.1).val + offset b, u.2.1 b) = ((v.1 b.1).val + offset b, v.2.1 b) :=
    congrFun (congrArg Prod.fst h) b
  refine Prod.ext ?_ (Prod.ext ?_ (congrArg (fun q : PlaneTopContourDatum degree m => q.2) h))
  · funext i
    apply Subtype.ext
    exact add_right_cancel (congrArg Prod.fst (hword ⟨i, 0⟩))
  · funext b
    exact congrArg Prod.snd (hword b)

/-- The canonical-order term of the masked determinant average sums
over precisely the boxed translations, all colors, and all retained
embeddings. There is no additional multiplicity. -/
theorem planeTopClippedCanonicalContour_eq_boxPlacement {s m N : ℕ}
    {degree : Fin (s + 1) → ℕ} (C : Leg → Leg → ℂ)
    (offset : PlaneSlot degree → Position) (hstart : ∀ i, offset ⟨i, 0⟩ = 0)
    (weight : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (hroot : ∀ w, (w 0).1 ≠ 0 → weight w = 0) {d : ℝ} (hd : d ≤ N) :
    (∑' q : PlaneTopContourDatum degree m, if planeTopContourDiameter q < d then
        planeTopContourTerm C offset weight (fun _ => 1) q else 0) =
      ∑ u : TopBoxContourPlacement degree N m,
        if planeTopContourDiameter (u.word offset) < d then
          planeTopContourTerm C offset weight (fun _ => 1) (u.word offset) else 0 := by
  let F (q : PlaneTopContourDatum degree m) := if planeTopContourDiameter q < d
    then planeTopContourTerm C offset weight (fun _ => 1) q else 0
  let g := TopBoxContourPlacement.word (N := N) (m := m) offset
  change (∑' q, F q) = ∑ u, F (g u)
  rw [← Finset.sum_image (f := F) (g := g) (topBoxContourPlacement_word_injective offset).injOn]
  apply tsum_eq_sum
  intro q hout
  by_contra hn
  have hc : planeTopContourDiameter q < d := by
    by_contra hh
    exact hn (ite_eq_right hh)
  have hr : (planeTopContourOutput q 0).1 = 0 := by
    by_contra hh
    simp [F, hc, planeTopContourTerm, hroot _ hh] at hn
  have ha : ∃ x : Fin (s + 1) → Position, ∀ b, (q.1 b).1 = x b.1 + offset b := by
    by_contra hh
    simp [F, hc, planeTopContourTerm, hh] at hn
  obtain ⟨x, hx⟩ := ha
  have he : planeTopInputDiameter (planeTopContourWick q) (planeTopContourOutput q) =
      planeTopContourDiameter q := by
    simp only [planeTopInputDiameter, planeTopContourWick_restore, planeTopContourDiameter]
  have hb (i : Fin (s + 1)) : x i ∈ topReadoutBox N := by
    have h := planeTopInput_mem_box (planeTopContourWick q) (planeTopContourOutput q) 0 hr hd
      (he.symm ▸ hc) ⟨i,0⟩
    rw [planeTopContourWick_restore, hx, hstart, add_zero] at h
    exact h
  let u : TopBoxContourPlacement degree N m := (fun i => ⟨x i, hb i⟩, (fun b => (q.1 b).2, q.2))
  have hu : g u = q :=
    Prod.ext (funext fun b => Prod.ext (hx b).symm rfl) rfl
  exact hout (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩)

end TiltedIsing.Impl.Reference.GMT17Native
