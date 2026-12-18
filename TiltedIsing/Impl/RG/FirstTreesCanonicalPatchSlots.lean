-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCanonicalInputGeometry
public import TiltedIsing.Impl.RG.FirstTreesPatchWords
import Mathlib.Tactic

/-! # Actual selected-patch slots on the original canonical input graph

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Each transformed row or column is placed at its
actual anchor in the original input support. Two occurrences may have
the same anchor, but their Gaussian colors distinguish them.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Place every original transformed occurrence in its own input's
original honeycomb support, before reflecting Fourier coordinates. -/
noncomputable def firstTreePatchPlanarSlot
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (P : V → RGPlanarPattern) (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hs : ∀ v, firstTreePatchSupport (S v) =
      (rgPlanarPatternSupportFinset (P v)).image firstTreePatchVertexEquiv)
    (j : Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n)))) :
    FirstTreePlanarSupportSlot (fun v => rgPlanarPatternSupportFinset (P v)) := by
  let i := (firstTreeInputWordFamily (firstTreePatchWord n)).owner j
  let x := firstTreePatchLabelPosition S (firstTreeInputSlotLabel (firstTreePatchWord n) j)
  have hx : x ∈ (rgPlanarPatternSupportFinset (P i)).image firstTreePatchVertexEquiv := by
    rw [← hs i]
    exact firstTreePatchSlotPosition_mem S j
  refine ⟨i,firstTreePatchVertexEquiv.symm x,?_⟩
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
  simpa only [← he,Equiv.symm_apply_apply] using hy

/-- The canonical slot preserves the original input label. -/
theorem firstTreePatchPlanarSlot_owner
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (P : V → RGPlanarPattern) (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hs : ∀ v, firstTreePatchSupport (S v) =
      (rgPlanarPatternSupportFinset (P v)).image firstTreePatchVertexEquiv)
    (j : Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n)))) :
    (firstTreePatchPlanarSlot P S hs j).1 =
      (firstTreeInputWordFamily (firstTreePatchWord n)).owner j := rfl

/-- Its spatial coordinate is exactly the coordinate of the true
transformed field, including exceptional columns at white anchors. -/
theorem firstTreePatchPlanarSlot_position
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (P : V → RGPlanarPattern) (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hs : ∀ v, firstTreePatchSupport (S v) =
      (rgPlanarPatternSupportFinset (P v)).image firstTreePatchVertexEquiv)
    (j : Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n)))) :
    (firstTreePlanarOccurrence (firstTreePatchPlanarSlot P S hs j).2.val).2 =
      (firstTreePatchLabelPosition S (firstTreeInputSlotLabel (firstTreePatchWord n) j)).1 := by
  change (firstTreePatchVertexEquiv
    (firstTreePatchVertexEquiv.symm _)).1 = _
  rw [Equiv.apply_symm_apply]

/-- At most two original field occurrences attach to one physical
input vertex. Keeping Gaussian color makes this an actual injection. -/
theorem firstTreePatchPlanarSlot_coloured_injective
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (P : V → RGPlanarPattern) (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hs : ∀ v, firstTreePatchSupport (S v) =
      (rgPlanarPatternSupportFinset (P v)).image firstTreePatchVertexEquiv) :
    Function.Injective (fun j => (firstTreePatchPlanarSlot P S hs j,
      (firstTreeInputSlotLabel (firstTreePatchWord n) j).2)) := by
  intro j k he
  have hc := congrArg Prod.snd he
  have hp := congrArg (fun z => (z.1.1,
    firstTreePatchVertexEquiv z.1.2.val)) he
  change ((firstTreeInputWordFamily (firstTreePatchWord n)).owner j,
      firstTreePatchVertexEquiv (firstTreePatchVertexEquiv.symm _)) =
    ((firstTreeInputWordFamily (firstTreePatchWord n)).owner k,
      firstTreePatchVertexEquiv (firstTreePatchVertexEquiv.symm _)) at hp
  simp only [Equiv.apply_symm_apply] at hp
  cases h : (firstTreeInputSlotLabel (firstTreePatchWord n) j).2
  · exact firstTreePatchSlotPosition_injOn S false h (hc.symm.trans h) hp
  · exact firstTreePatchSlotPosition_injOn S true h (hc.symm.trans h) hp

/-- Replace all original occurrence markings by support markings,
paying only the two Gaussian colors, uniformly in the number of inputs. -/
theorem firstTreePatchPlanarSlot_sum_le
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (P : V → RGPlanarPattern) (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hs : ∀ v, firstTreePatchSupport (S v) =
      (rgPlanarPatternSupportFinset (P v)).image firstTreePatchVertexEquiv)
    (f : HexVertex → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ j, f (firstTreePatchLabelPosition S
      (firstTreeInputSlotLabel (firstTreePatchWord n) j))) ≤
      2*∑ v, ∑ x ∈ (rgPlanarPatternSupportFinset (P v)).image firstTreePatchVertexEquiv,
        f x := by
  let A := FirstTreePlanarSupportSlot (fun v => rgPlanarPatternSupportFinset (P v))
  let g := fun z : A × Bool => f (firstTreePatchVertexEquiv z.1.2.val)
  let e := fun j => (firstTreePatchPlanarSlot P S hs j,
    (firstTreeInputSlotLabel (firstTreePatchWord n) j).2)
  have he := firstTreePatchPlanarSlot_coloured_injective P S hs
  have hsum : (∑ j, g (e j)) ≤ ∑ z : A × Bool, g z := by
    rw [← Finset.sum_image (fun i _ j _ h => he h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun z _ _ => hf _)
  have hid (j) : g (e j) = f (firstTreePatchLabelPosition S
      (firstTreeInputSlotLabel (firstTreePatchWord n) j)) := by
    change f (firstTreePatchVertexEquiv (firstTreePatchVertexEquiv.symm _)) = _
    rw [Equiv.apply_symm_apply]
  simp_rw [hid] at hsum
  apply hsum.trans_eq
  rw [Fintype.sum_prod_type]
  simp only [g,Fintype.sum_bool,two_mul,← Finset.sum_add_distrib]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.sum_image (fun x _ y _ h => firstTreePatchVertexEquiv.injective h)]
  exact (rgPlanarPatternSupportFinset (P v)).sum_coe_sort
    (fun x => f (firstTreePatchVertexEquiv x)+f (firstTreePatchVertexEquiv x))

end TiltedIsing.Impl.RG
