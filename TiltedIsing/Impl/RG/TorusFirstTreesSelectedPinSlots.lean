-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalPatchSupport
import Mathlib.Tactic

/-! # A fixed pin profile counted on the original torus supports -/

public section
namespace TiltedIsing.Impl.RG

open Classical Lozenge

/-- Every selected occurrence can contribute to a pin only once per
Gaussian colour at its support site. This pays the marking sum by
twice the original support marking (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_selectedPin_sum_le
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (Γ : AddSubgroup HexCoord) (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (support : V → Finset (QuotientHexVertex Γ))
    (hs : ∀ v, (firstTreePatchSupport (S v)).image
      (quotientHex Γ ∘ firstTreePatchVertexEquiv.symm) = support v)
    (hchart : ∀ v, Set.InjOn (quotientHex Γ ∘ firstTreePatchVertexEquiv.symm)
      (firstTreePatchSupport (S v) : Set HexVertex))
    (f : QuotientHexVertex Γ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ j, f (torusFirstTreesSelectedSite Γ S
      (firstTreeInputSlotLabel (firstTreePatchWord n) j))) ≤
      2 * ∑ v, ∑ x ∈ support v, f x := by
  classical
  let A := TorusFirstTreesSupportSlot support
  let labels := firstTreeInputSlotLabel (firstTreePatchWord n)
  let owner := (firstTreeInputWordFamily (firstTreePatchWord n)).owner
  let position j := torusFirstTreesSelectedSite Γ S (labels j)
  let slot j : A := ⟨owner j, position j, torusFirstTrees_selectedSite_mem Γ S support hs j⟩
  let e j := (slot j, (labels j).2)
  have he : Function.Injective e := by
    intro i j h
    have hcolour : (labels i).2 = (labels j).2 := congrArg (fun z : A × Bool => z.2) h
    have hslot : slot i = slot j := congrArg (fun z : A × Bool => z.1) h
    have howner : owner i = owner j := congrArg (fun z : A => z.1) hslot
    have hpos : position i = position j := congrArg (fun a : A => a.2.val) hslot
    exact torusFirstTrees_selectedSite_injOn Γ S hchart (labels i).2 rfl hcolour.symm (Prod.ext howner hpos)
  let g (s : A × Bool) := f s.1.2.val
  calc
    _ = ∑ j, g (e j) := rfl
    _ ≤ ∑ z : A × Bool, g z := by
      rw [← Finset.sum_image (fun i _ j _ h => he h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => hf _)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [g, Fintype.sum_bool, ← two_mul, ← Finset.mul_sum]
      rw [Fintype.sum_sigma]
      apply congrArg (fun x : ℝ => 2*x)
      apply Finset.sum_congr rfl
      intro v _
      exact (support v).sum_coe_sort f

end TiltedIsing.Impl.RG
