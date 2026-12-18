-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstNodePattern
public import TiltedIsing.Impl.Combinatorics.ConnectedSets
import Mathlib.Tactic

/-! # Finite rooted pattern fibres

Infrastructure for Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]. The `ncard` bounds in the admissible
family give genuine cardinal bounds because rooted fixed-size pattern
families are finite. This is proved from honeycomb local finiteness,
connected supports, and the actual finite edge carrier.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Combinatorics

theorem firstNodePatternEdges_injective : Function.Injective rgPlanarPatternEdges := by
  intro P Q h
  apply Subtype.ext
  apply Subtype.ext
  have hP : (rgPlanarPatternEdges P : Set _) = P.1.1 := by
    exact P.2.1.coe_toFinset
  have hQ : (rgPlanarPatternEdges Q : Set _) = Q.1.1 := by
    exact Q.2.1.coe_toFinset
  exact hP.symm.trans ((congrArg
    (fun s : Finset (HexVertex × HexVertex) => (s : Set (HexVertex × HexVertex))) h).trans hQ)

/-- Every family of rooted planar patterns of fixed size is finite,
independently of its coefficient-family predicate. -/
theorem firstPlanarRootedPatterns_finite (root : HexVertex) (m : ℕ)
    (family : RGPlanarPattern → Prop) :
    (rgPlanarRootedPatterns root m family).Finite := by
  classical
  let supports := rootedConnectedVertexSets honeycomb root (2*m)
  have hsupports : supports.Finite := rootedConnectedVertexSets_finite honeycomb root (2*m)
  let U := hsupports.toFinset.biUnion (fun s => s)
  have hsubset (P : RGPlanarPattern) (hP : P ∈ rgPlanarRootedPatterns root m family) :
      rgPlanarPatternEdges P ⊆ U.product U := by
    have hs : rgPlanarPatternSupportFinset P ∈ supports := by
      refine ⟨?_,?_,?_⟩
      · rw [rgPlanarPatternSupportFinset_card, hP.1]
      · change root ∈ (rgPlanarPatternSupportFinset P : Set _)
        rw [rgPlanarPatternSupportFinset_coe]
        exact hP.2.2
      · rw [rgPlanarPatternSupportFinset_coe]
        exact P.2.2.2
    have hPU : rgPlanarPatternSupportFinset P ⊆ U := by
      intro v hv
      exact Finset.mem_biUnion.mpr ⟨_,hsupports.mem_toFinset.mpr hs,hv⟩
    intro e he
    apply Finset.mem_product.mpr
    constructor
    · exact hPU (Finset.mem_biUnion.mpr ⟨e,he,by simp⟩)
    · exact hPU (Finset.mem_biUnion.mpr ⟨e,he,by simp⟩)
  apply Set.Finite.of_finite_image (f := rgPlanarPatternEdges) _ firstNodePatternEdges_injective.injOn
  apply (U.product U).powerset.finite_toSet.subset
  rintro _ ⟨P,hP,rfl⟩
  exact Finset.mem_powerset.mpr (hsubset P hP)

end TiltedIsing.Impl.RG
