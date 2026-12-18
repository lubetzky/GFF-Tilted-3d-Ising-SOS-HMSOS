-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkGlobalOutput
import Mathlib.Tactic

/-! # A planar window covers quotient outputs of bounded rooted length -/

public section
open Classical Filter
open scoped Topology

namespace TiltedIsing.Impl.RG
open Lozenge

/-- The physical subcarrier of the planar four-slot occurrence set. -/
@[expose] def torusFirstTreesBulkOccurrence (v : HexVertex) : FieldOccurrence :=
  (if v.2 then 1 else 0, -torusFirstStepModeCoordinates v.1)

theorem torusFirstTrees_bulkOccurrence_physical (v : HexVertex) :
    (torusFirstTreesBulkOccurrence v).1 = 0 ∨ (torusFirstTreesBulkOccurrence v).1 = 1 := by
  rcases v with ⟨x,b⟩
  cases b <;> simp [torusFirstTreesBulkOccurrence]

theorem torusFirstTrees_bulkField_occurrence (v : HexVertex) :
    torusFirstTreesBulkField (torusFirstTreesBulkOccurrence v) = v := by
  rcases v with ⟨x,b⟩
  cases b <;> simp [torusFirstTreesBulkField,torusFirstTreesBulkOccurrence]

private theorem abs_component_le_momentumNorm (x y : ℝ) :
    |x| ≤ momentumNorm (x,y) := by
  apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2
  rw [sq_abs]
  nlinarith [sq_nonneg y]

/-- A single planar window contains every quotient output of bounded
rooted length, for each torus and each twist. The full quotient output
needs only to contain the projected root. -/
theorem torusFirstTrees_bulkOutputBall
    (sites : ℕ ≃ HexCoord) (root : HexVertex) (L : ℝ) (hL : 0 ≤ L) :
    ∃ d : ℕ, torusFirstTreesBulkOccurrence root ∈ firstTreeWindowSupport sites d ∧
      ∀ (Γ : AddSubgroup HexCoord) (S : Finset (QuotientHexVertex Γ)),
        quotientHex Γ root ∈ S →
        torusFirstTreesQuotientTreeLength Γ Prod.fst S < L →
        S ⊆ (firstTreeWindowSupport sites d).image (quotientHex Γ ∘ torusFirstTreesBulkField) := by
  let B : ℤ := ⌈4*L^2⌉
  let grid : Finset HexVertex :=
    (((Finset.Icc (root.1.1-B) (root.1.1+B)).product
      (Finset.Icc (root.1.2-B) (root.1.2+B))).product Finset.univ)
  let W := grid.image torusFirstTreesBulkOccurrence
  have hgrid (v : HexVertex)
      (hv : momentumNorm ((v.1-root.1).1,(v.1-root.1).2) ≤ 4*L^2) : v ∈ grid := by
    change momentumNorm
      (((v.1.1-root.1.1 : ℤ) : ℝ), ((v.1.2-root.1.2 : ℤ) : ℝ)) ≤ 4*L^2 at hv
    have hh : 4*L^2 ≤ (B : ℝ) := Int.le_ceil _
    have hx := (abs_le.mp ((abs_component_le_momentumNorm
      ((v.1.1-root.1.1 : ℤ) : ℝ) ((v.1.2-root.1.2 : ℤ) : ℝ)).trans (hv.trans hh)))
    have hy := (abs_le.mp ((abs_component_le_momentumNorm
      ((v.1.2-root.1.2 : ℤ) : ℝ) ((v.1.1-root.1.1 : ℤ) : ℝ)).trans
      (show momentumNorm ((v.1.2-root.1.2 : ℤ),(v.1.1-root.1.1 : ℤ)) ≤ (B : ℝ) by
        simpa only [momentumNorm,add_comm] using hv.trans hh)))
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,
      Finset.mem_Icc.mpr ⟨?_,?_⟩⟩,Finset.mem_univ _⟩
    · exact_mod_cast (show (root.1.1 : ℝ)-B ≤ v.1.1 by push_cast at hx; linarith [hx.1])
    · exact_mod_cast (show (v.1.1 : ℝ) ≤ root.1.1+B by push_cast at hx; linarith [hx.2])
    · exact_mod_cast (show (root.1.2 : ℝ)-B ≤ v.1.2 by push_cast at hy; linarith [hy.1])
    · exact_mod_cast (show (v.1.2 : ℝ) ≤ root.1.2+B by push_cast at hy; linarith [hy.2])
  have hw : FirstTreePhysicalSupport W := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    exact torusFirstTrees_bulkOccurrence_physical v
  let d := firstTreeSupportWindowSize sites W
  have hW := firstTreePhysicalSupport_subset_window sites W hw
  refine ⟨d,hW (Finset.mem_image_of_mem _ (hgrid root (by simp [momentumNorm]; positivity))),?_⟩
  intro Γ S hroot hS x hx
  obtain ⟨v,hv,hvlen⟩ := torusFirstTrees_fullFootprint_in_projected_ball Γ S root hroot L hL hS.le x hx
  refine Finset.mem_image.mpr ⟨torusFirstTreesBulkOccurrence v,
    hW (Finset.mem_image_of_mem _ (hgrid v hvlen)),?_⟩
  simpa only [Function.comp_apply,torusFirstTrees_bulkField_occurrence] using hv

end TiltedIsing.Impl.RG
