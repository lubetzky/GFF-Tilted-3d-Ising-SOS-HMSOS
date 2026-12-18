-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfacePrimitiveGroupTailUniform
import TiltedIsing.Impl.Interface.InterfaceGroupSixClassRootedPattern
import TiltedIsing.Impl.Sos.ConditionalLocalityWitnessBudget
import Mathlib.Tactic

/-! # The rooted witness of an actual fat interface group -/

public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical

/--
`interfacePrimitiveFatWitness : InterfacePrimitiveFatWitnessStatement`.
The contract quantifies over the perturbation, then sufficiently large inverse
temperatures and volumes. The group is an actual enlarged group of a complete
history and fails the high-cost mass test at the interface budget. Every
triangle in its footprint roots a member of the six-class family occupying
the same reference, of size equal to the enlarged pattern's cardinality.
-/
theorem interfacePrimitiveFatWitness : InterfacePrimitiveFatWitnessStatement := by
  intro C₀ U
  obtain ⟨β₀, hfamily⟩ := interfaceGenuine_mem_sixClassFamily U
  obtain ⟨-, hc, -⟩ := interfaceCover_spec
  refine ⟨β₀, fun β hβ => ?_⟩
  refine ⟨max 7 ⌈3 * historyRadius β / interfaceCoverc⌉₊, ?_⟩
  intro n Θ₁ Θ₂ hn M X G hG hfat x s
  dsimp only
  intro hx hs
  have hthird := flatTorusSystole_ge_third n Θ₁ Θ₂
  have hn₇ : (7 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_left 7 ⌈3 * historyRadius β / interfaceCoverc⌉₊).trans hn
  have hsystole : 2 < flatTorusSystole n Θ₁ Θ₂ := by linarith
  have hceil : 3 * historyRadius β / interfaceCoverc ≤
      (⌈3 * historyRadius β / interfaceCoverc⌉₊ : ℝ) := Nat.le_ceil _
  have hnceil : (⌈3 * historyRadius β / interfaceCoverc⌉₊ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_right 7 ⌈3 * historyRadius β / interfaceCoverc⌉₊).trans hn
  have hr : historyRadius β ≤ interfaceCoverc * ((n : ℝ) / 3) := by
    have h := (div_le_iff₀ hc).mp (hceil.trans hnceil)
    linarith
  have hR := hr.trans (mul_le_mul_of_nonneg_left hthird hc.le)
  let φ := interfaceReferenceSurface M
  let hφ := sosPhysicalImageReference_monotone M
  let P := mixedFamilyPattern (interfaceWitnessEnlargement U β M) G
  have href : (P : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 :=
    fun _ hq => interfaceGroupPattern_mem_reference
      (interfaceWitnessEnlargement_props U β M) G (Finset.mem_coe.mp hq)
  have hmem := hfamily β hβ M hR hsystole G ⟨X, hG⟩ hfat
  obtain ⟨hψ, Mh, hMh⟩ := interface_reference_matching M
  have hsub := faceSetTiles_subset_tiling (φ := φ) (hφ := hφ) P
  refine ⟨periodicTilePattern n Θ₁ Θ₂ (faceSetTiles φ hφ P), hmem, ?_, ?_,
    sosReferencePattern_subset_edges φ hφ _ hsub⟩
  · have hroot : x ∈ TorusPatterns.lozengePatternSupport
        (periodicTilePattern n Θ₁ Θ₂ (faceSetTiles φ hφ P)) := by
      rwa [periodicTilePattern_support, periodicPatternSupport_faceSetTiles href]
    simpa only [TorusPatterns.lozengePatternSupport, Finset.mem_biUnion, Sym2.mem_toFinset] using hroot
  · rw [periodicTilePattern_card n Θ₁ Θ₂ _ hψ Mh hMh _ hsub, faceSetTiles_card href]
    exact hs

/-- The actual primitive-component tail, conditional on the interacting
witness estimate for the concrete six-class image-law family. -/
theorem interfaceActualPrimitiveGroupTail_of_interactingWitnessTail
    (hRG : ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀),
      InterfaceInteractingWitnessTailStatement (interfaceSixClassFamily U)) :
    InterfaceActualPrimitiveGroupTailStatement :=
  interfaceActualPrimitiveGroupTail_of_fatWitness_and_interactingWitnessTail
    interfacePrimitiveFatWitness hRG

end TiltedIsing.Impl.Transfer
end
