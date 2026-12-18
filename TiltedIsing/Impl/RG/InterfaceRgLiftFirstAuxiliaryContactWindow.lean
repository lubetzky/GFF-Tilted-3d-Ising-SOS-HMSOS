-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryTiles
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorEnlargedGroups

/-! # Reading common torus tile windows in the actual revised contact gas -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge
open scoped Classical

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
local notation "S₀" => U.sectorEquiv s
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)

noncomputable section

/-- Every actual reference tile set has a unique contact-face window with
that tile code. It contains the revised pattern exactly when the tiles
contain the revised pattern's code. -/
theorem auxiliaryLiftFirstGas_contactWindow_of_tiles
    (t : ℝ) (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (W : Finset (PeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂))
    (hW : W ⊆ canonicalMatchingTiles (S₀).matching) :
    ∃! V : Finset (U.family.Plaquette (some s)),
      V ⊆ Ref ∧ (V.subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s) = W ∧
        ((auxiliaryLiftFirstNormalizedGasData U s t).pattern g ⊆ V ↔
          auxiliaryLiftFirstGasPatternTiles U s t g ⊆ W) := by
  let code := auxiliaryContactReferenceTile U s
  let Q := (Ref).attach.filter (fun q => code q ∈ W)
  let val : ↥Ref ↪ U.family.Plaquette (some s) := Function.Embedding.subtype (· ∈ Ref)
  let V := Q.map val
  have hsub (q : ↥Ref) : q ∈ Q ↔ code q ∈ W := by simp [Q]
  have hV (q : ↥Ref) : q.val ∈ V ↔ code q ∈ W := by
    rw [show V = Q.map val from rfl, Finset.mem_map]
    exact ⟨fun ⟨z, hz, he⟩ => (Subtype.ext he : z = q) ▸ (hsub z).mp hz,
      fun hz => ⟨q, (hsub q).mpr hz, rfl⟩⟩
  have hRef : V ⊆ Ref := by
    intro q hq
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hq
    exact z.property
  have hcode : (V.subtype (· ∈ Ref)).map code = W := by
    ext tile
    constructor
    · rintro ht
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp ht
      exact (hV q).mp (Finset.mem_subtype.mp hq)
    · intro ht
      obtain ⟨q, rfl⟩ := auxiliaryContactReferenceTile_surjOn U s tile (hW ht)
      exact Finset.mem_map_of_mem code (Finset.mem_subtype.mpr ((hV q).mpr ht))
  refine ⟨V, ⟨hRef, hcode, ?_⟩, ?_⟩
  · constructor
    · intro h tile ht
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp ht
      exact (hV q).mp (h (Finset.mem_subtype.mp hq))
    · intro h q hq
      let z : ↥Ref := ⟨q, auxiliaryLiftFirstNormalizedGas_pattern_subset U s t g hq⟩
      exact (hV z).mpr (h (Finset.mem_map_of_mem code (Finset.mem_subtype.mpr hq)))
  · intro D ⟨hD, hDC, _⟩
    ext q
    constructor
    · intro hq
      let z : ↥Ref := ⟨q, hD hq⟩
      apply (hV z).mpr
      rw [← hDC]
      exact Finset.mem_map_of_mem code (Finset.mem_subtype.mpr hq)
    · intro hq
      let z : ↥Ref := ⟨q, hRef hq⟩
      have hz := (hV z).mp hq
      rw [← hDC] at hz
      obtain ⟨w, hw, he⟩ := Finset.mem_map.mp hz
      rw [show q = w.val from congrArg Subtype.val (code.injective he).symm]
      exact Finset.mem_subtype.mp hw

/-- The full revised reference window, read in contact-face coordinates,
contains every actual term. -/
theorem auxiliaryLiftFirstGas_contactWindow_full (t : ℝ)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config) :
    (auxiliaryLiftFirstNormalizedGasData U s t).pattern g ⊆ Ref ∧
      ((Ref).subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s) =
        canonicalMatchingTiles (S₀).matching := by
  obtain ⟨V, ⟨hV, hcode, _⟩, _⟩ :=
    auxiliaryLiftFirstGas_contactWindow_of_tiles U s t g (canonicalMatchingTiles (S₀).matching)
      (Finset.Subset.refl _)
  have h : Ref ⊆ V := by
    intro q hq
    let z : ↥Ref := ⟨q, hq⟩
    have hz := auxiliaryContactReferenceTile_mem U s z
    rw [← hcode] at hz
    obtain ⟨w, hw, he⟩ := Finset.mem_map.mp hz
    rw [show q = w.val from congrArg Subtype.val ((auxiliaryContactReferenceTile U s).injective he).symm]
    exact Finset.mem_subtype.mp hw
  exact ⟨auxiliaryLiftFirstNormalizedGas_pattern_subset U s t g, (Finset.Subset.antisymm hV h) ▸ hcode⟩

end
end TiltedIsing.Impl.RG
