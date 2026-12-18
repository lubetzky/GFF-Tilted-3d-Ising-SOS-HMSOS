-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicGasFibers

/-! # Periodic pattern-gas regrouping

§4.1.1 [`sec:canonical-extension`]: retain the actual constrained periodic HMSOS activities
and the unique connected components of their enlarged-footprint graph.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG.CanonicalPeriodicGas
open TiltedIsing.Impl.RG TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos Set
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n Θ₁ Θ₂ : ℕ+}
local instance CanonicalPeriodicPatternDecorationSiteEq : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance CanonicalPeriodicPatternDecorationTileEq : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The collections in the hard-core pattern gas (eq. (3.10) [`eq:mixed-gas`]).
Shared geometric edges or vertices are permitted. -/
abbrev DisjointPatternCollection :=
  {G : Finset (Finset (PeriodicTile n Θ₁ Θ₂)) //
    (G : Set (Finset (PeriodicTile n Θ₁ Θ₂))).Pairwise
      (fun P Q => Disjoint (id P) (id Q))}

/-- A pattern collection together with one actual restricted mixed
summand in each coefficient (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
abbrev MixedPatternDecoration (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂))) :=
  Σ G : DisjointPatternCollection, ∀ P : ↥G.val, MixedSummandFiber φ β hR A P.val

/-- Forget the pattern indices, retaining the actual defect blocks. -/
def patternDecorationBlocks (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂)))
    (d : MixedPatternDecoration φ β hR A) : Finset (Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :=
  d.1.val.attach.image (fun P => (d.2 P).val)

theorem mem_patternDecorationBlocks (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂)))
    (d : MixedPatternDecoration φ β hR A) (B : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :
    B ∈ patternDecorationBlocks φ β hR A d ↔ ∃ P : ↥d.1.val, (d.2 P).val = B := by
  simp [patternDecorationBlocks]

theorem patternDecoration_familyPattern (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂)))
    (d : MixedPatternDecoration φ β hR A) (P : ↥d.1.val) :
    mixedFamilyPattern φ β hR (d.2 P).val = P.val :=
  (d.2 P).property.1.2.2.2.2

theorem patternDecorationBlocks_patterns (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂)))
    (d : MixedPatternDecoration φ β hR A) :
    (patternDecorationBlocks φ β hR A d).image (mixedFamilyPattern φ β hR) = d.1.val := by
  ext P
  simp only [Finset.mem_image, mem_patternDecorationBlocks]
  constructor
  · rintro ⟨B,⟨Q,rfl⟩,he⟩
    rw [patternDecoration_familyPattern] at he
    exact he ▸ Q.property
  · intro hP
    exact ⟨(d.2 ⟨P,hP⟩).val,⟨⟨P,hP⟩,rfl⟩,patternDecoration_familyPattern φ β hR A d ⟨P,hP⟩⟩

theorem patternDecorationBlocks_spec (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂)))
    (d : MixedPatternDecoration φ β hR A) :
    IsMixedDecoration φ β hR (patternDecorationBlocks φ β hR A d) ∧
      ∀ B ∈ patternDecorationBlocks φ β hR A d, ∀ D ∈ B, D ∈ A := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro B hB
    obtain ⟨P,rfl⟩ := (mem_patternDecorationBlocks φ β hR A d B).mp hB
    rw [patternDecoration_familyPattern]
    exact (d.2 P).property.1
  · intro B hB B' hB' hne
    obtain ⟨P,rfl⟩ := (mem_patternDecorationBlocks φ β hR A d B).mp hB
    obtain ⟨Q,rfl⟩ := (mem_patternDecorationBlocks φ β hR A d B').mp hB'
    rw [patternDecoration_familyPattern,patternDecoration_familyPattern]
    apply d.1.property P.property Q.property
    intro hPQ
    have he : P = Q := Subtype.ext hPQ
    exact hne (congrArg (fun P => (d.2 P).val) he)
  · intro B hB
    obtain ⟨P,rfl⟩ := (mem_patternDecorationBlocks φ β hR A d B).mp hB
    exact (d.2 P).property.2

/-- The index-forgetting map loses no information: distinct patterns
cannot select the same nonempty component block (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
theorem patternDecorationBlocks_injective (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂))) :
    Function.Injective (patternDecorationBlocks φ β hR A) := by
  rintro ⟨⟨G,hG⟩,f⟩ ⟨⟨G',hG'⟩,g⟩ he
  have hGG : G = G' := by
    have hi := congrArg (Finset.image (mixedFamilyPattern φ β hR)) he
    simpa only [patternDecorationBlocks_patterns] using hi
  subst G'
  apply congrArg (Sigma.mk (⟨G,hG⟩ : DisjointPatternCollection))
  funext P
  apply Subtype.ext
  have hf : (f P).val ∈ patternDecorationBlocks φ β hR A ⟨⟨G,hG⟩,f⟩ :=
    (mem_patternDecorationBlocks φ β hR A _ _).mpr ⟨P,rfl⟩
  rw [he] at hf
  obtain ⟨Q,hQ⟩ := (mem_patternDecorationBlocks φ β hR A _ _).mp hf
  have hQP : Q = P := by
    apply Subtype.ext
    have hi := congrArg (mixedFamilyPattern φ β hR) hQ
    exact (g Q).property.1.2.2.2.2.symm.trans
      (hi.trans (f P).property.1.2.2.2.2)
  subst Q
  exact hQ.symm

theorem mixedFamilyPattern_nonempty (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (B : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (hB : Summand φ β hR (mixedFamilyPattern φ β hR B) B) :
    (mixedFamilyPattern φ β hR B).Nonempty := by
  obtain ⟨D,hD⟩ := hB.1
  obtain ⟨e,he⟩ := enlargedPattern_nonempty φ β hR (hB.2.1 D hD)
  exact ⟨e,Finset.mem_biUnion.mpr ⟨D,hD,he⟩⟩

/-- The union pattern identifies a block uniquely inside a decoration. -/
theorem mixedDecoration_pattern_injective (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (C : Finset (Finset (Finset (TransverseTorus n Θ₁ Θ₂))))
    (hC : IsMixedDecoration φ β hR C) :
    Set.InjOn (mixedFamilyPattern φ β hR) (C : Set _) := by
  intro B hB B' hB' he
  by_contra hne
  obtain ⟨e,heB⟩ := mixedFamilyPattern_nonempty φ β hR B (hC.1 B hB)
  have hd := hC.2 hB hB' hne
  apply Finset.disjoint_left.mp hd
    heB
  exact he ▸ heB

/-- Every collection of actual blocks has a unique indexing by its union
patterns. Availability is retained, rather than inserted into a weight. -/
theorem patternDecorationBlocks_surjective (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂)))
    (C : Finset (Finset (Finset (TransverseTorus n Θ₁ Θ₂)))) (hC : IsMixedDecoration φ β hR C)
    (hA : ∀ B ∈ C, ∀ D ∈ B, D ∈ A) :
    ∃ d : MixedPatternDecoration φ β hR A, patternDecorationBlocks φ β hR A d = C := by
  let G := C.image (mixedFamilyPattern φ β hR)
  let f : ↥C → ↥G := fun B => ⟨mixedFamilyPattern φ β hR B.val,Finset.mem_image_of_mem _ B.property⟩
  have hfi : Function.Injective f := by
    intro B B' he
    exact Subtype.ext (mixedDecoration_pattern_injective φ β hR C hC B.property B'.property
      (congrArg Subtype.val he))
  have hfs : Function.Surjective f := by
    intro P
    obtain ⟨B,hB,he⟩ := Finset.mem_image.mp P.property
    exact ⟨⟨B,hB⟩,Subtype.ext he⟩
  let e := Equiv.ofBijective f ⟨hfi,hfs⟩
  have he (P : ↥G) : mixedFamilyPattern φ β hR (e.symm P).val = P.val :=
    congrArg Subtype.val (e.apply_symm_apply P)
  have hG : (G : Set (Finset (PeriodicTile n Θ₁ Θ₂))).Pairwise
      (fun P Q => Disjoint (id P) (id Q)) := by
    intro P hP Q hQ hne
    have hPQ : (e.symm ⟨P,hP⟩).val ≠ (e.symm ⟨Q,hQ⟩).val := by
      intro hi
      have hh := congrArg (mixedFamilyPattern φ β hR) hi
      exact hne (by simpa only [he] using hh)
    simpa only [he] using hC.2 (e.symm ⟨P,hP⟩).property (e.symm ⟨Q,hQ⟩).property hPQ
  let d : MixedPatternDecoration φ β hR A :=
    ⟨⟨G,hG⟩,fun P => ⟨(e.symm P).val,by
      refine ⟨?_,hA _ (e.symm P).property⟩
      rw [← he P]
      exact hC.1 _ (e.symm P).property⟩⟩
  refine ⟨d,?_⟩
  ext B
  rw [mem_patternDecorationBlocks]
  constructor
  · rintro ⟨P,rfl⟩
    exact (e.symm P).property
  · intro hB
    exact ⟨e ⟨B,hB⟩,congrArg Subtype.val (e.symm_apply_apply ⟨B,hB⟩)⟩

end
end TiltedIsing.Impl.RG.CanonicalPeriodicGas
