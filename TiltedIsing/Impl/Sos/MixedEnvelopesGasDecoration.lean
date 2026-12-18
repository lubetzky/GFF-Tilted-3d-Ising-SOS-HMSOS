-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesGasBijection

@[expose] public section
namespace TiltedIsing.Impl.Sos.EnlargedGas
open Set
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
variable {α δ : Type*} [DecidableEq α] [DecidableEq δ]

/-- Actual connected atom families with the prescribed selected-pattern union. -/
abbrev SummandFiber (base Q : α → Finset δ) (P : Finset δ) :=
  {B : Finset α // IsSummand base Q B ∧ mixedFamilyPattern Q B = P}

/-- Disjoint selected-pattern collections, including the empty collection. -/
abbrev PatternCollection (δ : Type*) [DecidableEq δ] :=
  {G : Finset (Finset δ) // (G : Set (Finset δ)).Pairwise Disjoint}

/-- A pattern collection decorated by an actual summand in each coefficient. -/
abbrev PatternDecoration (base Q : α → Finset δ) :=
  Σ G : PatternCollection δ, ∀ P : G.1, SummandFiber base Q P.1

/-- Forget the pattern indices, retaining the actual defect blocks. -/
def patternDecorationBlocks (base qfun : α → Finset δ)
    (d : PatternDecoration base qfun) : Finset (Finset α) :=
  d.1.val.attach.image (fun P => (d.2 P).val)

theorem mem_patternDecorationBlocks (base qfun : α → Finset δ)
    (d : PatternDecoration base qfun) (B : Finset α) :
    B ∈ patternDecorationBlocks base qfun d ↔ ∃ P : ↥d.1.val, (d.2 P).val = B := by
  simp [patternDecorationBlocks]

theorem patternDecoration_familyPattern (base qfun : α → Finset δ)
    (d : PatternDecoration base qfun) (P : ↥d.1.val) :
    mixedFamilyPattern qfun (d.2 P).val = P.val :=
  (d.2 P).property.2

theorem patternDecorationBlocks_patterns (base qfun : α → Finset δ)
    (d : PatternDecoration base qfun) :
    (patternDecorationBlocks base qfun d).image (mixedFamilyPattern qfun) = d.1.val := by
  ext P
  simp only [Finset.mem_image, mem_patternDecorationBlocks]
  constructor
  · rintro ⟨B,⟨Q,rfl⟩,he⟩
    rw [patternDecoration_familyPattern] at he
    exact he ▸ Q.property
  · intro hP
    exact ⟨(d.2 ⟨P,hP⟩).val,⟨⟨P,hP⟩,rfl⟩,patternDecoration_familyPattern base qfun d ⟨P,hP⟩⟩

theorem patternDecorationBlocks_spec (base qfun : α → Finset δ)
    (d : PatternDecoration base qfun) : IsDecoration base qfun (patternDecorationBlocks base qfun d) := by
  constructor
  · intro B hB
    obtain ⟨P, rfl⟩ := (mem_patternDecorationBlocks base qfun d B).mp hB
    exact (d.2 P).property.1
  · intro B hB D hD hne
    obtain ⟨P, rfl⟩ := (mem_patternDecorationBlocks base qfun d B).mp hB
    obtain ⟨R, rfl⟩ := (mem_patternDecorationBlocks base qfun d D).mp hD
    rw [patternDecoration_familyPattern, patternDecoration_familyPattern]
    apply d.1.property P.property R.property
    intro he
    exact hne (congrArg (fun P => (d.2 P).val) (Subtype.ext he))

/-- The index-forgetting map loses no information: distinct patterns
cannot select the same nonempty component block (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
theorem patternDecorationBlocks_injective (base qfun : α → Finset δ) :
    Function.Injective (patternDecorationBlocks base qfun) := by
  rintro ⟨⟨G,hG⟩,f⟩ ⟨⟨G',hG'⟩,g⟩ he
  have hGG : G = G' := by
    have hi := congrArg (Finset.image (mixedFamilyPattern qfun)) he
    simpa only [patternDecorationBlocks_patterns] using hi
  subst G'
  apply congrArg (Sigma.mk (⟨G,hG⟩ : PatternCollection δ))
  funext P
  apply Subtype.ext
  have hf : (f P).val ∈ patternDecorationBlocks base qfun ⟨⟨G,hG⟩,f⟩ :=
    (mem_patternDecorationBlocks base qfun _ _).mpr ⟨P,rfl⟩
  rw [he] at hf
  obtain ⟨Q,hQ⟩ := (mem_patternDecorationBlocks base qfun _ _).mp hf
  have hQP : Q = P := by
    apply Subtype.ext
    have hi := congrArg (mixedFamilyPattern qfun) hQ
    exact (g Q).property.2.symm.trans
      (hi.trans (f P).property.2)
  subst Q
  exact hQ.symm

theorem mixedFamilyPattern_nonempty (qfun : α → Finset δ) (hne : ∀ a, (qfun a).Nonempty)
    (B : Finset α) (hB : B.Nonempty) : (mixedFamilyPattern qfun B).Nonempty := by
  obtain ⟨a, ha⟩ := hB
  obtain ⟨q, hq⟩ := hne a
  exact ⟨q, Finset.mem_biUnion.mpr ⟨a, ha, hq⟩⟩

theorem mixedDecoration_pattern_injective (base qfun : α → Finset δ)
    (hne : ∀ a, (qfun a).Nonempty) (C : Finset (Finset α)) (hC : IsDecoration base qfun C) :
    Set.InjOn (mixedFamilyPattern qfun) (C : Set _) := by
  intro B hB D hD he
  by_contra hneBD
  obtain ⟨q, hq⟩ := mixedFamilyPattern_nonempty qfun hne B (hC.1 B hB).1
  exact Finset.disjoint_left.mp (hC.2 hB hD hneBD) hq (he ▸ hq)

/-- Every collection of actual blocks has a unique indexing by its union
patterns. Availability is retained, rather than inserted into a weight. -/
theorem patternDecorationBlocks_surjective (base qfun : α → Finset δ)
    (hne : ∀ a, (qfun a).Nonempty)
    (C : Finset (Finset α)) (hC : IsDecoration base qfun C) :
    ∃ d : PatternDecoration base qfun, patternDecorationBlocks base qfun d = C := by
  let G := C.image (mixedFamilyPattern qfun)
  let f : ↥C → ↥G := fun B => ⟨mixedFamilyPattern qfun B.val,Finset.mem_image_of_mem _ B.property⟩
  have hfi : Function.Injective f := by
    intro B B' he
    exact Subtype.ext (mixedDecoration_pattern_injective base qfun hne C hC B.property B'.property
      (congrArg Subtype.val he))
  have hfs : Function.Surjective f := by
    intro P
    obtain ⟨B,hB,he⟩ := Finset.mem_image.mp P.property
    exact ⟨⟨B,hB⟩,Subtype.ext he⟩
  let e := Equiv.ofBijective f ⟨hfi,hfs⟩
  have he (P : ↥G) : mixedFamilyPattern qfun (e.symm P).val = P.val :=
    congrArg Subtype.val (e.apply_symm_apply P)
  have hG : (G : Set (Finset δ)).Pairwise
      (fun P Q => Disjoint P Q) := by
    intro P hP Q hQ hne
    have hPQ : (e.symm ⟨P,hP⟩).val ≠ (e.symm ⟨Q,hQ⟩).val := by
      intro hi
      have hh := congrArg (mixedFamilyPattern qfun) hi
      exact hne (by simpa only [he] using hh)
    simpa only [he] using hC.2 (e.symm ⟨P,hP⟩).property (e.symm ⟨Q,hQ⟩).property hPQ
  let d : PatternDecoration base qfun :=
    ⟨⟨G,hG⟩,fun P => ⟨(e.symm P).val, hC.1 _ (e.symm P).property, he P⟩⟩
  refine ⟨d,?_⟩
  ext B
  rw [mem_patternDecorationBlocks]
  constructor
  · rintro ⟨P,rfl⟩
    exact (e.symm P).property
  · intro hB
    exact ⟨e ⟨B,hB⟩,congrArg Subtype.val (e.symm_apply_apply ⟨B,hB⟩)⟩

end
end TiltedIsing.Impl.Sos.EnlargedGas
end
