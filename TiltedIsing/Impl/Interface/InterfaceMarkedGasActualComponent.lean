-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualLower
import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionLiftRegrouping

/-! # Transport of actual expanded gas components -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- An atom that changes a cube owns its vertical column. -/
theorem interfaceMarkedGas_atomOwns_of_change
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (a : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (c : Cube) (hc : a.history.interface c ≠ φ.1 c) :
    InterfaceAtomOwns a (axisPlanePoint 2 c) := by
  classical
  by_contra hno
  have hi : a.history.lower.intermediate c = φ.1 c := by
    by_cases h : ∃ o ∈ a.history.lower.outerDefects, AxisCovers 0 o c
    · obtain ⟨o, ho, hcov⟩ := h
      rw [completeHistory_intermediate_of_cover a.history o ho c hcov]
      by_contra hd
      exact hno (interfaceAtomOwns_of_outer_change a o ho c hd)
    · push Not at h
      exact completeHistory_intermediate_of_no_cover a.history c h
  have hf : a.history.lower.finalSurface c = φ.1 c := by
    by_cases h : ∃ e ∈ a.history.lower.innerDefects, AxisCovers 1 e c
    · obtain ⟨e, he, hcov⟩ := h
      rw [completeHistory_final_of_cover a.history e he c hcov]
      have heq : e.configuration c = a.history.lower.intermediate c := by
        by_contra hd
        exact hno (interfaceAtomOwns_of_inner_change a e he c hd)
      rw [heq, hi]
    · push Not at h
      rw [completeHistory_final_of_no_cover a.history c h, hi]
  apply hc
  rw [completeHistory_interface_of_no_cover a.history c ?_, hf]
  intro v hv hcov
  exact hno (interfaceAtomOwns_of_vertical_cover a v hv c hcov)

/-- A component's composed surface changes a cube exactly when one of its atoms does. -/
theorem interfaceMarkedGas_componentSurface_disagreement
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (B : InterfaceGasComp M) (c : Cube) :
    (interfaceGroupSurface ({B.1} : Finset (Finset (InterfaceAtomOf M)))).1 c ≠
        (interfaceReferenceSurface M).1 c ↔
      ∃ a ∈ B.1, a.history.interface c ≠ (interfaceReferenceSurface M).1 c := by
  classical
  let P := interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)
  have hsub : ∀ a ∈ B.1, interfaceBudgetComponentProjectedFootprint a ⊆ (P : Set _) := by
    intro a ha q hq
    rw [interfacePositiveBudgetReferencePatch_coe]
    exact interfacePerturbedExpandedPattern_subset a (interfacePerturbedExpandedPattern_contains_old a hq)
  let S : InterfaceCompatibleComponentCollection P := ⟨B.1, hsub, B.2.2.1⟩
  have hs : (interfaceGroupSurface ({B.1} : Finset (Finset (InterfaceAtomOf M)))).1 c =
      (interfaceBudgetComposeHistory P S).interface c := by
    unfold interfaceGroupSurface
    have hcond : (∀ a ∈ ({B.1} : Finset (Finset (InterfaceAtomOf M))).biUnion id,
        interfaceBudgetComponentProjectedFootprint a ⊆ (P : Set _)) ∧
        (∀ a ∈ ({B.1} : Finset (Finset (InterfaceAtomOf M))).biUnion id,
          ∀ b ∈ ({B.1} : Finset (Finset (InterfaceAtomOf M))).biUnion id, a ≠ b →
            Disjoint (interfaceBudgetComponentProjectedFootprint a)
              (interfaceBudgetComponentProjectedFootprint b)) := by
      simpa [InterfaceAtomsCompatible] using And.intro hsub B.2.2.1
    rw [dif_pos hcond]
    have he : (⟨({B.1} : Finset (Finset (InterfaceAtomOf M))).biUnion id, hcond⟩ :
        InterfaceCompatibleComponentCollection P) = S := by
      apply Subtype.ext
      simp [S]
    rw [he]
    rfl
  rw [hs]
  constructor
  · intro hd
    by_contra h
    push Not at h
    by_cases ho : ∃ a ∈ B.1, InterfaceAtomOwns a (axisPlanePoint 2 c)
    · obtain ⟨a, ha, ho⟩ := ho
      exact hd ((interfaceCompose_interface_eq_of_owner P S a ha c ho).trans (h a ha))
    · push Not at ho
      exact hd (interfaceCompose_interface_eq_of_no_owner P S c ho)
  · rintro ⟨a, ha, hd⟩
    have ho := interfaceMarkedGas_atomOwns_of_change a c hd
    rw [interfaceCompose_interface_eq_of_owner P S a ha c ho]
    exact hd

/-- The atomwise transport of an actual gas component remains one expanded
component. -/
theorem interfaceMarkedGas_actualFamily_transport_component
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    let f := fun a : ↥B.1 => interfaceComponentsTransportGroup a.val
      (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a.val)
      (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
        U hn M N β t g B hB a.val a.property hpatch)
    interfacePerturbedExpandedComponents (B.1.attach.image f) = {B.1.attach.image f} := by
  classical
  dsimp only
  let f := fun a : ↥B.1 => interfaceComponentsTransportGroup a.val
    (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a.val)
    (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
      U hn M N β t g B hB a.val a.property hpatch)
  let e : ↥B.1 ↪ InterfaceAtomOf N := ⟨f,
    interfaceMarkedGas_actualAtom_transport_injective U hn M N β t g B hB hpatch⟩
  let v : ↥B.1 ↪ InterfaceAtomOf M := ⟨Subtype.val, Subtype.val_injective⟩
  have hv : Finset.univ.map v = B.1 := by ext a; simp [v]
  have he : Finset.univ.map e = B.1.attach.image f := by ext a; simp [e]
  have hm := interfacePerturbedMixedComponents_map_of_overlap v
    (fun a : ↥B.1 => interfacePerturbedExpandedPattern a.val)
    interfacePerturbedExpandedPattern Finset.univ (by simp [v])
  have hn' := interfacePerturbedMixedComponents_map_of_overlap e
    (fun a : ↥B.1 => interfacePerturbedExpandedPattern a.val)
    interfacePerturbedExpandedPattern Finset.univ (by
      intro a _ b _
      change Disjoint (interfacePerturbedExpandedPattern (f a)) (interfacePerturbedExpandedPattern (f b)) ↔ _
      rw [interfaceMarkedGas_actualExpandedPattern_transport U hn M N β t g B hB a.val a.property hpatch,
        interfaceMarkedGas_actualExpandedPattern_transport U hn M N β t g B hB b.val b.property hpatch])
  have hs : mixedComponents (fun a : ↥B.1 => interfacePerturbedExpandedPattern a.val) Finset.univ =
      {Finset.univ} := by
    have hmap : (mixedComponents (fun a : ↥B.1 => interfacePerturbedExpandedPattern a.val)
        Finset.univ).map (Finset.mapEmbedding v).toEmbedding = {B.1} := by
      rw [← hm, hv]
      exact B.2.2.2
    apply Finset.map_injective (Finset.mapEmbedding v).toEmbedding
    rw [Finset.map_singleton]
    change _ = {Finset.univ.map v}
    rw [hv]
    exact hmap
  change mixedComponents interfacePerturbedExpandedPattern (B.1.attach.image f) = _
  rw [← he, hn', hs]
  simp [he]

/-- The transported actual component, retaining its finite family of atoms. -/
def interfaceMarkedGas_actualComponentTransport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    InterfaceGasComp N := by
  let f := fun a : ↥B.1 => interfaceComponentsTransportGroup a.val
    (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a.val)
    (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
      U hn M N β t g B hB a.val a.property hpatch)
  refine ⟨B.1.attach.image f, ?_,
    interfaceMarkedGas_actualFamily_transport_compatible U hn M N β t g B hB hpatch,
    interfaceMarkedGas_actualFamily_transport_component U hn M N β t g B hB hpatch⟩
  obtain ⟨a, ha⟩ := B.2.1
  exact ⟨f ⟨a, ha⟩, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩⟩

/-- A cube is changed by an atom of the transported component exactly when it
is changed by an atom of the original component. -/
theorem interfaceMarkedGas_actualComponent_atomDisagreement_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) (c : Cube) :
    (∃ b ∈ (interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hpatch).1,
      b.history.interface c ≠ (interfaceReferenceSurface N).1 c) ↔
    (∃ a ∈ B.1, a.history.interface c ≠ (interfaceReferenceSurface M).1 c) := by
  classical
  constructor
  · rintro ⟨b, hb, hd⟩
    change b ∈ B.1.attach.image _ at hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨a.1, a.2,
      (interfaceMarkedGas_actualInterface_disagreement_transport U hn M N β t g B hB
        a.1 a.2 hpatch c).mp hd⟩
  · rintro ⟨a, ha, hd⟩
    let b := interfaceComponentsTransportGroup a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
      (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch)
    refine ⟨b, ?_, (interfaceMarkedGas_actualInterface_disagreement_transport U hn M N β t g B hB
      a ha hpatch c).mpr hd⟩
    change b ∈ B.1.attach.image _
    exact Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩

/-- The actual component's composed surface changes the same cubes after transport. -/
theorem interfaceMarkedGas_actualComponent_surfaceDisagreement_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) (c : Cube) :
    (interfaceGroupSurface ({(interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hpatch).1} :
      Finset (Finset (InterfaceAtomOf N)))).1 c ≠ (interfaceReferenceSurface N).1 c ↔
    (interfaceGroupSurface ({B.1} : Finset (Finset (InterfaceAtomOf M)))).1 c ≠
      (interfaceReferenceSurface M).1 c := by
  rw [interfaceMarkedGas_componentSurface_disagreement N,
    interfaceMarkedGas_componentSurface_disagreement M]
  exact interfaceMarkedGas_actualComponent_atomDisagreement_transport U hn M N β t g B hB hpatch c

/-- The two transported component surfaces toggle the same bond contacts. -/
theorem interfaceMarkedGas_actualComponent_bondContact_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) (b : Bond) :
    let C := interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hpatch
    Xor ((interfaceGroupSurface ({C.1} : Finset (Finset (InterfaceAtomOf N)))).1 b.1 ≠
      (interfaceGroupSurface ({C.1} : Finset (Finset (InterfaceAtomOf N)))).1
        (b.1 + TiltedIsing.unitVec b.2))
      ((interfaceReferenceSurface N).1 b.1 ≠
        (interfaceReferenceSurface N).1 (b.1 + TiltedIsing.unitVec b.2)) ↔
    Xor ((interfaceGroupSurface ({B.1} : Finset (Finset (InterfaceAtomOf M)))).1 b.1 ≠
      (interfaceGroupSurface ({B.1} : Finset (Finset (InterfaceAtomOf M)))).1
        (b.1 + TiltedIsing.unitVec b.2))
      ((interfaceReferenceSurface M).1 b.1 ≠
        (interfaceReferenceSurface M).1 (b.1 + TiltedIsing.unitVec b.2)) := by
  dsimp only
  have h₁ := interfaceMarkedGas_actualComponent_surfaceDisagreement_transport U hn M N β t g B hB hpatch b.1
  have h₂ := interfaceMarkedGas_actualComponent_surfaceDisagreement_transport U hn M N β t g B hB hpatch
    (b.1 + TiltedIsing.unitVec b.2)
  generalize (interfaceGroupSurface ({(interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hpatch).1} : Finset (Finset (InterfaceAtomOf N)))).1 b.1 = a at *
  generalize (interfaceGroupSurface ({(interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hpatch).1} : Finset (Finset (InterfaceAtomOf N)))).1 (b.1 + TiltedIsing.unitVec b.2) = d at *
  generalize (interfaceReferenceSurface N).1 b.1 = e at *
  generalize (interfaceReferenceSurface N).1 (b.1 + TiltedIsing.unitVec b.2) = f at *
  generalize (interfaceGroupSurface ({B.1} : Finset (Finset (InterfaceAtomOf M)))).1 b.1 = a' at *
  generalize (interfaceGroupSurface ({B.1} : Finset (Finset (InterfaceAtomOf M)))).1 (b.1 + TiltedIsing.unitVec b.2) = d' at *
  generalize (interfaceReferenceSurface M).1 b.1 = e' at *
  generalize (interfaceReferenceSurface M).1 (b.1 + TiltedIsing.unitVec b.2) = f' at *
  cases a <;> cases d <;> cases e <;> cases f <;>
    cases a' <;> cases d' <;> cases e' <;> cases f' <;> simp_all [Xor]

/-- Transport preserves the component's allocated energy. -/
theorem interfaceMarkedGas_actualComponentTransport_excess
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    interfaceExpandedComponentExcess N
      (interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hpatch).1 =
      interfaceExpandedComponentExcess M B.1 :=
  interfaceMarkedGas_actualFamily_transport_excess U hn M N β t g B hB hpatch

/-- At the source scales, transport preserves the actual gas footprint. -/
theorem interfaceMarkedGas_actualComponentTransport_footprint :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        interfaceWitnessEnlargement U β M B.1 = interfaceWitnessEnlargement U β N
          (interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hpatch).1 := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualWitness_enlargement_transport
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g B hB hpatch hsys
  exact hβ₀ U β hβ hn M N t g B hB hpatch hsys

/-- Equal transported atoms from two actual configurations have equal originals. -/
theorem interfaceMarkedGas_actualAtom_transport_eq
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g h : (interfaceMarkedGasData U hn M β t).Config)
    (B C : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support) (hC : Sum.inl C ∈ h.support)
    (a b : InterfaceAtomOf M) (ha : a ∈ B.1) (hb : b ∈ C.1)
    (hg : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (hh : (interfaceMarkedGasData U hn M β t).pattern h ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (hab : interfaceComponentsTransportGroup a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
      (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hg) =
      interfaceComponentsTransportGroup b (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint b) (Set.Subset.refl _)
      (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t h C hC b hb hh)) :
    a = b := by
  have hp : interfaceProposedGroupFootprint a = interfaceProposedGroupFootprint b := by
    have he := congrArg interfaceProposedGroupFootprint hab
    simpa only [interfaceComponentsTransportGroup_footprint] using he
  let P := interfaceProposedGroupFootprint a
  have haN := interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hg
  have haM : P ⊆ orientedReferenceFaces (interfaceReferenceSurface M).1 :=
    interfaceProposedGroupFootprint_subset a
  have hbP : interfaceProposedGroupFootprint b ⊆ P := by simpa [P, hp]
  have hab' : interfaceComponentsTransportGroup a (sosPhysicalImageReference_monotone N)
      P (Set.Subset.refl _) haN = interfaceComponentsTransportGroup b
      (sosPhysicalImageReference_monotone N) P hbP haN := by
    simpa only [P, hp] using hab
  let e := interfaceComponentsLocalGroupEquiv (hφ := sosPhysicalImageReference_monotone M)
    P (sosPhysicalImageReference_monotone N) haM haN
  have he : e ⟨a, Set.Subset.refl _⟩ = e ⟨b, hbP⟩ := Subtype.ext hab'
  exact congrArg (fun x : InterfaceLocalGroupCarrier (φ := interfaceReferenceSurface M)
    (hφ := sosPhysicalImageReference_monotone M) P => x.val) (e.injective he)

/-- Component transport is injective even when the components are selected by
    different actual configurations. -/
theorem interfaceMarkedGas_actualComponentTransport_injective
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g h : (interfaceMarkedGasData U hn M β t).Config)
    (B C : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support) (hC : Sum.inl C ∈ h.support)
    (hg : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (hh : (interfaceMarkedGasData U hn M β t).pattern h ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (heq : interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hg =
      interfaceMarkedGas_actualComponentTransport U hn M N β t h C hC hh) : B = C := by
  classical
  apply Subtype.ext
  let fB := fun a : ↥B.1 => interfaceComponentsTransportGroup a.val
    (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a.val)
    (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
      U hn M N β t g B hB a.val a.property hg)
  let fC := fun a : ↥C.1 => interfaceComponentsTransportGroup a.val
    (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a.val)
    (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
      U hn M N β t h C hC a.val a.property hh)
  have hs := congrArg Subtype.val heq
  change B.1.attach.image fB = C.1.attach.image fC at hs
  ext a
  constructor
  · intro ha
    have hm : interfaceComponentsTransportGroup a (sosPhysicalImageReference_monotone N)
        (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
        (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hg) ∈
        C.1.attach.image fC := by
      rw [← hs]
      exact Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩
    obtain ⟨b, _, hab⟩ := Finset.mem_image.mp hm
    have hba := interfaceMarkedGas_actualAtom_transport_eq U hn M N β t h g C B hC hB
      b.val a b.property ha hh hg hab
    simpa [hba] using b.property
  · intro ha
    have hm : interfaceComponentsTransportGroup a (sosPhysicalImageReference_monotone N)
        (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
        (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t h C hC a ha hh) ∈
        B.1.attach.image fB := by
      rw [hs]
      exact Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩
    obtain ⟨b, _, hab⟩ := Finset.mem_image.mp hm
    have hba := interfaceMarkedGas_actualAtom_transport_eq U hn M N β t g h B C hB hC
      b.val a b.property ha hg hh hab
    simpa [hba] using b.property

/-- A singleton component configuration has exactly the component footprint. -/
theorem interfaceMarkedGas_singleComponent_pattern
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (B : InterfaceGasComp M) :
    (interfaceMarkedGasData U hn M β t).pattern (Finsupp.single (Sum.inl B : (interfaceMarkedGasData U hn M β t).Obj) (1 : ℕ)) =
      interfaceWitnessEnlargement U β M B.1 := by
  classical
  simp [GasData.pattern, GasData.foot, interfaceMarkedGasData]

/-- Transport a component whose own enlarged footprint lies in the comparison patch. -/
def interfaceMarkedGas_localComponentTransport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (B : InterfaceGasComp M)
    (hpatch : interfaceWitnessEnlargement U β M B.1 ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    InterfaceGasComp N := by
  let o : (interfaceMarkedGasData U hn M β t).Obj := Sum.inl B
  let g : (interfaceMarkedGasData U hn M β t).Config := Finsupp.single o 1
  have hB : Sum.inl B ∈ g.support := by
    change o ∈ (Finsupp.single o (1 : ℕ)).support
    simp
  have hg : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N) := by
    simpa only [g, o, interfaceMarkedGas_singleComponent_pattern] using hpatch
  exact interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hg

/-- The singleton-based transport preserves the enlarged footprint at the source scales. -/
theorem interfaceMarkedGas_localComponentTransport_footprint :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (B : InterfaceGasComp M)
        (hpatch : interfaceWitnessEnlargement U β M B.1 ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        interfaceWitnessEnlargement U β M B.1 = interfaceWitnessEnlargement U β N
          (interfaceMarkedGas_localComponentTransport U hn M N β t B hpatch).1 := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualComponentTransport_footprint
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t B hpatch hsys
  unfold interfaceMarkedGas_localComponentTransport
  exact hβ₀ U β hβ hn M N t _ B _ _ hsys

/-- Singleton-based local component transport is injective. -/
theorem interfaceMarkedGas_localComponentTransport_injective
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (B C : InterfaceGasComp M)
    (hB : interfaceWitnessEnlargement U β M B.1 ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (hC : interfaceWitnessEnlargement U β M C.1 ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (heq : interfaceMarkedGas_localComponentTransport U hn M N β t B hB =
      interfaceMarkedGas_localComponentTransport U hn M N β t C hC) : B = C := by
  unfold interfaceMarkedGas_localComponentTransport at heq
  exact interfaceMarkedGas_actualComponentTransport_injective U hn M N β t _ _ B C _ _ _ _ heq

/-- The local component transport preserves the allocated energy. -/
theorem interfaceMarkedGas_localComponentTransport_excess
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (B : InterfaceGasComp M)
    (hpatch : interfaceWitnessEnlargement U β M B.1 ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    interfaceExpandedComponentExcess N
      (interfaceMarkedGas_localComponentTransport U hn M N β t B hpatch).1 =
      interfaceExpandedComponentExcess M B.1 := by
  unfold interfaceMarkedGas_localComponentTransport
  exact interfaceMarkedGas_actualComponentTransport_excess U hn M N β t _ B _ _

/-- The actual component object weight is preserved for every multiplicity. -/
theorem interfaceMarkedGas_localComponentTransport_objWeight
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (B : InterfaceGasComp M)
    (hpatch : interfaceWitnessEnlargement U β M B.1 ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (l : ℕ) :
    (interfaceMarkedGasData U hn M β t).objWeight (Sum.inl B) l =
      (interfaceMarkedGasData U hn N β t).objWeight
        (Sum.inl (interfaceMarkedGas_localComponentTransport U hn M N β t B hpatch)) l := by
  simp only [GasData.objWeight, interfaceMarkedGasData]
  rw [interfaceMarkedGas_localComponentTransport_excess U hn M N β t B hpatch]

/-- Singleton-based and configuration-based transport give the same actual component. -/
theorem interfaceMarkedGas_actualComponentTransport_eq_local
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hg : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (hBpatch : interfaceWitnessEnlargement U β M B.1 ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hg =
      interfaceMarkedGas_localComponentTransport U hn M N β t B hBpatch := by
  apply Subtype.ext
  rfl

/-- Transporting an actual atom back to its original reference recovers it. -/
theorem interfaceMarkedGas_actualAtom_transport_roundtrip
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hg : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (a : InterfaceAtomOf M) (ha : a ∈ B.1) :
    let hN := interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hg
    let b := interfaceComponentsTransportGroup a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _) hN
    ∀ (hM : interfaceProposedGroupFootprint b ⊆ orientedReferenceFaces (interfaceReferenceSurface M).1),
      interfaceComponentsTransportGroup b (sosPhysicalImageReference_monotone M)
        (interfaceProposedGroupFootprint b) (Set.Subset.refl _) hM = a := by
  dsimp only
  intro hM
  have h := interfaceComponentsTransportGroup_roundtrip a (sosPhysicalImageReference_monotone N)
    (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
    (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hg)
    (interfaceProposedGroupFootprint_subset a)
  simpa only [interfaceComponentsTransportGroup_footprint] using h

/-- Transporting an actual finite component to the second reference and back
recovers its original atom family. -/
theorem interfaceMarkedGas_actualComponentTransport_roundtrip
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hg : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (h : (interfaceMarkedGasData U hn N β t).Config)
    (hC : Sum.inl (interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hg) ∈ h.support)
    (hh : (interfaceMarkedGasData U hn N β t).pattern h ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)) :
    interfaceMarkedGas_actualComponentTransport U hn N M β t h
      (interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hg) hC hh = B := by
  classical
  let C := interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hg
  let f := fun a : ↥B.1 => interfaceComponentsTransportGroup a.val
    (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a.val)
    (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
      U hn M N β t g B hB a.val a.property hg)
  let r := fun b : ↥C.1 => interfaceComponentsTransportGroup b.val
    (sosPhysicalImageReference_monotone M) (interfaceProposedGroupFootprint b.val)
    (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
      U hn N M β t h C hC b.val b.property hh)
  have hCf : C.1 = B.1.attach.image f := rfl
  have hround (a : ↥B.1) (ha : f a ∈ C.1) : r ⟨f a, ha⟩ = a.val := by
    exact interfaceMarkedGas_actualAtom_transport_roundtrip U hn M N β t g B hB hg
      a.val a.property _
  apply Subtype.ext
  change C.1.attach.image r = B.1
  ext a
  constructor
  · intro ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    have hb : b.val ∈ B.1.attach.image f := hCf ▸ b.property
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hb
    have hr := hround c (hCf.symm ▸ Finset.mem_image.mpr ⟨c, Finset.mem_attach _ _, rfl⟩)
    have he : b = ⟨f c, hCf.symm ▸ Finset.mem_image.mpr ⟨c, Finset.mem_attach _ _, rfl⟩⟩ := Subtype.ext hc.symm
    rw [he, hr]
    exact c.property
  · intro ha
    let c : ↥B.1 := ⟨a, ha⟩
    have hc : f c ∈ C.1 := hCf.symm ▸ Finset.mem_image.mpr ⟨c, Finset.mem_attach _ _, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨f c, hc⟩, Finset.mem_attach _ _, hround c hc⟩

/-- The singleton-based component transports are inverse whenever both
comparison patches contain the respective enlarged footprints. -/
theorem interfaceMarkedGas_localComponentTransport_roundtrip
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (B : InterfaceGasComp M)
    (hN : interfaceWitnessEnlargement U β M B.1 ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (hM : interfaceWitnessEnlargement U β N
      (interfaceMarkedGas_localComponentTransport U hn M N β t B hN).1 ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)) :
    interfaceMarkedGas_localComponentTransport U hn N M β t
      (interfaceMarkedGas_localComponentTransport U hn M N β t B hN) hM = B := by
  unfold interfaceMarkedGas_localComponentTransport
  exact interfaceMarkedGas_actualComponentTransport_roundtrip U hn M N β t _ B _ _ _ _ _

/-- Components whose enlarged footprints lie in a common reference patch are
in bijection, preserving those footprints. -/
theorem interfaceMarkedGas_localComponentEquiv :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)),
        (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M) →
        (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N) →
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ e : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆ P} ≃
            {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆ P},
          (∀ B, interfaceWitnessEnlargement U β M B.1.1 =
            interfaceWitnessEnlargement U β N (e B).1.1) ∧
          (∀ B, interfaceExpandedComponentExcess M B.1.1 =
            interfaceExpandedComponentExcess N (e B).1.1) := by
  classical
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_localComponentTransport_footprint
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t P hM hN hsys
  let f := fun B : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆ P} =>
    interfaceMarkedGas_localComponentTransport U hn M N β t B.1 (Set.Subset.trans B.2 hN)
  let r := fun B : {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆ P} =>
    interfaceMarkedGas_localComponentTransport U hn N M β t B.1 (Set.Subset.trans B.2 hM)
  have hf B : interfaceWitnessEnlargement U β M B.1.1 =
      interfaceWitnessEnlargement U β N (f B).1 :=
    hβ₀ U β hβ hn M N t B.1 _ hsys
  have hr B : interfaceWitnessEnlargement U β N B.1.1 =
      interfaceWitnessEnlargement U β M (r B).1 :=
    hβ₀ U β hβ hn N M t B.1 _ hsys
  refine ⟨{ toFun := fun B => ⟨f B, (hf B) ▸ B.2⟩
            invFun := fun B => ⟨r B, (hr B) ▸ B.2⟩
            left_inv := ?_
            right_inv := ?_ }, ?_⟩
  · intro B
    apply Subtype.ext
    exact interfaceMarkedGas_localComponentTransport_roundtrip U hn M N β t B.1
      (Set.Subset.trans B.2 hN) (Set.Subset.trans ((hf B) ▸ B.2) hM)
  · intro B
    apply Subtype.ext
    exact interfaceMarkedGas_localComponentTransport_roundtrip U hn N M β t B.1
      (Set.Subset.trans B.2 hM) (Set.Subset.trans ((hr B) ▸ B.2) hN)
  · refine ⟨hf, ?_⟩
    intro B
    exact (interfaceMarkedGas_localComponentTransport_excess U hn M N β t B.1
      (Set.Subset.trans B.2 hN)).symm

/-- The canonical local transport preserves the expanded component pattern. -/
theorem interfaceMarkedGas_localComponentTransport_expandedPattern
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (B : InterfaceGasComp M)
    (hp : interfaceWitnessEnlargement U β M B.1 ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    interfaceExpandedComponentPattern M B.1 = interfaceExpandedComponentPattern N
      (interfaceMarkedGas_localComponentTransport U hn M N β t B hp).1 := by
  classical
  let o : (interfaceMarkedGasData U hn M β t).Obj := Sum.inl B
  let g : (interfaceMarkedGasData U hn M β t).Config := Finsupp.single o 1
  have hB : Sum.inl B ∈ g.support := by
    change o ∈ (Finsupp.single o (1 : ℕ)).support
    simp
  have hg : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N) := by
    simpa only [g, o, interfaceMarkedGas_singleComponent_pattern] using hp
  have h := interfaceMarkedGas_actualFamily_expandedPattern_transport U hn M N β t g B hB hg
  change interfaceExpandedComponentPattern M B.1 = interfaceExpandedComponentPattern N
    (interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hg).1 at h ⊢
  exact h

/-- Local component transport preserves the actual compatibility relation. -/
theorem interfaceMarkedGas_localComponentTransport_compat
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (B C : InterfaceGasComp M)
    (hB : interfaceWitnessEnlargement U β M B.1 ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (hC : interfaceWitnessEnlargement U β M C.1 ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    (interfaceMarkedGasData U hn M β t).compat B C ↔
      (interfaceMarkedGasData U hn N β t).compat
        (interfaceMarkedGas_localComponentTransport U hn M N β t B hB)
        (interfaceMarkedGas_localComponentTransport U hn M N β t C hC) := by
  change Disjoint (interfaceExpandedComponentPattern M B.1)
      (interfaceExpandedComponentPattern M C.1) ↔
    Disjoint (interfaceExpandedComponentPattern N
      (interfaceMarkedGas_localComponentTransport U hn M N β t B hB).1)
      (interfaceExpandedComponentPattern N
      (interfaceMarkedGas_localComponentTransport U hn M N β t C hC).1)
  rw [← interfaceMarkedGas_localComponentTransport_expandedPattern U hn M N β t B hB,
    ← interfaceMarkedGas_localComponentTransport_expandedPattern U hn M N β t C hC]

end
end TiltedIsing.Impl.Interface
