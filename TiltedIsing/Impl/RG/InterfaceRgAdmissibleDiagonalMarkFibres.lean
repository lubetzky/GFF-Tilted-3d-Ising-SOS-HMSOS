-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleDiagonalComponents
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualEligibleCarrier

/-! # Eligible mark fibres on diagonally aligned windows -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical

noncomputable section

/-- An eligible interaction mark is a nonempty finite set of components that
both lie in the pattern and touch the label. -/
def interfaceRgEligibleInteractionFinsetEquiv
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β : ℝ)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (x : InterfaceContactLabelOf U hn M) :
    {v : InterfaceGasIntMark U hn M β x // ∀ B ∈ v.1,
      interfaceWitnessEnlargement U β M B.1 ⊆ interfaceRgPatternFaces M P} ≃
    {s : Finset {B : InterfaceGasComp M //
          interfaceWitnessEnlargement U β M B.1 ⊆ interfaceRgPatternFaces M P ∧
          InterfaceGasTouching U hn M β x B} // s.Nonempty} := by
  let p (B : InterfaceGasComp M) :=
    interfaceWitnessEnlargement U β M B.1 ⊆ interfaceRgPatternFaces M P ∧
      InterfaceGasTouching U hn M β x B
  refine { toFun := fun v => ⟨v.1.1.subtype p, ?_⟩
           invFun := fun s => ⟨⟨s.1.map (Function.Embedding.subtype p), s.2.map, ?_⟩, ?_⟩
           left_inv := ?_
           right_inv := ?_ }
  · obtain ⟨B, hB⟩ := v.1.2.1
    exact ⟨⟨B, v.2 B hB, v.1.2.2 B hB⟩, Finset.mem_subtype.mpr hB⟩
  · intro B hB
    exact (Finset.property_of_mem_map_subtype s.1 hB).2
  · intro B hB
    exact (Finset.property_of_mem_map_subtype s.1 hB).1
  · intro v
    apply Subtype.ext
    apply Subtype.ext
    exact Finset.subtype_map_of_mem (fun B hB => ⟨v.2 B hB, v.1.2.2 B hB⟩)
  · intro s
    apply Subtype.ext
    ext B
    simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.subtype_apply,
      Subtype.coe_inj, exists_eq_right]

/-- Transport the eligible interaction fibre, preserving every incidence
between an interaction mark and a component it requires. -/
theorem interfaceRgEligibleInteractionEquiv_of_alignment
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β : ℝ)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (K : ℤ)
    (hK : sosLocalityFaceShift (K,K,K) '' sosSmallLocality_faceWindow (interfaceReferenceSurface M) P =
      sosSmallLocality_faceWindow (interfaceReferenceSurface N) P)
    (ec : InterfaceRgComponentsIn U β M P ≃ InterfaceRgComponentsIn U β N P)
    (hf : ∀ B : InterfaceRgComponentsIn U β M P,
      interfaceWitnessEnlargement U β N (ec B).1.1 =
        (interfaceWitnessEnlargement U β M B.1.1).image (fun q : InterfaceFaceOf n Θ₁ Θ₂ =>
          ((q.1.1 + QuotientAddGroup.mk (K,K,K), q.1.2), q.2)))
    (x : InterfaceContactLabelOf U hn M)
    (hx : interfaceMarkFaces U hn M x ⊆ interfaceRgPatternFaces M P) :
    let y := interfaceMarkedGas_shiftLabelEquiv U hn M N (K,K,K) x
    ∃ e : {v : InterfaceGasIntMark U hn M β x // ∀ B ∈ v.1,
          interfaceWitnessEnlargement U β M B.1 ⊆ interfaceRgPatternFaces M P} ≃
        {w : InterfaceGasIntMark U hn N β y // ∀ B ∈ w.1,
          interfaceWitnessEnlargement U β N B.1 ⊆ interfaceRgPatternFaces N P},
      ∀ v (B : InterfaceRgComponentsIn U β M P), (ec B).1 ∈ (e v).1.1 ↔ B.1 ∈ v.1.1 := by
  intro y
  let shift := Equiv.prodCongr (Equiv.prodCongr
    (Equiv.addRight (QuotientAddGroup.mk (K,K,K) :
      PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) (Equiv.refl (Fin 3)))
    (Equiv.refl Bool)
  let p (B : InterfaceGasComp M) :=
    interfaceWitnessEnlargement U β M B.1 ⊆ interfaceRgPatternFaces M P ∧
      InterfaceGasTouching U hn M β x B
  let q (D : InterfaceGasComp N) :=
    interfaceWitnessEnlargement U β N D.1 ⊆ interfaceRgPatternFaces N P ∧
      InterfaceGasTouching U hn N β y D
  have ht (B : InterfaceRgComponentsIn U β M P) :
      InterfaceGasTouching U hn M β x B.1 ↔ InterfaceGasTouching U hn N β y (ec B).1 := by
    unfold InterfaceGasTouching
    rw [hf B, interfaceRgActualReference_markFaces_of_alignment U hn M N P K hK x hx]
    change ¬ Disjoint _ _ ↔
      ¬ Disjoint ((interfaceWitnessEnlargement U β M B.1.1).image shift)
        ((interfaceMarkFaces U hn M x).image shift)
    rw [Finset.disjoint_image shift.injective]
  let nested (A : RootingVolumeTorusTiling n Θ₁ Θ₂)
      (z : InterfaceContactLabelOf U hn A) :
      {B : InterfaceGasComp A //
        interfaceWitnessEnlargement U β A B.1 ⊆ interfaceRgPatternFaces A P ∧
        InterfaceGasTouching U hn A β z B} ≃
      {B : InterfaceRgComponentsIn U β A P // InterfaceGasTouching U hn A β z B.1} :=
    { toFun B := ⟨⟨B.1, B.2.1⟩, B.2.2⟩
      invFun B := ⟨B.1.1, B.1.2, B.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let c : {B // p B} ≃ {D // q D} :=
    (nested M x).trans ((ec.subtypeEquiv ht).trans (nested N y).symm)
  let F := (Equiv.finsetCongr c).subtypeEquiv
    (p := Finset.Nonempty) (q := Finset.Nonempty)
    (fun s => by simp only [Equiv.finsetCongr_apply, Finset.map_nonempty])
  let fm := interfaceRgEligibleInteractionFinsetEquiv U hn M β P x
  let fn := interfaceRgEligibleInteractionFinsetEquiv U hn N β P y
  let e := fm.trans (F.trans fn.symm)
  refine ⟨e, ?_⟩
  intro v B
  change (ec B).1 ∈ (((v.1.1.subtype p).map c.toEmbedding).map
    (Function.Embedding.subtype q)) ↔ B.1 ∈ v.1.1
  constructor
  · intro hm
    obtain ⟨d, hd, hde⟩ := Finset.mem_map.mp hm
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hd
    have he : (ec (nested M x b).1).1 = (ec B).1 := hde
    have hbB : (nested M x b).1 = B := ec.injective (Subtype.ext he)
    have hbmem : b.1 ∈ v.1.1 := Finset.mem_subtype.mp hb
    have hval : b.1 = B.1 := congrArg Subtype.val hbB
    rwa [hval] at hbmem
  · intro hb
    let b : {B // p B} := ⟨B.1, B.2, v.1.2.2 B.1 hb⟩
    exact Finset.mem_map.mpr ⟨c b, Finset.mem_map.mpr ⟨b, Finset.mem_subtype.mpr hb, rfl⟩, rfl⟩

/-- The gas's actual eligible marks are in bijection in the aligned windows.
The bijection preserves the required-component set, reference-mark weights,
and the shifted footprint of every mark. -/
theorem interfaceRgActualReference_eligibleMarksEquiv_of_alignment :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (t : ℝ)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        P ∈ canonicalCompletionPatterns
          (physicalFootprintReference (interfaceReferenceSurface M)
            (sosPhysicalImageReference_monotone M)).matching.descend →
        P ∈ canonicalCompletionPatterns
          (physicalFootprintReference (interfaceReferenceSurface N)
            (sosPhysicalImageReference_monotone N)).matching.descend →
        InterfaceRgWitnessScaleOrSmall β n Θ₁ Θ₂ →
        ∀ (K : ℤ),
        sosLocalityFaceShift (K,K,K) '' sosSmallLocality_faceWindow (interfaceReferenceSurface M) P =
          sosSmallLocality_faceWindow (interfaceReferenceSurface N) P →
        let shift := fun q : InterfaceFaceOf n Θ₁ Θ₂ =>
          ((q.1.1 + QuotientAddGroup.mk (K,K,K), q.1.2), q.2)
        ∃ ec : InterfaceRgComponentsIn U β M P ≃ InterfaceRgComponentsIn U β N P,
          ∃ em : InterfaceGasEligibleMark U hn M β (interfaceRgPatternFaces M P) ≃
            InterfaceGasEligibleMark U hn N β (interfaceRgPatternFaces N P),
          (∀ B : InterfaceRgComponentsIn U β M P,
            InterfaceRgDiagonalComponentMatch K B.1 (ec B).1 ∧
            interfaceExpandedComponentPattern N (ec B).1.1 =
              (interfaceExpandedComponentPattern M B.1.1).image shift ∧
            interfaceExpandedComponentExcess N (ec B).1.1 =
              interfaceExpandedComponentExcess M B.1.1 ∧
            interfaceWitnessEnlargement U β N (ec B).1.1 =
              (interfaceWitnessEnlargement U β M B.1.1).image shift) ∧
          (∀ a, (em a).1.1 = interfaceMarkedGas_shiftLabelEquiv U hn M N (K,K,K) a.1.1) ∧
          (∀ a, (interfaceMarkedGasData U hn N β t).foot
              (interfaceGasEligibleMarkObj U hn N β t (em a)) =
            ((interfaceMarkedGasData U hn M β t).foot
              (interfaceGasEligibleMarkObj U hn M β t a)).image shift) ∧
          (∀ (x : {x : InterfaceContactLabelOf U hn M //
              interfaceMarkFaces U hn M x ⊆ interfaceRgPatternFaces M P})
            (p : InterfaceGasRefMark U hn M x.1),
            ∃ q, (em ⟨x, Sum.inl p⟩).2 = Sum.inl q ∧
              ∀ l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x.1, Sum.inl p⟩) l =
                (interfaceMarkedGasData U hn N β t).objWeight
                  (Sum.inr ⟨(em ⟨x, Sum.inl p⟩).1.1, Sum.inl q⟩) l) ∧
          ∀ (x : {x : InterfaceContactLabelOf U hn M //
              interfaceMarkFaces U hn M x ⊆ interfaceRgPatternFaces M P})
            (v : {v : InterfaceGasIntMark U hn M β x.1 // ∀ B ∈ v.1,
              interfaceWitnessEnlargement U β M B.1 ⊆ interfaceRgPatternFaces M P})
            (B : InterfaceRgComponentsIn U β M P),
            ∃ w, (em ⟨x, Sum.inr v⟩).2 = Sum.inr w ∧ ((ec B).1 ∈ w.1.1 ↔ B.1 ∈ v.1.1) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceRgActualReference_componentsEquiv_of_alignment
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t P hM hN hsys K hK shift
  obtain ⟨ec, hc⟩ := hβ₀ U β hβ hn M N t P hM hN hsys K hK
  let el := (interfaceMarkedGas_shiftLabelEquiv U hn M N (K,K,K)).subtypeEquiv
    (p := fun x => interfaceMarkFaces U hn M x ⊆ interfaceRgPatternFaces M P)
    (q := fun y => interfaceMarkFaces U hn N y ⊆ interfaceRgPatternFaces N P)
    (interfaceRgActualReference_markFaces_subset_iff_of_alignment U hn M N P K hK)
  have r (x : {x : InterfaceContactLabelOf U hn M //
      interfaceMarkFaces U hn M x ⊆ interfaceRgPatternFaces M P}) :=
    interfaceRgActualReference_refMarkWeight_of_alignment U hn M N P K hK x.1 x.2
  have w (x : {x : InterfaceContactLabelOf U hn M //
      interfaceMarkFaces U hn M x ⊆ interfaceRgPatternFaces M P}) :=
    interfaceRgEligibleInteractionEquiv_of_alignment U hn M N β P K hK ec
      (fun B => (hc B).2.2.2.1) x.1 x.2
  let fibres (x : {x : InterfaceContactLabelOf U hn M //
      interfaceMarkFaces U hn M x ⊆ interfaceRgPatternFaces M P}) :
      (InterfaceGasRefMark U hn M x.1 ⊕ {v : InterfaceGasIntMark U hn M β x.1 //
        ∀ B ∈ v.1, interfaceWitnessEnlargement U β M B.1 ⊆ interfaceRgPatternFaces M P}) ≃
      (InterfaceGasRefMark U hn N (el x).1 ⊕ {v : InterfaceGasIntMark U hn N β (el x).1 //
        ∀ B ∈ v.1, interfaceWitnessEnlargement U β N B.1 ⊆ interfaceRgPatternFaces N P}) :=
    (r x).choose.sumCongr (w x).choose
  let em : InterfaceGasEligibleMark U hn M β (interfaceRgPatternFaces M P) ≃
      InterfaceGasEligibleMark U hn N β (interfaceRgPatternFaces N P) :=
    Equiv.sigmaCongr el fibres
  refine ⟨ec, em, fun B => ⟨(hc B).1, (hc B).2.1, (hc B).2.2.1, (hc B).2.2.2.1⟩,
    fun _ => rfl, ?_, ?_, ?_⟩
  · intro a
    change interfaceMarkFaces U hn N (el a.1).1 = (interfaceMarkFaces U hn M a.1.1).image shift
    exact interfaceRgActualReference_markFaces_of_alignment U hn M N P K hK a.1.1 a.1.2
  · intro x p
    refine ⟨(r x).choose p, rfl, ?_⟩
    exact fun l => (r x).choose_spec β t p l
  · intro x v B
    exact ⟨(w x).choose v, rfl, (w x).choose_spec v B⟩

end
end TiltedIsing.Impl.RG
