-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleDiagonalComponents
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAnchor
import TiltedIsing.Impl.Interface.InterfacePerturbedGroupListEquiv

/-! # Interaction marks in diagonally aligned reference windows -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical symmDiff

noncomputable section

/-- A supported interaction mark transports its required components and every
multiplicity weight along the common alignment shift. -/
theorem interfaceRgActualReference_interactionWeight_of_alignment :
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
        ∀ (g : (interfaceMarkedGasData U hn M β t).Config),
          (interfaceMarkedGasData U hn M β t).Valid g →
          (interfaceMarkedGasData U hn M β t).pattern g ⊆ interfaceRgPatternFaces M P →
        ∀ (x : InterfaceContactLabelOf U hn M) (v : InterfaceGasIntMark U hn M β x),
          Sum.inr ⟨x, Sum.inr v⟩ ∈ g.support →
        let y := interfaceMarkedGas_shiftLabelEquiv U hn M N (K,K,K) x
        ∃ (f : InterfaceGasComp M → InterfaceGasComp N) (w : InterfaceGasIntMark U hn N β y),
          Set.InjOn f ↑v.1 ∧ w.1 = v.1.image f ∧
          (∀ B ∈ v.1, InterfaceRgDiagonalComponentMatch K B (f B)) ∧
          (∀ B ∈ v.1, interfaceWitnessEnlargement U β N (f B).1 =
            (interfaceWitnessEnlargement U β M B.1).image (fun q : InterfaceFaceOf n Θ₁ Θ₂ =>
              ((q.1.1 + QuotientAddGroup.mk (K,K,K), q.1.2), q.2))) ∧
          ∀ l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inr v⟩) l =
            (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨y, Sum.inr w⟩) l := by
  obtain ⟨β₀, hβ₀⟩ := interfaceRgActualReference_componentContactChange_of_alignment
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t P hM hN hsys K hK g hvalid hg x v hv y
  let shiftBond := Equiv.prodCongr (Equiv.addRight (QuotientAddGroup.mk (K,K,K) :
    PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) (Equiv.refl (Fin 3))
  let shiftFace := Equiv.prodCongr shiftBond (Equiv.refl Bool)
  let shiftPlaquette := (interfacePhysicalPlaquetteEquiv U hn M.1 M.2).symm.trans
    (shiftBond.trans (interfacePhysicalPlaquetteEquiv U hn N.1 N.2))
  have hshift (q : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) :
      shiftPlaquette (interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q) =
        interfacePhysicalPlaquetteEquiv U hn N.1 N.2 (shiftBond q) := by
    simp only [shiftPlaquette, Equiv.trans_apply, Equiv.symm_apply_apply]
  have hV (B : InterfaceGasComp M) (hB : B ∈ v.1) : Sum.inl B ∈ g.support :=
    Finsupp.mem_support_iff.mpr (hvalid.2.2 _ (Finsupp.mem_support_iff.mp hv) B hB)
  have transport (B : ↥v.1) := hβ₀ U β hβ hn M N t P hM hN hsys K hK g hg B.1 (hV B.1 B.2)
  obtain ⟨B₀, hB₀⟩ := v.2.1
  let f (B : InterfaceGasComp M) : InterfaceGasComp N :=
    if h : B ∈ v.1 then (transport ⟨B, h⟩).choose else (transport ⟨B₀, hB₀⟩).choose
  have hD (B : InterfaceGasComp M) (hB : B ∈ v.1) :
      interfaceExpandedComponentPattern N (f B).1 = (interfaceExpandedComponentPattern M B.1).image shiftFace ∧
      interfaceWitnessEnlargement U β N (f B).1 = (interfaceWitnessEnlargement U β M B.1).image shiftFace ∧
      (∀ p, shiftPlaquette p ∈ interfaceCompChange U hn N (f B) ↔ p ∈ interfaceCompChange U hn M B) ∧
      InterfaceRgDiagonalComponentMatch K B (f B) := by
    have hf : f B = (transport ⟨B, hB⟩).choose := dif_pos hB
    rw [hf]
    obtain ⟨e, he, ha, hpattern, _, hfoot, hcontact⟩ := (transport ⟨B, hB⟩).choose_spec
    refine ⟨hpattern, hfoot, ?_, InterfaceRgDiagonalComponentMatch.of_map e he ha⟩
    intro p
    obtain ⟨q, rfl⟩ := (interfacePhysicalPlaquetteEquiv U hn M.1 M.2).surjective p
    rw [hshift]
    exact hcontact q
  have hinj : Set.InjOn f ↑v.1 := by
    intro B hB C hC h
    by_contra hne
    have hd := hvalid.2.1 B C (Finsupp.mem_support_iff.mp (hV B hB))
      (Finsupp.mem_support_iff.mp (hV C hC)) hne
    change Disjoint (interfaceExpandedComponentPattern M B.1) (interfaceExpandedComponentPattern M C.1) at hd
    rw [← Finset.disjoint_image shiftFace.injective, ← (hD B hB).1, ← (hD C hC).1, h] at hd
    obtain ⟨a, ha⟩ := C.2.1
    obtain ⟨q, hq⟩ := interfacePerturbedExpandedPattern_nonempty a
    have hqC : q ∈ interfaceExpandedComponentPattern M C.1 := Finset.mem_biUnion.mpr ⟨a, ha, hq⟩
    have hqf : shiftFace q ∈ interfaceExpandedComponentPattern N (f C).1 := by
      rw [(hD C hC).1]
      exact Finset.mem_image_of_mem _ hqC
    exact Finset.disjoint_left.mp hd hqf hqf
  have hx : interfaceMarkFaces U hn M x ⊆ interfaceRgPatternFaces M P := by
    intro q hq
    apply hg
    simp only [GasData.pattern, Finset.mem_biUnion]
    exact ⟨Sum.inr ⟨x, Sum.inr v⟩, hv, hq⟩
  have hy := interfaceRgActualReference_markFaces_of_alignment U hn M N P K hK x hx
  have hmarks := interfaceRgActualReference_markCarrier_of_alignment U hn M N P K hK
  have hcarrier (p) : shiftPlaquette p ∈ U.family.carrier (interfacePhysicalContactWorld U hn N.1) y ↔
      p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M.1) x := by
    obtain ⟨q, rfl⟩ := (interfacePhysicalPlaquetteEquiv U hn M.1 M.2).surjective p
    rw [hshift]
    exact interfaceMarkedGas_shiftLabelEquiv_carrier U hn M N (K,K,K) x q
  have href (p) :
      p ∈ interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x ↔
      shiftPlaquette p ∈ interfaceInputReferenceCarrier (φ := interfaceReferenceSurface N) U hn N.1 N.2 y := by
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := interfaceRefCarrier_face_mem_markFaces U hn M x p hp
      rw [hshift]
      exact (hmarks x q (hx hq)).mp hp
    · intro hp
      obtain ⟨r, hr, hrp⟩ := interfaceRefCarrier_face_mem_markFaces U hn N y (shiftPlaquette p) hp
      rw [hy] at hr
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
      have he : interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q.1 = p :=
        shiftPlaquette.injective ((hshift q.1).trans hrp)
      rw [← he]
      exact (hmarks x q (hx hq)).mpr (hrp.symm ▸ hp)
  have hcontact (T : Finset (InterfaceGasComp M)) (hT : T ⊆ v.1) :
      interfaceCompContact U hn M x T = interfaceCompContact U hn N y (T.image f) := by
    have hreference (p) (hp : p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M.1) x) :
        shiftPlaquette p ∈ interfacePhysicalContactFaces U hn N.1 N.2 (interfaceReferenceSurface N) ↔
        p ∈ interfacePhysicalContactFaces U hn M.1 M.2 (interfaceReferenceSurface M) := by
      have h := (href p).symm
      simpa only [interfaceInputReferenceCarrier, Finset.mem_inter, hp, (hcarrier p).mpr hp, and_true] using h
    have htoggle (p) : shiftPlaquette p ∈ (T.image f).biUnion (interfaceCompChange U hn N) ↔
        p ∈ T.biUnion (interfaceCompChange U hn M) := by
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨B, hB, rfl⟩, hp⟩
        exact ⟨B, hB, ((hD B (hT hB)).2.2.1 p).mp hp⟩
      · rintro ⟨B, hB, hp⟩
        exact ⟨f B, ⟨B, hB, rfl⟩, ((hD B (hT hB)).2.2.1 p).mpr hp⟩
    unfold interfaceCompContact
    apply if_congr
    · constructor
      · rintro ⟨p, hp, hpc⟩
        exact ⟨shiftPlaquette p,
          by simpa only [interfaceCompToggled, Finset.mem_symmDiff, hreference p hpc, htoggle p] using hp,
          (hcarrier p).mpr hpc⟩
      · rintro ⟨p, hp, hpc⟩
        obtain ⟨q, rfl⟩ := shiftPlaquette.surjective p
        have hqc := (hcarrier q).mp hpc
        exact ⟨q,
          by simpa only [interfaceCompToggled, Finset.mem_symmDiff, hreference q hqc, htoggle q] using hp,
          hqc⟩
    · rfl
    · rfl
  have hmobius : interfaceCompMobius U hn M x v.1 =
      interfaceCompMobius U hn N y (v.1.image f) := by
    unfold interfaceCompMobius interfacePerturbedMobiusCoefficient
    rw [Finset.powerset_image, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro T hT
      have hsub := Finset.mem_powerset.mp hT
      rw [Finset.card_image_of_injOn hinj, Finset.card_image_of_injOn (hinj.mono hsub), ← hcontact T hsub]
    · exact Finset.image_injOn_powerset_of_injOn hinj
  let w : InterfaceGasIntMark U hn N β y := ⟨v.1.image f, v.2.1.image _, by
    intro C hC
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
    change ¬ Disjoint (interfaceWitnessEnlargement U β N (f B).1) (interfaceMarkFaces U hn N y)
    rw [(hD B hB).2.1, hy]
    change ¬ Disjoint ((interfaceWitnessEnlargement U β M B.1).image shiftFace)
      ((interfaceMarkFaces U hn M x).image shiftFace)
    rw [Finset.disjoint_image shiftFace.injective]
    exact v.2.2 B hB⟩
  refine ⟨f, w, hinj, rfl, (fun B hB => (hD B hB).2.2.2), (fun B hB => (hD B hB).2.1), ?_⟩
  intro l
  simp only [GasData.objWeight, interfaceMarkedGasData]
  change (_ * (interfaceCompMobius U hn M x v.1 : ℝ)) ^ l / _ =
    (_ * (interfaceCompMobius U hn N y (v.1.image f) : ℝ)) ^ l / _
  rw [hmobius, (interfaceMarkedGas_shiftLabelEquiv_weights U hn M N (K,K,K) t x).2.1]

end
end TiltedIsing.Impl.RG
