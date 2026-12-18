-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleDiagonalObjects
import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualRangeWeighted

/-! # Reindexing the marked gas on aligned reference windows -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical

noncomputable section

private theorem valid_iff_eligible
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (hg : ↑g.support ⊆ Set.range (interfaceGasEligibleObj U hn M β t (interfaceRgPatternFaces M P))) :
    let G := interfaceMarkedGasData U hn M β t
    let f := interfaceGasEligibleObj U hn M β t (interfaceRgPatternFaces M P)
    G.Valid g ↔
      (∀ B : InterfaceRgComponentsIn U β M P, g (Sum.inl B.1) ≤ 1) ∧
      (∀ B C : InterfaceRgComponentsIn U β M P,
        g (Sum.inl B.1) ≠ 0 → g (Sum.inl C.1) ≠ 0 → B ≠ C → G.compat B.1 C.1) ∧
      (∀ a (B : InterfaceRgComponentsIn U β M P),
        g (f a) ≠ 0 → interfaceGasObjectRequires G (f a) B.1 → g (Sum.inl B.1) ≠ 0) := by
  intro G f
  constructor
  · intro h
    refine ⟨fun B => h.1 B.1, ?_, ?_⟩
    · intro B C hB hC hne
      exact h.2.1 _ _ hB hC (fun he => hne (Subtype.ext he))
    · intro a B ha hB
      cases he : f a with
      | inl C => simp only [he, interfaceGasObjectRequires] at hB
      | inr m =>
        rw [he] at ha hB
        exact h.2.2 m ha B.1 hB
  · rintro ⟨h₁, h₂, h₃⟩
    have hsub (B : InterfaceGasComp M) (hB : g (Sum.inl B) ≠ 0) :
        interfaceWitnessEnlargement U β M B.1 ⊆ interfaceRgPatternFaces M P := by
      obtain ⟨a, ha⟩ := hg (Finsupp.mem_support_iff.mpr hB)
      cases a with
      | inl a =>
        have he : a.1 = B := Sum.inl.inj ha
        exact he ▸ a.2
      | inr a => cases ha
    refine ⟨?_, ?_, ?_⟩
    · intro B
      by_cases hB : g (Sum.inl B) = 0
      · simp [hB]
      · exact h₁ ⟨B, hsub B hB⟩
    · intro B C hB hC hne
      exact h₂ ⟨B, hsub B hB⟩ ⟨C, hsub C hC⟩ hB hC
        (fun he => hne (congrArg Subtype.val he))
    · intro m hm B hB
      obtain ⟨a, ha⟩ := hg (Finsupp.mem_support_iff.mpr hm)
      change f a = Sum.inr m at ha
      have hreq : interfaceGasObjectRequires G (f a) B := by rw [ha]; exact hB
      have hsubB : interfaceWitnessEnlargement U β M B.1 ⊆ interfaceRgPatternFaces M P := by
        rcases a with C | ⟨x, p | v⟩
        · exact False.elim hreq
        · exact (Finset.notMem_empty _ hreq).elim
        · exact v.2 B hreq
      have hmem : g (f a) ≠ 0 := by rwa [ha]
      exact h₃ a ⟨B, hsubB⟩ hmem hreq

/-- Aligned actual gas patterns have equal signed coefficients and separate thin and fat
envelopes, including noncontractible patterns and tori below the witness cutoff. -/
theorem interfaceRgActualReference_coeff_envelope_parts_eq :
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
        (interfaceMarkedGasData U hn M β t).coeff (interfaceRgPatternFaces M P) =
          (interfaceMarkedGasData U hn N β t).coeff (interfaceRgPatternFaces N P) ∧
        (interfaceMarkedGasData U hn M β t).envelope (interfaceRgPatternFaces M P) =
          (interfaceMarkedGasData U hn N β t).envelope (interfaceRgPatternFaces N P) ∧
        ∀ Bc c' d,
          interfaceGasThinEnvelope U hn M β t Bc c' d (interfaceRgPatternFaces M P) =
            interfaceGasThinEnvelope U hn N β t Bc c' d (interfaceRgPatternFaces N P) ∧
          interfaceGasFatEnvelope U hn M β t Bc c' d (interfaceRgPatternFaces M P) =
            interfaceGasFatEnvelope U hn N β t Bc c' d (interfaceRgPatternFaces N P) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceRgActualReference_eligibleObjectsEquiv_of_alignment
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t P hM hN hs
  obtain ⟨K, hK⟩ := interfaceRgActualReference_faceWindow_alignment M N P hM hN
  obtain ⟨ec, em, hcompat, hfoot, hreq, hmass, hweight⟩ := hβ₀ U β hβ hn M N t P hM hN hs K hK
  let G := interfaceMarkedGasData U hn M β t
  let H := interfaceMarkedGasData U hn N β t
  let Pₘ := interfaceRgPatternFaces M P
  let Pₙ := interfaceRgPatternFaces N P
  let f := interfaceGasEligibleObj U hn M β t Pₘ
  let k := interfaceGasEligibleObj U hn N β t Pₙ
  let A := Set.range f
  let B := Set.range k
  let ef := Equiv.ofInjective f (interfaceGasEligibleObj_injective U hn M β t Pₘ)
  let ek := Equiv.ofInjective k (interfaceGasEligibleObj_injective U hn N β t Pₙ)
  let e := ec.sumCongr em
  let E := ef.symm.trans (e.trans ek)
  let shift := Equiv.prodCongr (Equiv.prodCongr
    (Equiv.addRight (QuotientAddGroup.mk (K,K,K) :
      PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) (Equiv.refl (Fin 3)))
    (Equiv.refl Bool)
  let F := supportedConfigEquiv A B E
  have he (a) : E (ef a) = ek (e a) := by simp [E]
  have hcount (c : {c : G.Config // ↑c.support ⊆ A}) (a) :
      (F c).1 (k (e a)) = c.1 (f a) := by
    have h := supportedConfigEquiv_apply A B E c (ef a)
    rw [he] at h
    exact h
  have hshift : Pₙ = Pₘ.image shift := by
    apply Finset.coe_injective
    rw [Finset.coe_image]
    exact interfaceRgActualReference_decodedFaces_of_alignment M N P K hK
  have hvalid (c : {c : G.Config // ↑c.support ⊆ A}) : G.Valid c.1 ↔ H.Valid (F c).1 := by
    have hm := valid_iff_eligible U hn M β t P c.1 c.2
    have hn' := valid_iff_eligible U hn N β t P (F c).1 (F c).2
    dsimp only at hm hn'
    rw [hm, hn']
    have hcompCount (b : InterfaceRgComponentsIn U β M P) :
        (F c).1 (Sum.inl (ec b).1) = c.1 (Sum.inl b.1) :=
      hcount c (Sum.inl b)
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      refine ⟨?_, ?_, ?_⟩
      · intro D
        obtain ⟨b, rfl⟩ := ec.surjective D
        rw [hcompCount]
        exact h₁ b
      · intro D C
        obtain ⟨d, rfl⟩ := ec.surjective D
        obtain ⟨b, rfl⟩ := ec.surjective C
        rw [hcompCount, hcompCount, ec.injective.ne_iff, ← hcompat]
        exact h₂ _ _
      · intro a D
        obtain ⟨a, rfl⟩ := e.surjective a
        obtain ⟨d, rfl⟩ := ec.surjective D
        rw [hcount, ← hreq, hcompCount]
        exact h₃ _ _
    · rintro ⟨h₁, h₂, h₃⟩
      refine ⟨fun b => ?_, fun b d => ?_, fun a b => ?_⟩
      · simpa only [hcompCount] using h₁ (ec b)
      · simpa only [hcompCount, ec.injective.ne_iff, ← hcompat] using h₂ (ec b) (ec d)
      · intro ha hr
        have hta : (F c).1 (k (e a)) ≠ 0 := by rwa [hcount]
        have htr : interfaceGasObjectRequires H (k (e a)) (ec b).1 := (hreq a b).mp hr
        have hh := h₃ (e a) (ec b) hta htr
        rwa [hcompCount] at hh
  have hGroup (c : {c : G.Config // ↑c.support ⊆ A}) :
      IsGroup G.ov c.1 ↔ IsGroup H.ov (F c).1 := by
    apply isGroup_supportedConfigEquiv
    intro a b
    obtain ⟨a, rfl⟩ := ef.surjective a
    obtain ⟨b, rfl⟩ := ef.surjective b
    rw [he, he]
    change (¬ Disjoint (G.foot (f a)) (G.foot (f b))) ↔
      (¬ Disjoint (H.foot (k (e a))) (H.foot (k (e b))))
    rw [hfoot, hfoot]
    change (¬ Disjoint (G.foot (f a)) (G.foot (f b))) ↔
      (¬ Disjoint ((G.foot (f a)).image shift) ((G.foot (f b)).image shift))
    rw [Finset.disjoint_image shift.injective]
  have hPattern (c : {c : G.Config // ↑c.support ⊆ A}) :
      H.pattern (F c).1 = (G.pattern c.1).image shift := by
    ext q
    simp only [GasData.pattern, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨o, ho, hq⟩
      let b : B := ⟨o, (F c).2 ho⟩
      obtain ⟨a, ha⟩ := ef.surjective (E.symm b)
      have hb : E (ef a) = b := (congrArg E ha).trans (E.apply_symm_apply b)
      rw [he] at hb
      have hobj : k (e a) = o := congrArg Subtype.val hb
      rw [← hobj, hfoot] at hq
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      have hmem := (supportedConfigEquiv_mem_support A B E c (ef a)).mp
      rw [he, hb] at hmem
      exact ⟨r, ⟨f a, hmem ho, hr⟩, rfl⟩
    · rintro ⟨r, ⟨o, ho, hr⟩, rfl⟩
      obtain ⟨a, rfl⟩ := c.2 ho
      refine ⟨k (e a), ?_, ?_⟩
      · have h := (supportedConfigEquiv_mem_support A B E c (ef a)).mpr ho
        rwa [he] at h
      · rw [hfoot]
        exact Finset.mem_image_of_mem _ hr
  let F' := F.subtypeEquiv (p := fun c => G.Valid c.1 ∧ IsGroup G.ov c.1 ∧ G.pattern c.1 = Pₘ)
    (q := fun c => H.Valid c.1 ∧ IsGroup H.ov c.1 ∧ H.pattern c.1 = Pₙ)
    (fun c => and_congr (hvalid c) (and_congr (hGroup c) (by
      rw [hPattern, hshift]
      exact (Finset.image_inj shift.injective).symm)))
  let eGroups := (interfaceMarkedGas_validGroups_supportedEquiv U hn M β t Pₘ).trans
    (F'.trans (interfaceMarkedGas_validGroups_supportedEquiv U hn N β t Pₙ).symm)
  have hW (a : {g : G.GroupsAt Pₘ // G.Valid g.1}) :
      G.weight a.1.1 = H.weight (eGroups a).1.1 := by
    let c := (interfaceMarkedGas_validGroups_supportedEquiv U hn M β t Pₘ) a
    have hv : G.Valid c.1.1 := c.2.1
    have hV := (hvalid c.1).mp hv
    change G.weight c.1.1 = H.weight (F c.1).1
    rw [GasData.weight, GasData.weight, if_pos hv, if_pos hV]
    unfold Finsupp.prod
    refine Finset.prod_bij' (fun o ho => (E ⟨o, c.1.2 ho⟩).1)
      (fun o ho => (E.symm ⟨o, (F c.1).2 ho⟩).1) ?_ ?_ ?_ ?_ ?_
    · intro o ho
      exact (supportedConfigEquiv_mem_support A B E c.1 ⟨o, c.1.2 ho⟩).mpr ho
    · intro o ho
      apply (supportedConfigEquiv_mem_support A B E c.1 (E.symm ⟨o, (F c.1).2 ho⟩)).mp
      rw [E.apply_symm_apply]
      exact ho
    · intros
      simp
    · intros
      simp
    · intro o ho
      obtain ⟨a, ha⟩ := ef.surjective (⟨o, c.1.2 ho⟩ : A)
      rw [← ha, he]
      change G.objWeight o (c.1.1 o) = H.objWeight (k (e a)) ((F c.1).1 (k (e a)))
      rw [hcount]
      have hval : f a = o := congrArg Subtype.val ha
      rw [← hval]
      have hmem : f a ∈ c.1.1.support := by rwa [hval]
      exact hweight c.1.1 hv c.2.2.2.le a hmem _
  have hsum (D : GasData (InterfaceFaceOf n Θ₁ Θ₂)) (Q) :
      D.coeff Q = ∑' a : {a : D.GroupsAt Q // D.Valid a.1}, D.weight a.1.1 := by
    unfold GasData.coeff
    refine Eq.trans ?_ (tsum_subtype {a : D.GroupsAt Q | D.Valid a.1} (fun a => D.weight a.1)).symm
    apply tsum_congr
    intro a
    by_cases ha : D.Valid a.1 <;> simp [ha, GasData.weight]
  have habs (D : GasData (InterfaceFaceOf n Θ₁ Θ₂)) (Q) :
      D.envelope Q = ∑' a : {a : D.GroupsAt Q // D.Valid a.1}, D.absWeight a.1.1 := by
    unfold GasData.envelope
    refine Eq.trans ?_ (tsum_subtype {a : D.GroupsAt Q | D.Valid a.1} (fun a => D.absWeight a.1)).symm
    apply tsum_congr
    intro a
    by_cases ha : D.Valid a.1 <;> simp [ha, GasData.weight, GasData.absWeight]
  have thin (Bc c' d : ℝ) (a : {g : G.GroupsAt Pₘ // G.Valid g.1}) :
      interfaceGasIsThin U hn M β t Bc c' d a.1.1 ↔
        interfaceGasIsThin U hn N β t Bc c' d (eGroups a).1.1 := by
    let c := (interfaceMarkedGas_validGroups_supportedEquiv U hn M β t Pₘ) a
    let fM := fun o => interfaceGasObjSize U hn M β Bc o + c' * interfaceGasObjMark U hn M β o
    let fN := fun o => interfaceGasObjSize U hn N β Bc o + c' * interfaceGasObjMark U hn N β o
    change d * ((G.pattern c.1.1).card : ℝ) ≤ ∑ o ∈ c.1.1.support, fM o ↔
      d * ((H.pattern (F c.1).1).card : ℝ) ≤ ∑ o ∈ (F c.1).1.support, fN o
    rw [hPattern, Finset.card_image_of_injective _ shift.injective]
    have hs : ∑ o ∈ c.1.1.support, fM o = ∑ o ∈ (F c.1).1.support, fN o := by
      refine Finset.sum_bij' (fun o ho => (E ⟨o, c.1.2 ho⟩).1)
        (fun o ho => (E.symm ⟨o, (F c.1).2 ho⟩).1) ?_ ?_ ?_ ?_ ?_
      · intro o ho
        exact (supportedConfigEquiv_mem_support A B E c.1 ⟨o, c.1.2 ho⟩).mpr ho
      · intro o ho
        apply (supportedConfigEquiv_mem_support A B E c.1 (E.symm ⟨o, (F c.1).2 ho⟩)).mp
        rw [E.apply_symm_apply]
        exact ho
      · intros
        simp
      · intros
        simp
      · intro o ho
        obtain ⟨a, ha⟩ := ef.surjective (⟨o, c.1.2 ho⟩ : A)
        rw [← ha, he]
        have hval : f a = o := congrArg Subtype.val ha
        rw [← hval]
        exact hmass Bc c' a
    rw [hs]
  have hparts (D : GasData (InterfaceFaceOf n Θ₁ Θ₂)) (Q)
      (p : D.Config → Prop) :
      (∑' a : D.GroupsAt Q, if p a.1 then D.absWeight a.1 else 0) =
        ∑' a : {a : D.GroupsAt Q // D.Valid a.1}, if p a.1.1 then D.absWeight a.1.1 else 0 := by
    refine Eq.trans ?_ (tsum_subtype {a : D.GroupsAt Q | D.Valid a.1}
      (fun a => if p a.1 then D.absWeight a.1 else 0)).symm
    apply tsum_congr
    intro a
    by_cases ha : D.Valid a.1 <;> simp [ha, GasData.weight, GasData.absWeight]
  refine ⟨?_, ?_, ?_⟩
  · change G.coeff Pₘ = H.coeff Pₙ
    rw [hsum, hsum, ← eGroups.tsum_eq]
    exact tsum_congr hW
  · change G.envelope Pₘ = H.envelope Pₙ
    rw [habs, habs, ← eGroups.tsum_eq]
    apply tsum_congr
    intro a
    change ENNReal.ofReal |G.weight a.1.1| = ENNReal.ofReal |H.weight (eGroups a).1.1|
    rw [hW]
  · intro Bc c' d
    have hw (a : {g : G.GroupsAt Pₘ // G.Valid g.1}) :
        G.absWeight a.1.1 = H.absWeight (eGroups a).1.1 := by
      unfold GasData.absWeight
      rw [hW]
    constructor
    · unfold interfaceGasThinEnvelope
      rw [hparts, hparts, ← eGroups.tsum_eq]
      apply tsum_congr
      intro a
      rw [thin Bc c' d a, hw]
    · have hfat (D : GasData (InterfaceFaceOf n Θ₁ Θ₂)) (Q)
          (p : D.Config → Prop) :
          (∑' a : D.GroupsAt Q, if p a.1 then 0 else D.absWeight a.1) =
            ∑' a : {a : D.GroupsAt Q // D.Valid a.1}, if p a.1.1 then 0 else D.absWeight a.1.1 := by
        refine Eq.trans ?_ (tsum_subtype {a : D.GroupsAt Q | D.Valid a.1}
          (fun a => if p a.1 then 0 else D.absWeight a.1)).symm
        apply tsum_congr
        intro a
        by_cases ha : D.Valid a.1 <;> simp [ha, GasData.weight, GasData.absWeight]
      unfold interfaceGasFatEnvelope
      rw [hfat, hfat, ← eGroups.tsum_eq]
      apply tsum_congr
      intro a
      rw [thin Bc c' d a, hw]

/-- Aligned actual gas patterns have the same signed coefficient and absolute
envelope at the witness scales, including noncontractible patterns. -/
theorem interfaceRgActualReference_coeff_envelope_eq :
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
        (interfaceMarkedGasData U hn M β t).coeff (interfaceRgPatternFaces M P) =
          (interfaceMarkedGasData U hn N β t).coeff (interfaceRgPatternFaces N P) ∧
        (interfaceMarkedGasData U hn M β t).envelope (interfaceRgPatternFaces M P) =
          (interfaceMarkedGasData U hn N β t).envelope (interfaceRgPatternFaces N P) := by
  obtain ⟨β₀, h⟩ := interfaceRgActualReference_coeff_envelope_parts_eq
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t P hM hN hs
  obtain ⟨hc, he, _⟩ := h U β hβ hn M N t P hM hN hs
  exact ⟨hc, he⟩

end
end TiltedIsing.Impl.RG
