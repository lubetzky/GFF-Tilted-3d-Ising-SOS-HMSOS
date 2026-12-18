-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualComponentWeights
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualMobius
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasObjectReindex

/-! # Local interaction-mark transport on a common reference patch -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- For an eligible label and component, the actual touching relation is
preserved by local component transport on a common reference patch. -/
theorem interfaceMarkedGas_localTouching_transport :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
        (x : InterfaceContactLabelOf U hn M) (B : InterfaceGasComp M)
        (hx : interfaceMarkFaces U hn M x ⊆ P)
        (hB : interfaceWitnessEnlargement U β M B.1 ⊆ P)
        (hM : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M))
        (hN : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        (InterfaceGasTouching U hn M β x B ↔
          InterfaceGasTouching U hn N β
            (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x)
            (interfaceMarkedGas_localComponentTransport U hn M N β t B (Set.Subset.trans hB hN))) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_localComponentTransport_footprint
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t P x B hx hB hM hN hsys
  have hM' : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    simpa only [interfacePositiveBudgetReferencePatch_coe] using hM
  have hN' : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface N).1 := by
    simpa only [interfacePositiveBudgetReferencePatch_coe] using hN
  unfold InterfaceGasTouching
  rw [← hβ₀ U β hβ hn M N t B (Set.Subset.trans hB hN) hsys,
    interfaceMarkedGas_actualMarkFaces_eq_commonPatch U hn M N x P hx hM' hN']

/-- The actual local component bijection preserves touching an eligible label,
its footprint and its multiplicity weight. -/
theorem interfaceMarkedGas_localComponentEquiv_touching :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
        (hM : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M))
        (hN : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ e : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆ P} ≃
            {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆ P},
          (∀ B, interfaceWitnessEnlargement U β M B.1.1 =
            interfaceWitnessEnlargement U β N (e B).1.1) ∧
          (∀ B l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inl B.1) l =
            (interfaceMarkedGasData U hn N β t).objWeight (Sum.inl (e B).1) l) ∧
          (∀ x, interfaceMarkFaces U hn M x ⊆ P → ∀ B,
            InterfaceGasTouching U hn M β x B.1 ↔
            InterfaceGasTouching U hn N β
              (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) (e B).1) := by
  obtain ⟨β₁, hβ₁⟩ := interfaceMarkedGas_localComponentTransport_footprint
  obtain ⟨β₂, hβ₂⟩ := interfaceMarkedGas_localTouching_transport
  refine ⟨max β₁ β₂, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t P hM hN hsys
  have hb₁ : β₁ ≤ β := le_trans (le_max_left _ _) hβ
  have hb₂ : β₂ ≤ β := le_trans (le_max_right _ _) hβ
  let f := fun B : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆ P} =>
    interfaceMarkedGas_localComponentTransport U hn M N β t B.1 (Set.Subset.trans B.2 hN)
  let r := fun B : {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆ P} =>
    interfaceMarkedGas_localComponentTransport U hn N M β t B.1 (Set.Subset.trans B.2 hM)
  have hf B : interfaceWitnessEnlargement U β M B.1.1 =
      interfaceWitnessEnlargement U β N (f B).1 :=
    hβ₁ U β hb₁ hn M N t B.1 _ hsys
  have hr B : interfaceWitnessEnlargement U β N B.1.1 =
      interfaceWitnessEnlargement U β M (r B).1 :=
    hβ₁ U β hb₁ hn N M t B.1 _ hsys
  refine ⟨{ toFun := fun B => ⟨f B, (hf B) ▸ B.2⟩
            invFun := fun B => ⟨r B, (hr B) ▸ B.2⟩
            left_inv := ?_
            right_inv := ?_ }, ?_, ?_, ?_⟩
  · intro B
    apply Subtype.ext
    exact interfaceMarkedGas_localComponentTransport_roundtrip U hn M N β t B.1
      (Set.Subset.trans B.2 hN) (Set.Subset.trans ((hf B) ▸ B.2) hM)
  · intro B
    apply Subtype.ext
    exact interfaceMarkedGas_localComponentTransport_roundtrip U hn N M β t B.1
      (Set.Subset.trans B.2 hM) (Set.Subset.trans ((hr B) ▸ B.2) hN)
  · exact hf
  · intro B l
    exact interfaceMarkedGas_localComponentTransport_objWeight U hn M N β t B.1 (Set.Subset.trans B.2 hN) l
  · intro x hx B
    exact hβ₂ U β hb₂ hn M N t P x B.1 hx B.2 hM hN hsys

/-- An eligible actual interaction mark transports to an eligible interaction
mark using the common-patch component bijection. -/
theorem interfaceMarkedGas_localInteraction_transport :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
        (hM : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M))
        (hN : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ e : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆ P} ≃
            {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆ P},
          ∀ (x : InterfaceContactLabelOf U hn M), interfaceMarkFaces U hn M x ⊆ P →
          ∀ (v : InterfaceGasIntMark U hn M β x)
            (hv : ∀ B ∈ v.1, interfaceWitnessEnlargement U β M B.1 ⊆ P),
          ∃ w : InterfaceGasIntMark U hn N β
            (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x),
            (∀ C ∈ w.1, interfaceWitnessEnlargement U β N C.1 ⊆ P) ∧
            ∀ C, C ∈ w.1 ↔ ∃ (B : InterfaceGasComp M) (hB : B ∈ v.1), C = (e ⟨B, hv B hB⟩).1 := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_localComponentEquiv_touching
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t P hM hN hsys
  obtain ⟨e, hf, hw, ht⟩ := hβ₀ U β hβ hn M N t P hM hN hsys
  refine ⟨e, ?_⟩
  intro x hx v hv
  let f : ↥v.1 → InterfaceGasComp N := fun B => (e ⟨B.1, hv B.1 B.2⟩).1
  refine ⟨⟨v.1.attach.image f, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := v.2.1
    exact ⟨f ⟨B, hB⟩, Finset.mem_image.mpr ⟨⟨B, hB⟩, Finset.mem_attach _ _, rfl⟩⟩
  · intro C hC
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hC
    exact (ht x hx ⟨B.1, hv B.1 B.2⟩).mp (v.2.2 B.1 B.2)
  · intro C hC
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hC
    exact (e ⟨B.1, hv B.1 B.2⟩).2
  · intro C
    simp only [Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨B, hB⟩
      exact ⟨B.1, B.2, hB.symm⟩
    · rintro ⟨B, hB, hC⟩
      exact ⟨⟨B, hB⟩, hC.symm⟩

/-- Every interaction mark occurring in a valid actual configuration is
eligible for the common-patch component transport. -/
theorem interfaceMarkedGas_actualInteraction_eligible_transport :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hM : (↑((interfaceMarkedGasData U hn M β t).pattern g) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M))
        (hN : (↑((interfaceMarkedGasData U hn M β t).pattern g) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ e : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g} ≃
            {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g},
          ∀ (x : InterfaceContactLabelOf U hn M) (v : InterfaceGasIntMark U hn M β x),
          Sum.inr ⟨x, Sum.inr v⟩ ∈ g.support →
          ∃ w : InterfaceGasIntMark U hn N β
            (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x),
            (∀ C ∈ w.1, interfaceWitnessEnlargement U β N C.1 ⊆
              (interfaceMarkedGasData U hn M β t).pattern g) ∧
            ∀ C ∈ w.1, ∃ (B : InterfaceGasComp M) (hB : B ∈ v.1)
              (hBP : interfaceWitnessEnlargement U β M B.1 ⊆
                (interfaceMarkedGasData U hn M β t).pattern g), C = (e ⟨B, hBP⟩).1 := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_localInteraction_transport
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hM hN hsys
  obtain ⟨e, he⟩ := hβ₀ U β hβ hn M N t _ hM hN hsys
  refine ⟨e, ?_⟩
  intro x v hm
  have hx : interfaceMarkFaces U hn M x ⊆ (interfaceMarkedGasData U hn M β t).pattern g := by
    simpa only [GasData.foot, interfaceMarkedGasData] using
      (interfaceMarkedGasData U hn M β t).foot_subset_pattern g (Sum.inr ⟨x, Sum.inr v⟩) hm
  have hv : ∀ B ∈ v.1, interfaceWitnessEnlargement U β M B.1 ⊆
      (interfaceMarkedGasData U hn M β t).pattern g := by
    intro B hB
    exact interfaceMarkedGas_actualRequiredComponent_footprint_subset U hn M β t g hg x v hm B hB
  obtain ⟨w, hw, hmap⟩ := he x hx v hv
  refine ⟨w, hw, ?_⟩
  intro C hC
  obtain ⟨B, hB, hEq⟩ := (hmap C).mp hC
  exact ⟨B, hB, hv B hB, hEq⟩

/-- A transported occurring interaction mark retains its weight, and its
components are precisely the locally transported original components. -/
theorem interfaceMarkedGas_actualInteraction_local_objWeight_transport :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (x : InterfaceContactLabelOf U hn M) (v : InterfaceGasIntMark U hn M β x)
        (hm : Sum.inr ⟨x, Sum.inr v⟩ ∈ g.support)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ w : InterfaceGasIntMark U hn N β
          (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x),
          (∀ C, C ∈ w.1 ↔ ∃ B ∈ v.1, ∃ hB : interfaceWitnessEnlargement U β M B.1 ⊆
            interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N),
            C = interfaceMarkedGas_localComponentTransport U hn M N β t B hB) ∧
          ∀ l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inr v⟩) l =
            (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨_, Sum.inr w⟩) l := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualInteraction_objWeight_transport
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg x v hm hpatch hsys
  obtain ⟨w, hw, hweight⟩ := hβ₀ U β hβ hn M N t g hg x v hm hpatch hsys
  refine ⟨w, ?_, hweight⟩
  intro C
  rw [hw C]
  constructor
  · rintro ⟨B, hB, hs, rfl⟩
    let hp := Set.Subset.trans
      (interfaceMarkedGas_actualRequiredComponent_footprint_subset U hn M β t g hg x v hm B hB) hpatch
    exact ⟨B, hB, hp, interfaceMarkedGas_actualComponentTransport_eq_local U hn M N β t g B hs hpatch hp⟩
  · rintro ⟨B, hB, hp, hC⟩
    have hs : Sum.inl B ∈ g.support := by
      apply Finsupp.mem_support_iff.mpr
      exact hg.2.2 ⟨x, Sum.inr v⟩ (Finsupp.mem_support_iff.mp hm) B hB
    exact ⟨B, hB, hs, hC.trans (interfaceMarkedGas_actualComponentTransport_eq_local U hn M N β t g B hs hpatch hp).symm⟩

/-- An occurring interaction mark has a unique transported component set under
    the common-patch component equivalence. -/
theorem interfaceMarkedGas_actualInteraction_transport_unique :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hM : (↑((interfaceMarkedGasData U hn M β t).pattern g) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M))
        (hN : (↑((interfaceMarkedGasData U hn M β t).pattern g) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ e : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g} ≃
            {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g},
          ∀ (x : InterfaceContactLabelOf U hn M) (v : InterfaceGasIntMark U hn M β x),
          Sum.inr ⟨x, Sum.inr v⟩ ∈ g.support →
          ∃! w : InterfaceGasIntMark U hn N β
            (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x),
            ∀ C, C ∈ w.1 ↔ ∃ (B : InterfaceGasComp M) (hB : B ∈ v.1)
              (hBP : interfaceWitnessEnlargement U β M B.1 ⊆
                (interfaceMarkedGasData U hn M β t).pattern g), C = (e ⟨B, hBP⟩).1 := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_localInteraction_transport
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hM hN hsys
  obtain ⟨e, he⟩ := hβ₀ U β hβ hn M N t _ hM hN hsys
  refine ⟨e, ?_⟩
  intro x v hm
  have hx : interfaceMarkFaces U hn M x ⊆ (interfaceMarkedGasData U hn M β t).pattern g := by
    simpa only [GasData.foot, interfaceMarkedGasData] using
      (interfaceMarkedGasData U hn M β t).foot_subset_pattern g (Sum.inr ⟨x, Sum.inr v⟩) hm
  have hv : ∀ B ∈ v.1, interfaceWitnessEnlargement U β M B.1 ⊆
      (interfaceMarkedGasData U hn M β t).pattern g := by
    intro B hB
    exact interfaceMarkedGas_actualRequiredComponent_footprint_subset U hn M β t g hg x v hm B hB
  obtain ⟨w, hw, hmap⟩ := he x hx v hv
  have hmemb : ∀ C, C ∈ w.1 ↔ ∃ (B : InterfaceGasComp M) (hB : B ∈ v.1)
      (hBP : interfaceWitnessEnlargement U β M B.1 ⊆
        (interfaceMarkedGasData U hn M β t).pattern g), C = (e ⟨B, hBP⟩).1 := by
    intro C
    rw [hmap C]
    constructor
    · rintro ⟨B, hB, hC⟩
      exact ⟨B, hB, hv B hB, hC⟩
    · rintro ⟨B, hB, hBP, hC⟩
      exact ⟨B, hB, hC⟩
  refine ⟨w, hmemb, ?_⟩
  intro w' hw'
  apply Subtype.ext
  apply Finset.ext
  intro C
  exact (hw' C).trans (hmemb C).symm

/-- The transported component set determines an occurring interaction mark. -/
theorem interfaceMarkedGas_actualInteraction_transport_injective :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hM : (↑((interfaceMarkedGasData U hn M β t).pattern g) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M))
        (hN : (↑((interfaceMarkedGasData U hn M β t).pattern g) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ e : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g} ≃
            {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g},
          ∀ (x : InterfaceContactLabelOf U hn M) (v v' : InterfaceGasIntMark U hn M β x),
          Sum.inr ⟨x, Sum.inr v⟩ ∈ g.support →
          Sum.inr ⟨x, Sum.inr v'⟩ ∈ g.support →
          ∀ w : InterfaceGasIntMark U hn N β
            (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x),
          (∀ C, C ∈ w.1 ↔ ∃ (B : InterfaceGasComp M) (hB : B ∈ v.1)
            (hBP : interfaceWitnessEnlargement U β M B.1 ⊆
              (interfaceMarkedGasData U hn M β t).pattern g), C = (e ⟨B, hBP⟩).1) →
          (∀ C, C ∈ w.1 ↔ ∃ (B : InterfaceGasComp M) (hB : B ∈ v'.1)
            (hBP : interfaceWitnessEnlargement U β M B.1 ⊆
              (interfaceMarkedGasData U hn M β t).pattern g), C = (e ⟨B, hBP⟩).1) → v = v' := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualInteraction_transport_unique
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hM hN hsys
  obtain ⟨e, he⟩ := hβ₀ U β hβ hn M N t g hg hM hN hsys
  refine ⟨e, ?_⟩
  intro x v v' hm hm' w hw hw'
  apply Subtype.ext
  apply Finset.ext
  intro B
  constructor
  · intro hB
    have hBP := interfaceMarkedGas_actualRequiredComponent_footprint_subset U hn M β t g hg x v hm B hB
    have hmem : (e ⟨B, hBP⟩).1 ∈ w.1 := (hw _).2 ⟨B, hB, hBP, rfl⟩
    obtain ⟨B', hB', hBP', hEq⟩ := (hw' _).1 hmem
    have : B = B' := congrArg Subtype.val (e.injective (Subtype.ext hEq))
    simpa [this] using hB'
  · intro hB
    have hBP := interfaceMarkedGas_actualRequiredComponent_footprint_subset U hn M β t g hg x v' hm' B hB
    have hmem : (e ⟨B, hBP⟩).1 ∈ w.1 := (hw' _).2 ⟨B, hB, hBP, rfl⟩
    obtain ⟨B', hB', hBP', hEq⟩ := (hw _).1 hmem
    have : B = B' := congrArg Subtype.val (e.injective (Subtype.ext hEq))
    simpa [this] using hB'

/-- For an occurring mark, membership is preserved and reflected by the actual
common-patch component equivalence. -/
theorem interfaceMarkedGas_actualInteraction_transport_membership :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hM : (↑((interfaceMarkedGasData U hn M β t).pattern g) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M))
        (hN : (↑((interfaceMarkedGasData U hn M β t).pattern g) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ e : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g} ≃
            {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g},
          ∀ (x : InterfaceContactLabelOf U hn M) (v : InterfaceGasIntMark U hn M β x),
          Sum.inr ⟨x, Sum.inr v⟩ ∈ g.support →
          ∃ w : InterfaceGasIntMark U hn N β
            (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x),
          ∀ B, B.1 ∈ v.1 ↔ (e B).1 ∈ w.1 := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualInteraction_transport_unique
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hM hN hsys
  obtain ⟨e, he⟩ := hβ₀ U β hβ hn M N t g hg hM hN hsys
  refine ⟨e, ?_⟩
  intro x v hm
  obtain ⟨w, hw, _⟩ := he x v hm
  refine ⟨w, ?_⟩
  intro B
  constructor
  · intro hB
    exact (hw _).2 ⟨B.1, hB, B.2, rfl⟩
  · intro hB
    obtain ⟨B', hB', hBP, hEq⟩ := (hw _).1 hB
    have h : B.1 = B' := congrArg Subtype.val (e.injective (Subtype.ext hEq))
    simpa [h] using hB'

/-- The weight-preserving transport also reflects membership of every local
component, including components not required by the original mark. -/
theorem interfaceMarkedGas_actualInteraction_weight_membership_transport :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (x : InterfaceContactLabelOf U hn M) (v : InterfaceGasIntMark U hn M β x)
        (hm : Sum.inr ⟨x, Sum.inr v⟩ ∈ g.support)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ w : InterfaceGasIntMark U hn N β
          (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x),
          (∀ (B : InterfaceGasComp M) (hB : interfaceWitnessEnlargement U β M B.1 ⊆
            interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
            B ∈ v.1 ↔ interfaceMarkedGas_localComponentTransport U hn M N β t B hB ∈ w.1) ∧
          ∀ l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inr v⟩) l =
            (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨_, Sum.inr w⟩) l := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualInteraction_local_objWeight_transport
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg x v hm hpatch hsys
  obtain ⟨w, hw, hweight⟩ := hβ₀ U β hβ hn M N t g hg x v hm hpatch hsys
  refine ⟨w, ?_, hweight⟩
  intro B hB
  constructor
  · intro hv
    exact (hw _).2 ⟨B, hv, hB, rfl⟩
  · intro hv
    obtain ⟨C, hC, hCp, heq⟩ := (hw _).1 hv
    have hBC : B = C := interfaceMarkedGas_localComponentTransport_injective
      U hn M N β t B C hB hCp heq
    simpa [hBC] using hC

/-- An occurring interaction mark is recovered from its transported mark by
pulling the transported components back along the common-patch equivalence. -/
theorem interfaceMarkedGas_actualInteraction_transport_inverse :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hM : (↑((interfaceMarkedGasData U hn M β t).pattern g) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M))
        (hN : (↑((interfaceMarkedGasData U hn M β t).pattern g) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ e : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g} ≃
            {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g},
          ∀ (x : InterfaceContactLabelOf U hn M) (v : InterfaceGasIntMark U hn M β x),
          Sum.inr ⟨x, Sum.inr v⟩ ∈ g.support →
          ∃ w : InterfaceGasIntMark U hn N β
            (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x),
          ∀ C, C.1 ∈ w.1 ↔ (e.symm C).1 ∈ v.1 := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualInteraction_transport_membership
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hM hN hsys
  obtain ⟨e, he⟩ := hβ₀ U β hβ hn M N t g hg hM hN hsys
  refine ⟨e, ?_⟩
  intro x v hm
  obtain ⟨w, hw⟩ := he x v hm
  refine ⟨w, ?_⟩
  intro C
  simpa using (hw (e.symm C)).symm

/-- The original reference-patch condition for inverse interaction-mark
transport follows from the actual gas pattern. -/
theorem interfaceMarkedGas_actualInteraction_inverse_on_pattern :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hN : (↑((interfaceMarkedGasData U hn M β t).pattern g) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ e : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g} ≃
            {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g},
          ∀ (x : InterfaceContactLabelOf U hn M) (v : InterfaceGasIntMark U hn M β x),
          Sum.inr ⟨x, Sum.inr v⟩ ∈ g.support →
          ∃ w : InterfaceGasIntMark U hn N β
            (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x),
          ∀ C, C.1 ∈ w.1 ↔ (e.symm C).1 ∈ v.1 := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualInteraction_transport_inverse
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hN hsys
  apply hβ₀ U β hβ hn M N t g hg
  · exact_mod_cast interfaceMarkedGas_pattern_subset_patch U hn M β t g
  · exact hN
  · exact hsys

/-- For an actual gas pattern, the original reference-patch hypothesis of
component, weight and touching transport is automatic. -/
theorem interfaceMarkedGas_actualComponentEquiv_touching :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hN : (↑((interfaceMarkedGasData U hn M β t).pattern g) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ e : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g} ≃
            {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g},
          (∀ B, interfaceWitnessEnlargement U β M B.1.1 =
            interfaceWitnessEnlargement U β N (e B).1.1) ∧
          (∀ B l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inl B.1) l =
            (interfaceMarkedGasData U hn N β t).objWeight (Sum.inl (e B).1) l) ∧
          (∀ x, interfaceMarkFaces U hn M x ⊆ (interfaceMarkedGasData U hn M β t).pattern g →
            ∀ B, InterfaceGasTouching U hn M β x B.1 ↔
            InterfaceGasTouching U hn N β
              (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) (e B).1) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_localComponentEquiv_touching
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hN hsys
  apply hβ₀ U β hβ hn M N t _
  · exact_mod_cast interfaceMarkedGas_pattern_subset_patch U hn M β t g
  · exact hN
  · exact hsys

/-- The actual common-patch component equivalence transports connected
component configurations, with their multiplicity weights unchanged. -/
theorem interfaceMarkedGas_localComponentEquiv_groups :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
        (hM : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M))
        (hN : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ e : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆ P} ≃
            {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆ P},
          (∀ B l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inl B.1) l =
            (interfaceMarkedGasData U hn N β t).objWeight (Sum.inl (e B).1) l) ∧
          ∀ c : _ →₀ ℕ,
            IsGroup (fun B C => (interfaceMarkedGasData U hn M β t).ov
              (Sum.inl B.1) (Sum.inl C.1)) c ↔
            IsGroup (fun B C => (interfaceMarkedGasData U hn N β t).ov
              (Sum.inl B.1) (Sum.inl C.1)) ((Finsupp.domCongr e) c) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_localComponentEquiv_touching
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t P hM hN hsys
  obtain ⟨e, hf, hw, ht⟩ := hβ₀ U β hβ hn M N t P hM hN hsys
  refine ⟨e, hw, ?_⟩
  intro c
  apply isGroup_domCongr
  intro B C
  simp only [GasData.ov, interfaceMarkedGasData, GasData.foot]
  rw [← hf B, ← hf C]

/-- The actual pattern supplies its own reference-patch hypothesis for the
component-group transport. -/
theorem interfaceMarkedGas_actualComponentEquiv_groups :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ e : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g} ≃
            {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g},
          (∀ B l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inl B.1) l =
            (interfaceMarkedGasData U hn N β t).objWeight (Sum.inl (e B).1) l) ∧
          ∀ c : _ →₀ ℕ,
            IsGroup (fun B C => (interfaceMarkedGasData U hn M β t).ov
              (Sum.inl B.1) (Sum.inl C.1)) c ↔
            IsGroup (fun B C => (interfaceMarkedGasData U hn N β t).ov
              (Sum.inl B.1) (Sum.inl C.1)) ((Finsupp.domCongr e) c) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_localComponentEquiv_groups
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hpatch hsys
  apply hβ₀ U β hβ hn M N t _
  · exact_mod_cast interfaceMarkedGas_pattern_subset_patch U hn M β t g
  · exact_mod_cast hpatch
  · exact hsys

/-- For the pattern of an actual configuration, the source reference-patch
condition is automatic and eligible interaction marks transport with exact
component membership. -/
theorem interfaceMarkedGas_actualPattern_interaction_transport :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ e : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g} ≃
            {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g},
          ∀ (x : InterfaceContactLabelOf U hn M),
          interfaceMarkFaces U hn M x ⊆ (interfaceMarkedGasData U hn M β t).pattern g →
          ∀ (v : InterfaceGasIntMark U hn M β x)
            (hv : ∀ B ∈ v.1, interfaceWitnessEnlargement U β M B.1 ⊆
              (interfaceMarkedGasData U hn M β t).pattern g),
          ∃ w : InterfaceGasIntMark U hn N β
            (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x),
            (∀ C ∈ w.1, interfaceWitnessEnlargement U β N C.1 ⊆
              (interfaceMarkedGasData U hn M β t).pattern g) ∧
            ∀ C, C ∈ w.1 ↔ ∃ (B : InterfaceGasComp M) (hB : B ∈ v.1),
              C = (e ⟨B, hv B hB⟩).1 := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_localInteraction_transport
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hpatch hsys
  apply hβ₀ U β hβ hn M N t _
  · exact_mod_cast interfaceMarkedGas_pattern_subset_patch U hn M β t g
  · exact_mod_cast hpatch
  · exact hsys

/-- An occurring interaction mark has a uniquely determined transported
component set on the actual pattern; its original patch inclusion is automatic. -/
theorem interfaceMarkedGas_actualPattern_interaction_unique :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hN : (↑((interfaceMarkedGasData U hn M β t).pattern g) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ e : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g} ≃
            {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g},
          ∀ (x : InterfaceContactLabelOf U hn M) (v : InterfaceGasIntMark U hn M β x),
          Sum.inr ⟨x, Sum.inr v⟩ ∈ g.support →
          ∃! w : InterfaceGasIntMark U hn N β
            (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x),
            ∀ C, C ∈ w.1 ↔ ∃ (B : InterfaceGasComp M) (hB : B ∈ v.1)
              (hBP : interfaceWitnessEnlargement U β M B.1 ⊆
                (interfaceMarkedGasData U hn M β t).pattern g), C = (e ⟨B, hBP⟩).1 := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualInteraction_transport_unique
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hN hsys
  apply hβ₀ U β hβ hn M N t g hg
  · exact_mod_cast interfaceMarkedGas_pattern_subset_patch U hn M β t g
  · exact hN
  · exact hsys

end
end TiltedIsing.Impl.Interface
