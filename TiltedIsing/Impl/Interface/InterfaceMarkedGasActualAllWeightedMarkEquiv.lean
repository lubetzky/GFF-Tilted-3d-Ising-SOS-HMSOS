-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualWeightEquiv
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualEligibleContact

/-! # Weight preservation for eligible mark equivalences -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- The eligible mark bijection preserves weights for all eligible marks. -/
theorem interfaceMarkedGas_actualPattern_allEligibleWeightsEquiv :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ e : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g} ≃
            {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g},
          (∀ B C, (interfaceMarkedGasData U hn M β t).compat B.1 C.1 ↔
            (interfaceMarkedGasData U hn N β t).compat (e B).1 (e C).1) ∧
          (∀ B, interfaceWitnessEnlargement U β M B.1.1 =
            interfaceWitnessEnlargement U β N (e B).1.1) ∧
          (∀ B l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inl B.1) l =
            (interfaceMarkedGasData U hn N β t).objWeight (Sum.inl (e B).1) l) ∧
          ∀ (x : InterfaceContactLabelOf U hn M),
          interfaceMarkFaces U hn M x ⊆ (interfaceMarkedGasData U hn M β t).pattern g →
          ∃ f : {v : InterfaceGasIntMark U hn M β x // ∀ B ∈ v.1,
              interfaceWitnessEnlargement U β M B.1 ⊆ (interfaceMarkedGasData U hn M β t).pattern g} ≃
            {w : InterfaceGasIntMark U hn N β
              (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) //
              ∀ C ∈ w.1, interfaceWitnessEnlargement U β N C.1 ⊆
                (interfaceMarkedGasData U hn M β t).pattern g},
            (∀ v B, B.1 ∈ v.1.1 ↔ (e B).1 ∈ (f v).1.1) ∧
            ∀ v l,
              (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inr v.1⟩) l =
              (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨_, Sum.inr (f v).1⟩) l := by
  obtain ⟨β₁, hβ₁⟩ := interfaceMarkedGas_actualComponentEquiv_supportedWeight
  obtain ⟨β₂, hβ₂⟩ := interfaceMarkedGas_localTouching_transport
  refine ⟨max β₁ β₂, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hp hs
  obtain ⟨e, he, hf, hweight⟩ := hβ₁ U β (le_trans (le_max_left _ _) hβ)
    hn M N t g hg hp hs
  have ht x (hx : interfaceMarkFaces U hn M x ⊆ (interfaceMarkedGasData U hn M β t).pattern g) B :
      InterfaceGasTouching U hn M β x B.1 ↔ InterfaceGasTouching U hn N β
        (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) (e B).1 := by
    rw [he B]
    apply hβ₂ U β (le_trans (le_max_right _ _) hβ) hn M N t _ x B.1 hx B.2
    · exact_mod_cast interfaceMarkedGas_pattern_subset_patch U hn M β t g
    · exact_mod_cast hp
    · exact hs
  refine ⟨e, ?_, hf, ?_, ?_⟩
  · intro B C
    rw [he B, he C]
    exact interfaceMarkedGas_localComponentTransport_compat U hn M N β t B.1 C.1
      (B.2.trans hp) (C.2.trans hp)
  · intro B l
    rw [he B]
    exact interfaceMarkedGas_localComponentTransport_objWeight U hn M N β t B.1
      (Set.Subset.trans B.2 hp) l
  intro x hx
  let forward := fun (v : {v : InterfaceGasIntMark U hn M β x // ∀ B ∈ v.1,
      interfaceWitnessEnlargement U β M B.1 ⊆ (interfaceMarkedGasData U hn M β t).pattern g}) =>
    v.1.1.attach.image (fun B => (e ⟨B.1, v.2 B.1 B.2⟩).1)
  have fw (v : {v : InterfaceGasIntMark U hn M β x // ∀ B ∈ v.1,
      interfaceWitnessEnlargement U β M B.1 ⊆ (interfaceMarkedGasData U hn M β t).pattern g}) :
      (forward v).Nonempty ∧ (∀ C ∈ forward v, InterfaceGasTouching U hn N β
        (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) C) ∧
      ∀ C ∈ forward v, interfaceWitnessEnlargement U β N C.1 ⊆
        (interfaceMarkedGasData U hn M β t).pattern g := by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨B, hB⟩ := v.1.2.1
      exact ⟨_, Finset.mem_image.mpr ⟨⟨B, hB⟩, Finset.mem_attach _ _, rfl⟩⟩
    · intro C hC
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hC
      exact (ht x hx ⟨B.1, v.2 B.1 B.2⟩).mp (v.1.2.2 B.1 B.2)
    · intro C hC
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hC
      exact (e ⟨B.1, v.2 B.1 B.2⟩).2
  let F : {v : InterfaceGasIntMark U hn M β x // ∀ B ∈ v.1,
      interfaceWitnessEnlargement U β M B.1 ⊆ (interfaceMarkedGasData U hn M β t).pattern g} →
      {w : InterfaceGasIntMark U hn N β
        (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) // ∀ C ∈ w.1,
        interfaceWitnessEnlargement U β N C.1 ⊆ (interfaceMarkedGasData U hn M β t).pattern g} :=
    fun v => ⟨⟨forward v, (fw v).1, (fw v).2.1⟩, (fw v).2.2⟩
  have mem (v : {v : InterfaceGasIntMark U hn M β x // ∀ B ∈ v.1,
      interfaceWitnessEnlargement U β M B.1 ⊆ (interfaceMarkedGasData U hn M β t).pattern g}) B :
      B.1 ∈ v.1.1 ↔ (e B).1 ∈ (F v).1.1 := by
    change B.1 ∈ v.1.1 ↔ (e B).1 ∈ forward v
    simp only [forward, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · intro hB
      exact ⟨⟨B.1, hB⟩, rfl⟩
    · rintro ⟨C, hC⟩
      have h : B.1 = C.1 := congrArg Subtype.val (e.injective (Subtype.ext hC.symm))
      simpa [h] using C.2
  have hinj : Function.Injective F := by
    intro v w h
    apply Subtype.ext
    apply Subtype.ext
    apply Finset.ext
    intro B
    constructor <;> intro hB
    · have := (mem v ⟨B, v.2 B hB⟩).mp hB
      rw [h] at this
      exact (mem w ⟨B, v.2 B hB⟩).mpr this
    · have := (mem w ⟨B, w.2 B hB⟩).mp hB
      rw [← h] at this
      exact (mem v ⟨B, w.2 B hB⟩).mpr this
  have hsurj : Function.Surjective F := by
    intro w
    let back : ↥w.1.1 → InterfaceGasComp M := fun C => (e.symm ⟨C.1, w.2 C.1 C.2⟩).1
    have hb : (w.1.1.attach.image back).Nonempty ∧
        (∀ B ∈ w.1.1.attach.image back, InterfaceGasTouching U hn M β x B) ∧
        ∀ B ∈ w.1.1.attach.image back, interfaceWitnessEnlargement U β M B.1 ⊆
          (interfaceMarkedGasData U hn M β t).pattern g := by
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨C, hC⟩ := w.1.2.1
        exact ⟨_, Finset.mem_image.mpr ⟨⟨C, hC⟩, Finset.mem_attach _ _, rfl⟩⟩
      · intro B hB
        obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hB
        apply (ht x hx (e.symm ⟨C.1, w.2 C.1 C.2⟩)).mpr
        simpa using w.1.2.2 C.1 C.2
      · intro B hB
        obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hB
        exact (e.symm ⟨C.1, w.2 C.1 C.2⟩).2
    let v : {v : InterfaceGasIntMark U hn M β x // ∀ B ∈ v.1,
        interfaceWitnessEnlargement U β M B.1 ⊆ (interfaceMarkedGasData U hn M β t).pattern g} :=
      ⟨⟨w.1.1.attach.image back, hb.1, hb.2.1⟩, hb.2.2⟩
    refine ⟨v, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Finset.ext
    intro C
    constructor
    · intro hC
      obtain ⟨B, hB, he⟩ := Finset.mem_image.mp hC
      obtain ⟨D, _, hD⟩ := Finset.mem_image.mp B.2
      have : C = D.1 := by
        change (e ⟨B.1, _⟩).1 = C at he
        have hh : (⟨B.1, v.2 B.1 B.2⟩ : {B : InterfaceGasComp M //
            interfaceWitnessEnlargement U β M B.1 ⊆ (interfaceMarkedGasData U hn M β t).pattern g}) =
            e.symm ⟨D.1, w.2 D.1 D.2⟩ := Subtype.ext hD.symm
        calc
          C = (e ⟨B.1, v.2 B.1 B.2⟩).1 := he.symm
          _ = (e (e.symm ⟨D.1, w.2 D.1 D.2⟩)).1 := congrArg (fun z => (e z).1) hh
          _ = D.1 := by simp
      simpa [this] using D.2
    · intro hC
      have hB : (e.symm ⟨C, w.2 C hC⟩).1 ∈ v.1.1 :=
        Finset.mem_image.mpr ⟨⟨C, hC⟩, Finset.mem_attach _ _, rfl⟩
      have := (mem v (e.symm ⟨C, w.2 C hC⟩)).mp hB
      simpa using this
  refine ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, mem, ?_⟩
  intro v l
  have hmob := interfaceMarkedGas_eligibleMobius_transport U hn M N β t g x hx hp v.1.1 v.2
  dsimp only at hmob
  have hset : (F v).1.1 = v.1.1.attach.image (fun B =>
      interfaceMarkedGas_localComponentTransport U hn M N β t B.1
        (Set.Subset.trans (v.2 B.1 B.2) hp)) := by
    apply Finset.ext
    intro C
    simp only [F, forward, Finset.mem_image, Finset.mem_attach, true_and]
    constructor <;> rintro ⟨B, hB⟩
    · exact ⟨B, by simpa only [he] using hB⟩
    · exact ⟨B, by simpa only [he] using hB⟩
  rw [← hset] at hmob
  change (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inr v.1⟩) l =
    (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨_, Sum.inr (F v).1⟩) l
  simp only [MarkedGas.GasData.objWeight, interfaceMarkedGasData]
  rw [interfaceMarkedGas_actualLabel_activity_transport U hn M N t x, hmob]

/-- The eligible mark bijection preserves all eligible interaction-mark weights. -/
theorem interfaceMarkedGas_actualPattern_allWeightedEligibleEquiv :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ e : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g} ≃
            {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g},
          (∀ B, interfaceWitnessEnlargement U β M B.1.1 =
            interfaceWitnessEnlargement U β N (e B).1.1) ∧
          ∀ (x : InterfaceContactLabelOf U hn M),
          interfaceMarkFaces U hn M x ⊆ (interfaceMarkedGasData U hn M β t).pattern g →
          ∃ f : {v : InterfaceGasIntMark U hn M β x // ∀ B ∈ v.1,
              interfaceWitnessEnlargement U β M B.1 ⊆ (interfaceMarkedGasData U hn M β t).pattern g} ≃
            {w : InterfaceGasIntMark U hn N β
              (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) //
              ∀ C ∈ w.1, interfaceWitnessEnlargement U β N C.1 ⊆
                (interfaceMarkedGasData U hn M β t).pattern g},
            (∀ v B, B.1 ∈ v.1.1 ↔ (e B).1 ∈ (f v).1.1) ∧
            ∀ v l,
              (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inr v.1⟩) l =
              (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨_, Sum.inr (f v).1⟩) l := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualPattern_allEligibleWeightsEquiv
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hp hs
  obtain ⟨e, _, hf, _, hm⟩ := hβ₀ U β hβ hn M N t g hg hp hs
  exact ⟨e, hf, hm⟩

end
end TiltedIsing.Impl.Interface
