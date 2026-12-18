-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualEligible

/-! # Reference-mark multiplicities on an actual common patch -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- For a label occurring in an actual configuration, reference-mark
multiplicities reindex bijectively and retain their individual weights. -/
theorem interfaceMarkedGas_actualReferenceConfigs_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (β t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
    (x : InterfaceContactLabelOf U hn M)
    (m : (interfaceMarkedGasData U hn M β t).Mk x)
    (hm : Sum.inr ⟨x, m⟩ ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    ∃ e : InterfaceGasRefMark U hn M x ≃ InterfaceGasRefMark U hn N
      (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x),
      (∀ p l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inl p⟩) l =
        (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨_, Sum.inl (e p)⟩) l) ∧
      (∀ (c : InterfaceGasRefMark U hn M x →₀ ℕ) p,
        (Finsupp.domCongr e c) (e p) = c p) ∧
      ∀ (c : InterfaceGasRefMark U hn M x →₀ ℕ) p,
        e p ∈ (Finsupp.domCongr e c).support ↔ p ∈ c.support := by
  obtain ⟨e, he⟩ := interfaceMarkedGas_actualRefMarkEquiv_of_config U hn M N β t g x m hm hpatch
  refine ⟨e, he, ?_, ?_⟩
  · intro c p
    simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  · intro c p
    simp [Finsupp.mem_support_iff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

/-- One injection of the supported interaction marks simultaneously preserves
footprints, multiplicity weights and their required supported components. -/
theorem interfaceMarkedGas_actualInteraction_supported_transport :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ f : {a : (Σ x : InterfaceContactLabelOf U hn M, InterfaceGasIntMark U hn M β x) //
              Sum.inr ⟨a.1, Sum.inr a.2⟩ ∈ g.support} →
            (Σ x : InterfaceContactLabelOf U hn N, InterfaceGasIntMark U hn N β x),
          Function.Injective f ∧ (∀ a,
            (interfaceMarkedGasData U hn M β t).foot (Sum.inr ⟨a.1.1, Sum.inr a.1.2⟩) =
              (interfaceMarkedGasData U hn N β t).foot (Sum.inr ⟨(f a).1, Sum.inr (f a).2⟩)) ∧
          (∀ a l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨a.1.1, Sum.inr a.1.2⟩) l =
              (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨(f a).1, Sum.inr (f a).2⟩) l) ∧
          ∀ a C, C ∈ (f a).2.1 →
            ∃ B : InterfaceGasComp M, Sum.inl B ∈ g.support ∧
              ∃ hB : interfaceWitnessEnlargement U β M B.1 ⊆
                interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N),
                C = interfaceMarkedGas_localComponentTransport U hn M N β t B hB := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualInteraction_allSupported_injection
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hpatch hsys
  obtain ⟨f, hinj, hm, hf, hw⟩ := hβ₀ U β hβ hn M N t g hg hpatch hsys
  refine ⟨f, hinj, hf, hw, ?_⟩
  intro a C hC
  obtain ⟨B, hB, hp, hEq⟩ := (hm a C).mp hC
  refine ⟨B, ?_, hp, hEq⟩
  apply Finsupp.mem_support_iff.mpr
  exact hg.2.2 ⟨a.1.1, Sum.inr a.1.2⟩ (Finsupp.mem_support_iff.mp a.2) B hB

/-- One equivalence simultaneously preserves actual component footprints, weights,
label touching, and connectivity of every component configuration on the pattern. -/
theorem interfaceMarkedGas_actualComponentConfigs_transport :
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
              (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) (e B).1) ∧
          ∀ c : _ →₀ ℕ,
            IsGroup (fun B C => (interfaceMarkedGasData U hn M β t).ov
              (Sum.inl B.1) (Sum.inl C.1)) c ↔
            IsGroup (fun B C => (interfaceMarkedGasData U hn N β t).ov
              (Sum.inl B.1) (Sum.inl C.1)) ((Finsupp.domCongr e) c) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualComponentEquiv_touching
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hN hsys
  obtain ⟨e, hf, hw, ht⟩ := hβ₀ U β hβ hn M N t g hN hsys
  refine ⟨e, hf, hw, ht, ?_⟩
  intro c
  apply isGroup_domCongr
  intro B C
  have he := congrArg₂ (fun A D => ¬ Disjoint A D) (hf B) (hf C)
  simpa only [GasData.ov, interfaceMarkedGasData, GasData.foot] using Iff.of_eq he

end
end TiltedIsing.Impl.Interface
