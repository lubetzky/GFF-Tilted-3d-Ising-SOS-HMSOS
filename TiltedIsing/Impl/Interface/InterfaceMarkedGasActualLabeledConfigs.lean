-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualReferenceConfigs

/-! # Label-preserving transport of actual interaction marks -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- Supported interaction marks transport injectively with the physical label,
required components, footprints, and all multiplicity weights preserved. -/
theorem interfaceMarkedGas_actualInteraction_labeled_injection :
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
          Function.Injective f ∧ (∀ a, (f a).1 =
            interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 a.1.1) ∧ (∀ a C, C ∈ (f a).2.1 ↔
            ∃ B ∈ a.1.2.1, ∃ hB : interfaceWitnessEnlargement U β M B.1 ⊆
              interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N),
              C = interfaceMarkedGas_localComponentTransport U hn M N β t B hB) ∧ (∀ a,
            (interfaceMarkedGasData U hn M β t).foot (Sum.inr ⟨a.1.1, Sum.inr a.1.2⟩) =
              (interfaceMarkedGasData U hn N β t).foot (Sum.inr ⟨(f a).1, Sum.inr (f a).2⟩)) ∧ ∀ a l,
            (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨a.1.1, Sum.inr a.1.2⟩) l =
              (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨(f a).1, Sum.inr (f a).2⟩) l := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualInteraction_supported_injection
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hpatch hsys
  let e := interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2
  let F := fun x => Classical.choose (hβ₀ U β hβ hn M N t g hg x hpatch hsys)
  have hF := fun x => Classical.choose_spec (hβ₀ U β hβ hn M N t g hg x hpatch hsys)
  let f := fun a : {a : (Σ x : InterfaceContactLabelOf U hn M, InterfaceGasIntMark U hn M β x) //
      Sum.inr ⟨a.1, Sum.inr a.2⟩ ∈ g.support} =>
    (⟨e a.1.1, F a.1.1 ⟨a.1.2, a.2⟩⟩ : Σ x : InterfaceContactLabelOf U hn N, InterfaceGasIntMark U hn N β x)
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have hx : a.1.1 = b.1.1 := e.injective (congrArg Sigma.fst hab)
    rcases a with ⟨⟨x, v⟩, ha⟩
    rcases b with ⟨⟨y, w⟩, hb⟩
    dsimp at hx
    subst y
    have hv : F x ⟨v, ha⟩ = F x ⟨w, hb⟩ := by
      simpa [f] using hab
    have h := (hF x).1 hv
    cases h
    rfl
  · intro a
    rfl
  · intro a C
    exact (hF a.1.1).2.1 ⟨a.1.2, a.2⟩ C
  · intro a
    simpa only [f, GasData.foot, interfaceMarkedGasData] using
      (interfaceMarkedGas_actualMarkFaces_eq_of_config U hn M N β t g a.1.1
        (Sum.inr a.1.2) a.2 hpatch).symm
  · intro a l
    exact (hF a.1.1).2.2 ⟨a.1.2, a.2⟩ l

/-- The same label-preserving injection takes required components to transports
of components present in the source configuration. -/
theorem interfaceMarkedGas_actualInteraction_labeled_required_transport :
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
          Function.Injective f ∧
          (∀ a, (f a).1 = interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 a.1.1) ∧
          (∀ a, (interfaceMarkedGasData U hn M β t).foot (Sum.inr ⟨a.1.1, Sum.inr a.1.2⟩) =
            (interfaceMarkedGasData U hn N β t).foot (Sum.inr ⟨(f a).1, Sum.inr (f a).2⟩)) ∧
          (∀ a l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨a.1.1, Sum.inr a.1.2⟩) l =
            (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨(f a).1, Sum.inr (f a).2⟩) l) ∧
          ∀ a C, C ∈ (f a).2.1 →
            ∃ B : InterfaceGasComp M, Sum.inl B ∈ g.support ∧
              ∃ hB : interfaceWitnessEnlargement U β M B.1 ⊆
                interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N),
                C = interfaceMarkedGas_localComponentTransport U hn M N β t B hB := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualInteraction_labeled_injection
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hpatch hsys
  obtain ⟨f, hinj, hl, hm, hf, hw⟩ := hβ₀ U β hβ hn M N t g hg hpatch hsys
  refine ⟨f, hinj, hl, hf, hw, ?_⟩
  intro a C hC
  obtain ⟨B, hB, hp, hEq⟩ := (hm a C).mp hC
  refine ⟨B, ?_, hp, hEq⟩
  apply Finsupp.mem_support_iff.mpr
  exact hg.2.2 ⟨a.1.1, Sum.inr a.1.2⟩ (Finsupp.mem_support_iff.mp a.2) B hB

end
end TiltedIsing.Impl.Interface
