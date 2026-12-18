-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualMarkEquiv

/-! # Eligibility of transported interaction marks -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- An interaction mark occurring in a valid actual configuration transports
with its weight unchanged, and every component it requires remains inside the
original pattern. -/
theorem interfaceMarkedGas_actualInteraction_eligible_weight_transport :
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
          (interfaceMarkedGasData U hn M β t).foot (Sum.inr ⟨x, Sum.inr v⟩) =
            (interfaceMarkedGasData U hn N β t).foot (Sum.inr ⟨_, Sum.inr w⟩) ∧
          (∀ C ∈ w.1, interfaceWitnessEnlargement U β N C.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g) ∧
          (∀ C ∈ w.1, ∃ (B : InterfaceGasComp M), Sum.inl B ∈ g.support ∧
            ∃ hB : interfaceWitnessEnlargement U β M B.1 ⊆
              interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N),
              C = interfaceMarkedGas_localComponentTransport U hn M N β t B hB) ∧
          (∀ C, C ∈ w.1 ↔ ∃ B ∈ v.1, ∃ hB : interfaceWitnessEnlargement U β M B.1 ⊆
            interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N),
            C = interfaceMarkedGas_localComponentTransport U hn M N β t B hB) ∧
          ∀ l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inr v⟩) l =
            (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨_, Sum.inr w⟩) l := by
  obtain ⟨β₁, hβ₁⟩ := interfaceMarkedGas_actualInteraction_local_objWeight_transport
  obtain ⟨β₂, hβ₂⟩ := interfaceMarkedGas_localComponentTransport_footprint
  refine ⟨max β₁ β₂, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg x v hm hpatch hsys
  obtain ⟨w, hw, hweight⟩ := hβ₁ U β (le_trans (le_max_left _ _) hβ)
    hn M N t g hg x v hm hpatch hsys
  refine ⟨w, ?_, ?_, ?_, hw, hweight⟩
  · simpa only [GasData.foot, interfaceMarkedGasData] using
      (interfaceMarkedGas_actualMarkFaces_eq_of_config U hn M N β t g x (Sum.inr v) hm hpatch).symm
  · intro C hC
    obtain ⟨B, hB, hp, rfl⟩ := (hw C).mp hC
    rw [← hβ₂ U β (le_trans (le_max_right _ _) hβ) hn M N t B hp hsys]
    exact interfaceMarkedGas_actualRequiredComponent_footprint_subset U hn M β t g hg x v hm B hB
  · intro C hC
    obtain ⟨B, hB, hp, heq⟩ := (hw C).mp hC
    refine ⟨B, ?_, hp, heq⟩
    apply Finsupp.mem_support_iff.mpr
    exact hg.2.2 ⟨x, Sum.inr v⟩ (Finsupp.mem_support_iff.mp hm) B hB

/-- The transported mark is uniquely determined by its transported component
set, and preserves the footprint and all multiplicity weights. -/
theorem interfaceMarkedGas_actualInteraction_unique_weight_transport :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (x : InterfaceContactLabelOf U hn M) (v : InterfaceGasIntMark U hn M β x)
        (hm : Sum.inr ⟨x, Sum.inr v⟩ ∈ g.support)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃! w : InterfaceGasIntMark U hn N β
          (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x),
          (∀ C, C ∈ w.1 ↔ ∃ B ∈ v.1, ∃ hB : interfaceWitnessEnlargement U β M B.1 ⊆
            interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N),
            C = interfaceMarkedGas_localComponentTransport U hn M N β t B hB) ∧
          (interfaceMarkedGasData U hn M β t).foot (Sum.inr ⟨x, Sum.inr v⟩) =
            (interfaceMarkedGasData U hn N β t).foot (Sum.inr ⟨_, Sum.inr w⟩) ∧
          (∀ C ∈ w.1, interfaceWitnessEnlargement U β N C.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g) ∧
          ∀ l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inr v⟩) l =
            (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨_, Sum.inr w⟩) l := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualInteraction_eligible_weight_transport
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg x v hm hpatch hsys
  obtain ⟨w, hf, he, hs, hw, hweight⟩ := hβ₀ U β hβ hn M N t g hg x v hm hpatch hsys
  refine ⟨w, ⟨hw, hf, he, hweight⟩, ?_⟩
  intro w' hw'
  apply Subtype.ext
  apply Finset.ext
  intro C
  exact (hw'.1 C).trans (hw C).symm

/-- The interaction marks of a fixed label that occur in a valid configuration
inject into the marks over the transported label, preserving all weights. -/
theorem interfaceMarkedGas_actualInteraction_supported_injection :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (x : InterfaceContactLabelOf U hn M)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ f : {v : InterfaceGasIntMark U hn M β x // Sum.inr ⟨x, Sum.inr v⟩ ∈ g.support} →
            InterfaceGasIntMark U hn N β
              (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x),
          Function.Injective f ∧ (∀ v C, C ∈ (f v).1 ↔
            ∃ B ∈ v.1.1, ∃ hB : interfaceWitnessEnlargement U β M B.1 ⊆
              interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N),
              C = interfaceMarkedGas_localComponentTransport U hn M N β t B hB) ∧ ∀ v l,
            (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inr v.1⟩) l =
              (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨_, Sum.inr (f v)⟩) l := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualInteraction_unique_weight_transport
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg x hpatch hsys
  let F := fun v : {v : InterfaceGasIntMark U hn M β x // Sum.inr ⟨x, Sum.inr v⟩ ∈ g.support} =>
    Classical.choose (hβ₀ U β hβ hn M N t g hg x v.1 v.2 hpatch hsys)
  have spec (v : {v : InterfaceGasIntMark U hn M β x // Sum.inr ⟨x, Sum.inr v⟩ ∈ g.support}) := (Classical.choose_spec (hβ₀ U β hβ hn M N t g hg x v.1 v.2 hpatch hsys)).1
  refine ⟨F, ?_, (fun v => (spec v).1), fun v l => (spec v).2.2.2 l⟩
  intro v v' heq
  apply Subtype.ext
  apply Subtype.ext
  apply Finset.ext
  intro B
  constructor <;> intro hB
  · let hp := Set.Subset.trans
      (interfaceMarkedGas_actualRequiredComponent_footprint_subset U hn M β t g hg x v.1 v.2 B hB) hpatch
    have hm : interfaceMarkedGas_localComponentTransport U hn M N β t B hp ∈ (F v').1 := by
      rw [← heq]
      exact ((spec v).1 _).2 ⟨B, hB, hp, rfl⟩
    obtain ⟨C, hC, hCp, he⟩ := ((spec v').1 _).1 hm
    have hBC : B = C := interfaceMarkedGas_localComponentTransport_injective U hn M N β t B C hp hCp he
    simpa [hBC] using hC
  · let hp := Set.Subset.trans
      (interfaceMarkedGas_actualRequiredComponent_footprint_subset U hn M β t g hg x v'.1 v'.2 B hB) hpatch
    have hm : interfaceMarkedGas_localComponentTransport U hn M N β t B hp ∈ (F v).1 := by
      rw [heq]
      exact ((spec v').1 _).2 ⟨B, hB, hp, rfl⟩
    obtain ⟨C, hC, hCp, he⟩ := ((spec v).1 _).1 hm
    have hBC : B = C := interfaceMarkedGas_localComponentTransport_injective U hn M N β t B C hp hCp he
    simpa [hBC] using hC

/-- All interaction marks occurring in a valid configuration inject across
reference surfaces, including marks with different labels. -/
theorem interfaceMarkedGas_actualInteraction_allSupported_injection :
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
          Function.Injective f ∧ (∀ a C, C ∈ (f a).2.1 ↔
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
  refine ⟨f, ?_, ?_, ?_, ?_⟩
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
  · intro a C
    exact (hF a.1.1).2.1 ⟨a.1.2, a.2⟩ C
  · intro a
    simpa only [f, GasData.foot, interfaceMarkedGasData] using
      (interfaceMarkedGas_actualMarkFaces_eq_of_config U hn M N β t g a.1.1
        (Sum.inr a.1.2) a.2 hpatch).symm
  · intro a l
    exact (hF a.1.1).2.2 ⟨a.1.2, a.2⟩ l

/-- Every component required by a transported supported interaction mark comes
from a component present in the original valid configuration. -/
theorem interfaceMarkedGas_actualInteraction_supported_components :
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
          Function.Injective f ∧ ∀ a C, C ∈ (f a).2.1 →
            ∃ B : InterfaceGasComp M, Sum.inl B ∈ g.support ∧
              ∃ hB : interfaceWitnessEnlargement U β M B.1 ⊆
                interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N),
                C = interfaceMarkedGas_localComponentTransport U hn M N β t B hB := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualInteraction_allSupported_injection
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hpatch hsys
  obtain ⟨f, hinj, hm, hf, hw⟩ := hβ₀ U β hβ hn M N t g hg hpatch hsys
  refine ⟨f, hinj, ?_⟩
  intro a C hC
  obtain ⟨B, hB, hp, hEq⟩ := (hm a C).mp hC
  refine ⟨B, ?_, hp, hEq⟩
  apply Finsupp.mem_support_iff.mpr
  exact hg.2.2 ⟨a.1.1, Sum.inr a.1.2⟩ (Finsupp.mem_support_iff.mp a.2) B hB

end
end TiltedIsing.Impl.Interface
