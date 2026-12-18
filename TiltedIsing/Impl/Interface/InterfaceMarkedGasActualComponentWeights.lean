-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualComponent
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasLocalReindex

/-! # Weights of locally transported interface gas components -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- On a common reference patch, the actual component equivalence preserves
both footprints and every component multiplicity weight. -/
theorem interfaceMarkedGas_localComponentEquiv_objWeight :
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
          (∀ B l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inl B.1) l =
            (interfaceMarkedGasData U hn N β t).objWeight (Sum.inl (e B).1) l) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_localComponentEquiv
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t P hM hN hsys
  obtain ⟨e, hf, he⟩ := hβ₀ U β hβ hn M N t P hM hN hsys
  refine ⟨e, hf, ?_⟩
  intro B l
  simp only [GasData.objWeight, interfaceMarkedGasData]
  rw [he B]

/-- In an actual valid configuration, every component required by an
interaction mark has its enlarged footprint in the configuration pattern. -/
theorem interfaceMarkedGas_actualRequiredComponent_footprint_subset
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (hg : (interfaceMarkedGasData U hn M β t).Valid g)
    (x : InterfaceContactLabelOf U hn M) (v : InterfaceGasIntMark U hn M β x)
    (hm : Sum.inr ⟨x, Sum.inr v⟩ ∈ g.support) (B : InterfaceGasComp M) (hB : B ∈ v.1) :
    interfaceWitnessEnlargement U β M B.1 ⊆ (interfaceMarkedGasData U hn M β t).pattern g := by
  classical
  have hs : Sum.inl B ∈ g.support := by
    apply Finsupp.mem_support_iff.mpr
    exact hg.2.2 ⟨x, Sum.inr v⟩ (Finsupp.mem_support_iff.mp hm) B hB
  exact (interfaceMarkedGasData U hn M β t).foot_subset_pattern g (Sum.inl B) hs

end
end TiltedIsing.Impl.Interface
