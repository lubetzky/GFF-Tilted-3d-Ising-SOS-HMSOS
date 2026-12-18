-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualAllWeightedMarkEquiv

/-! # Joint reference and interaction mark transport -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- On an actual common pattern, reference marks and eligible interaction marks
of each label admit simultaneous bijections, using one component equivalence.
Both mark weights and interaction component membership are preserved. -/
theorem interfaceMarkedGas_actualPattern_weightedMarkEquivs :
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
          (∀ c : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
              (interfaceMarkedGasData U hn M β t).pattern g} →₀ ℕ,
            IsGroup (fun B C => (interfaceMarkedGasData U hn M β t).ov
              (Sum.inl B.1) (Sum.inl C.1)) c ↔
            IsGroup (fun B C => (interfaceMarkedGasData U hn N β t).ov
              (Sum.inl B.1) (Sum.inl C.1)) ((Finsupp.domCongr e) c)) ∧
          ∀ (x : InterfaceContactLabelOf U hn M),
          interfaceMarkFaces U hn M x ⊆ (interfaceMarkedGasData U hn M β t).pattern g →
          ∃ (r : InterfaceGasRefMark U hn M x ≃ InterfaceGasRefMark U hn N
              (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x))
            (f : {v : InterfaceGasIntMark U hn M β x // ∀ B ∈ v.1,
              interfaceWitnessEnlargement U β M B.1 ⊆ (interfaceMarkedGasData U hn M β t).pattern g} ≃
            {w : InterfaceGasIntMark U hn N β
              (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) //
              ∀ C ∈ w.1, interfaceWitnessEnlargement U β N C.1 ⊆
                (interfaceMarkedGasData U hn M β t).pattern g}),
            (∀ p l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inl p⟩) l =
              (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨_, Sum.inl (r p)⟩) l) ∧
            (∀ v B, B.1 ∈ v.1.1 ↔ (e B).1 ∈ (f v).1.1) ∧
            ∀ v l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inr v.1⟩) l =
              (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨_, Sum.inr (f v).1⟩) l := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualPattern_allEligibleWeightsEquiv
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hp hs
  obtain ⟨e, hc, hf, hw, he⟩ := hβ₀ U β hβ hn M N t g hg hp hs
  refine ⟨e, hc, hf, hw, ?_, ?_⟩
  · intro c
    apply isGroup_domCongr
    intro B C
    change (¬ Disjoint (interfaceWitnessEnlargement U β M B.1.1)
        (interfaceWitnessEnlargement U β M C.1.1)) ↔
      (¬ Disjoint (interfaceWitnessEnlargement U β N (e B).1.1)
        (interfaceWitnessEnlargement U β N (e C).1.1))
    rw [← hf B, ← hf C]
  intro x hx
  obtain ⟨f, hmem, hweight⟩ := he x hx
  have hM : (↑((interfaceMarkedGasData U hn M β t).pattern g) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    intro q hq
    have h := interfaceMarkedGas_pattern_subset_patch U hn M β t g hq
    change q ∈ (↑(interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)) : Set _) at h
    simpa only [interfacePositiveBudgetReferencePatch_coe] using h
  have hN : (↑((interfaceMarkedGasData U hn M β t).pattern g) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface N).1 := by
    intro q hq
    have h := hp hq
    change q ∈ (↑(interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) : Set _) at h
    simpa only [interfacePositiveBudgetReferencePatch_coe] using h
  exact ⟨interfaceMarkedGas_actualRefMarkEquiv_commonPatch U hn M N x _ hx hM hN,
    f, interfaceMarkedGas_actualRefMarkEquiv_weight_commonPatch U hn M N β t x _ hx hM hN, hmem, hweight⟩

end
end TiltedIsing.Impl.Interface
