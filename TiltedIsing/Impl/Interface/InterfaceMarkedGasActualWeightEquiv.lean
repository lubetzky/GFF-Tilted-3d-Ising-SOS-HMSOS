-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualEligible

/-! # Component equivalence and supported mark weights -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- On an actual common pattern, one component equivalence is the local
transport and preserves the weight of every supported interaction mark. -/
theorem interfaceMarkedGas_actualComponentEquiv_supportedWeight :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hN : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ e : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g} ≃
            {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g},
          (∀ B, (e B).1 = interfaceMarkedGas_localComponentTransport U hn M N β t B.1
            (Set.Subset.trans B.2 hN)) ∧
          (∀ B, interfaceWitnessEnlargement U β M B.1.1 =
            interfaceWitnessEnlargement U β N (e B).1.1) ∧
          ∀ (x : InterfaceContactLabelOf U hn M) (v : InterfaceGasIntMark U hn M β x)
            (hm : Sum.inr ⟨x, Sum.inr v⟩ ∈ g.support),
          ∃ w : InterfaceGasIntMark U hn N β
            (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x),
            (∀ C ∈ w.1, interfaceWitnessEnlargement U β N C.1 ⊆
              (interfaceMarkedGasData U hn M β t).pattern g) ∧
            (∀ B, B.1 ∈ v.1 ↔ (e B).1 ∈ w.1) ∧
            ∀ l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inr v⟩) l =
              (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨_, Sum.inr w⟩) l := by
  obtain ⟨β₁, hβ₁⟩ := interfaceMarkedGas_localComponentTransport_footprint
  obtain ⟨β₂, hβ₂⟩ := interfaceMarkedGas_actualInteraction_eligible_weight_transport
  refine ⟨max β₁ β₂, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hN hs
  have hM : (↑((interfaceMarkedGasData U hn M β t).pattern g) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M) := by
    exact_mod_cast interfaceMarkedGas_pattern_subset_patch U hn M β t g
  let f := fun B : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
      (interfaceMarkedGasData U hn M β t).pattern g} =>
    interfaceMarkedGas_localComponentTransport U hn M N β t B.1 (Set.Subset.trans B.2 hN)
  let r := fun B : {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆
      (interfaceMarkedGasData U hn M β t).pattern g} =>
    interfaceMarkedGas_localComponentTransport U hn N M β t B.1 (Set.Subset.trans B.2 hM)
  have hf B : interfaceWitnessEnlargement U β M B.1.1 =
      interfaceWitnessEnlargement U β N (f B).1 :=
    hβ₁ U β (le_trans (le_max_left _ _) hβ) hn M N t B.1 _ hs
  have hr B : interfaceWitnessEnlargement U β N B.1.1 =
      interfaceWitnessEnlargement U β M (r B).1 :=
    hβ₁ U β (le_trans (le_max_left _ _) hβ) hn N M t B.1 _ hs
  let e : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
      (interfaceMarkedGasData U hn M β t).pattern g} ≃
      {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆
      (interfaceMarkedGasData U hn M β t).pattern g} :=
    { toFun := fun B => ⟨f B, (hf B) ▸ B.2⟩
      invFun := fun B => ⟨r B, (hr B) ▸ B.2⟩
      left_inv := by
               intro B
               apply Subtype.ext
               exact interfaceMarkedGas_localComponentTransport_roundtrip U hn M N β t B.1
                 (Set.Subset.trans B.2 hN) (Set.Subset.trans ((hf B) ▸ B.2) hM)
      right_inv := by
               intro B
               apply Subtype.ext
               exact interfaceMarkedGas_localComponentTransport_roundtrip U hn N M β t B.1
                 (Set.Subset.trans B.2 hM) (Set.Subset.trans ((hr B) ▸ B.2) hN) }
  refine ⟨e, (fun _ => rfl), hf, ?_⟩
  intro x v hm
  obtain ⟨w, _, hw, _, hmem, hweight⟩ := hβ₂ U β (le_trans (le_max_right _ _) hβ)
    hn M N t g hg x v hm hN hs
  refine ⟨w, hw, ?_, hweight⟩
  intro B
  rw [hmem]
  constructor
  · intro hB
    exact ⟨B.1, hB, Set.Subset.trans B.2 hN, rfl⟩
  · rintro ⟨C, hC, hCpatch, he⟩
    have hBC : B.1 = C := interfaceMarkedGas_localComponentTransport_injective U hn M N β t
      B.1 C (Set.Subset.trans B.2 hN) hCpatch he
    simpa [hBC] using hC

/-- The weight-preserving component equivalence also transports touching for
all labels eligible on the actual pattern. -/
theorem interfaceMarkedGas_actualComponentEquiv_weight_touching :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hN : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ e : {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g} ≃
            {B : InterfaceGasComp N // interfaceWitnessEnlargement U β N B.1 ⊆
            (interfaceMarkedGasData U hn M β t).pattern g},
          (∀ B, interfaceWitnessEnlargement U β M B.1.1 =
            interfaceWitnessEnlargement U β N (e B).1.1) ∧
          (∀ x, interfaceMarkFaces U hn M x ⊆ (interfaceMarkedGasData U hn M β t).pattern g →
            ∀ B, InterfaceGasTouching U hn M β x B.1 ↔
              InterfaceGasTouching U hn N β
                (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) (e B).1) ∧
          ∀ (x : InterfaceContactLabelOf U hn M) (v : InterfaceGasIntMark U hn M β x)
            (hm : Sum.inr ⟨x, Sum.inr v⟩ ∈ g.support),
          ∃ w : InterfaceGasIntMark U hn N β
            (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x),
            (∀ C ∈ w.1, interfaceWitnessEnlargement U β N C.1 ⊆
              (interfaceMarkedGasData U hn M β t).pattern g) ∧
            (∀ B, B.1 ∈ v.1 ↔ (e B).1 ∈ w.1) ∧
            ∀ l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inr v⟩) l =
              (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨_, Sum.inr w⟩) l := by
  obtain ⟨β₁, hβ₁⟩ := interfaceMarkedGas_actualComponentEquiv_supportedWeight
  obtain ⟨β₂, hβ₂⟩ := interfaceMarkedGas_localTouching_transport
  refine ⟨max β₁ β₂, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hN hs
  obtain ⟨e, he, hf, hw⟩ := hβ₁ U β (le_trans (le_max_left _ _) hβ)
    hn M N t g hg hN hs
  refine ⟨e, hf, ?_, hw⟩
  intro x hx B
  rw [he B]
  apply hβ₂ U β (le_trans (le_max_right _ _) hβ) hn M N t _ x B.1 hx B.2
  · exact_mod_cast interfaceMarkedGas_pattern_subset_patch U hn M β t g
  · exact_mod_cast hN
  · exact hs

end
end TiltedIsing.Impl.Interface
