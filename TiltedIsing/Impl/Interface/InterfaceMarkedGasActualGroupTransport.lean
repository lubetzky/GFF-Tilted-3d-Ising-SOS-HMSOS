-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualValidity

/-! # Transport of valid groups on an actual pattern -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- A valid group on an actual common pattern has a valid group on the other
reference, with the same signed and absolute weights. -/
theorem interfaceMarkedGas_actualValidGroup_transport :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
        (g : (interfaceMarkedGasData U hn M β t).GroupsAt P)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g.1)
        (hpatch : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ h : (interfaceMarkedGasData U hn N β t).GroupsAt P,
          (interfaceMarkedGasData U hn N β t).Valid h.1 ∧
          (interfaceMarkedGasData U hn M β t).weight g.1 =
            (interfaceMarkedGasData U hn N β t).weight h.1 ∧
          (interfaceMarkedGasData U hn M β t).absWeight g.1 =
            (interfaceMarkedGasData U hn N β t).absWeight h.1 := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualConfig_supportEquiv_transport
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t P g hg hp hs
  have hp' : (interfaceMarkedGasData U hn M β t).pattern g.1 ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N) := by
    rw [g.2.2]
    exact hp
  obtain ⟨g', e, hv, hm, hf, hw, hweight, hpattern, hgroup⟩ :=
    hβ₀ U β hβ hn M N t g.1 hg hp' hs
  refine ⟨⟨g', hgroup g.2.1, hpattern.trans g.2.2⟩, hv, hweight, ?_⟩
  simp only [GasData.absWeight, hweight]

/-- On an actual common pattern, nonzero group activities exist on one
reference exactly when they exist on the other. -/
theorem interfaceMarkedGas_actualPattern_nonzeroGroup_iff :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ((∃ a : (interfaceMarkedGasData U hn M β t).GroupsAt
            ((interfaceMarkedGasData U hn M β t).pattern g),
            (interfaceMarkedGasData U hn M β t).weight a.1 ≠ 0) ↔
         (∃ b : (interfaceMarkedGasData U hn N β t).GroupsAt
            ((interfaceMarkedGasData U hn M β t).pattern g),
            (interfaceMarkedGasData U hn N β t).weight b.1 ≠ 0)) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualValidGroup_transport
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hp hs
  have hM := interfaceMarkedGas_pattern_subset_patch U hn M β t g
  constructor
  · rintro ⟨a, ha⟩
    have hv : (interfaceMarkedGasData U hn M β t).Valid a.1 := by
      by_contra h
      exact ha (by simp [GasData.weight, h])
    obtain ⟨b, _, hw, _⟩ := hβ₀ U β hβ hn M N t _ a hv hp hs
    exact ⟨b, fun hz => ha (hw.trans hz)⟩
  · rintro ⟨b, hb⟩
    have hv : (interfaceMarkedGasData U hn N β t).Valid b.1 := by
      by_contra h
      exact hb (by simp [GasData.weight, h])
    obtain ⟨a, _, hw, _⟩ := hβ₀ U β hβ hn N M t _ b hv hM hs
    exact ⟨a, fun hz => hb (hw.trans hz)⟩

/-- On a common reference patch, the sets of weights realized by valid groups
at the pattern coincide. This does not assert equality of their multiplicities. -/
theorem interfaceMarkedGas_actualPattern_validGroup_weights :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∀ w : ℝ,
          (∃ a : (interfaceMarkedGasData U hn M β t).GroupsAt
              ((interfaceMarkedGasData U hn M β t).pattern g),
              (interfaceMarkedGasData U hn M β t).Valid a.1 ∧
              (interfaceMarkedGasData U hn M β t).weight a.1 = w) ↔
          (∃ b : (interfaceMarkedGasData U hn N β t).GroupsAt
              ((interfaceMarkedGasData U hn M β t).pattern g),
              (interfaceMarkedGasData U hn N β t).Valid b.1 ∧
              (interfaceMarkedGasData U hn N β t).weight b.1 = w) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualValidGroup_transport
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hp hs w
  have hM := interfaceMarkedGas_pattern_subset_patch U hn M β t g
  constructor
  · rintro ⟨a, ha, hw⟩
    obtain ⟨b, hb, hab, _⟩ := hβ₀ U β hβ hn M N t _ a ha hp hs
    exact ⟨b, hb, hab.symm.trans hw⟩
  · rintro ⟨b, hb, hw⟩
    obtain ⟨a, ha, hba, _⟩ := hβ₀ U β hβ hn N M t _ b hb hM hs
    exact ⟨a, ha, hba.symm.trans hw⟩

/-- On any pattern contained in both actual reference patches, valid groups
realize the same signed and absolute weights on both references. -/
theorem interfaceMarkedGas_commonPatch_validGroup_weights :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)),
        (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M) →
        (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N) →
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∀ (w : ℝ) (a : ENNReal),
          (∃ g : (interfaceMarkedGasData U hn M β t).GroupsAt P,
              (interfaceMarkedGasData U hn M β t).Valid g.1 ∧
              (interfaceMarkedGasData U hn M β t).weight g.1 = w ∧
              (interfaceMarkedGasData U hn M β t).absWeight g.1 = a) ↔
          (∃ g : (interfaceMarkedGasData U hn N β t).GroupsAt P,
              (interfaceMarkedGasData U hn N β t).Valid g.1 ∧
              (interfaceMarkedGasData U hn N β t).weight g.1 = w ∧
              (interfaceMarkedGasData U hn N β t).absWeight g.1 = a) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualValidGroup_transport
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t P hM hN hs w a
  constructor
  · rintro ⟨g, hg, hw, ha⟩
    obtain ⟨g', hg', hweight, habs⟩ := hβ₀ U β hβ hn M N t P g hg hN hs
    exact ⟨g', hg', hweight.symm.trans hw, habs.symm.trans ha⟩
  · rintro ⟨g, hg, hw, ha⟩
    obtain ⟨g', hg', hweight, habs⟩ := hβ₀ U β hβ hn N M t P g hg hM hs
    exact ⟨g', hg', hweight.symm.trans hw, habs.symm.trans ha⟩

/-- For an actual gas pattern, the source-patch hypothesis of the common-patch
weight correspondence is automatic. -/
theorem interfaceMarkedGas_actualPattern_signed_abs_weights :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config),
        (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N) →
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∀ (w : ℝ) (a : ENNReal),
          (∃ h : (interfaceMarkedGasData U hn M β t).GroupsAt
              ((interfaceMarkedGasData U hn M β t).pattern g),
              (interfaceMarkedGasData U hn M β t).Valid h.1 ∧
              (interfaceMarkedGasData U hn M β t).weight h.1 = w ∧
              (interfaceMarkedGasData U hn M β t).absWeight h.1 = a) ↔
          (∃ h : (interfaceMarkedGasData U hn N β t).GroupsAt
              ((interfaceMarkedGasData U hn M β t).pattern g),
              (interfaceMarkedGasData U hn N β t).Valid h.1 ∧
              (interfaceMarkedGasData U hn N β t).weight h.1 = w ∧
              (interfaceMarkedGasData U hn N β t).absWeight h.1 = a) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_commonPatch_validGroup_weights
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hN hs w a
  exact hβ₀ U β hβ hn M N t _
    (interfaceMarkedGas_pattern_subset_patch U hn M β t g) hN hs w a

end
end TiltedIsing.Impl.Interface
