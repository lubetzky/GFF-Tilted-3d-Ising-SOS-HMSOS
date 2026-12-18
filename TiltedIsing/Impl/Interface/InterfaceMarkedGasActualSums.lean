-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualRangeWeighted
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualGroupTransport

/-! # Reindexing actual marked gas sums -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- The actual coefficient and absolute envelope agree across references on a
common pattern, in the range of the actual transport. -/
theorem interfaceMarkedGas_actualPattern_coeff_envelope_eq :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hp : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        let G := interfaceMarkedGasData U hn M β t
        let H := interfaceMarkedGasData U hn N β t
        let P := G.pattern g
        G.coeff P = H.coeff P ∧ G.envelope P = H.envelope P := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualPattern_validGroups_weightedEquiv
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hp hs
  obtain ⟨e, he⟩ := hβ₀ U β hβ hn M N t g hg hp hs
  let G := interfaceMarkedGasData U hn M β t
  let H := interfaceMarkedGasData U hn N β t
  let P := G.pattern g
  have hsum (K : GasData (InterfaceFaceOf n Θ₁ Θ₂)) :
      K.coeff P = ∑' a : {a : K.GroupsAt P // K.Valid a.1}, K.weight a.1.1 := by
    unfold GasData.coeff
    have h0 := tsum_subtype ({a : K.GroupsAt P | K.Valid a.1})
      (fun a : K.GroupsAt P => K.weight a.1)
    refine Eq.trans ?_ h0.symm
    apply tsum_congr
    intro a
    by_cases ha : K.Valid a.1 <;> simp [Set.indicator_apply, ha, GasData.weight]
  have habs (K : GasData (InterfaceFaceOf n Θ₁ Θ₂)) :
      K.envelope P = ∑' a : {a : K.GroupsAt P // K.Valid a.1}, K.absWeight a.1.1 := by
    unfold GasData.envelope
    have h0 := tsum_subtype ({a : K.GroupsAt P | K.Valid a.1})
      (fun a : K.GroupsAt P => K.absWeight a.1)
    refine Eq.trans ?_ h0.symm
    apply tsum_congr
    intro a
    by_cases ha : K.Valid a.1 <;> simp [Set.indicator_apply, ha, GasData.absWeight, GasData.weight]
  constructor
  · rw [hsum G, hsum H, ← e.tsum_eq]
    exact tsum_congr he
  · rw [habs G, habs H, ← e.tsum_eq]
    apply tsum_congr
    intro a
    change ENNReal.ofReal |G.weight a.1.1| = ENNReal.ofReal |H.weight (e a).1.1|
    rw [he a]

/-- Coefficients and envelopes agree for any actual pattern in the other patch,
including patterns with no nonzero group activity. -/
theorem interfaceMarkedGas_actualPattern_coeff_envelope_eq_all :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hp : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        let G := interfaceMarkedGasData U hn M β t
        let H := interfaceMarkedGasData U hn N β t
        let P := G.pattern g
        G.coeff P = H.coeff P ∧ G.envelope P = H.envelope P := by
  obtain ⟨b₁, h₁⟩ := interfaceMarkedGas_actualPattern_coeff_envelope_eq
  obtain ⟨b₂, h₂⟩ := interfaceMarkedGas_actualPattern_nonzeroGroup_iff
  refine ⟨max b₁ b₂, ?_⟩
  intro C₀ U β hb n Θ₁ Θ₂ hn M N t g hp hs
  let G := interfaceMarkedGasData U hn M β t
  let H := interfaceMarkedGasData U hn N β t
  let P := G.pattern g
  change G.coeff P = H.coeff P ∧ G.envelope P = H.envelope P
  by_cases h : ∃ a : G.GroupsAt P, G.weight a.1 ≠ 0
  · obtain ⟨a, ha⟩ := h
    have hv : G.Valid a.1 := by
      by_contra hnvalid
      exact ha (by simp [GasData.weight, hnvalid])
    have hp' : G.pattern a.1 ⊆
        interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N) := by
      rw [a.2.2]
      exact hp
    have he := h₁ U β (le_trans (le_max_left _ _) hb) hn M N t a.1 hv hp' hs
    change G.coeff (G.pattern a.1) = H.coeff (G.pattern a.1) ∧
      G.envelope (G.pattern a.1) = H.envelope (G.pattern a.1) at he
    rw [a.2.2] at he
    exact he
  · have h' : ¬ ∃ b : H.GroupsAt P, H.weight b.1 ≠ 0 :=
      fun hex => h ((h₂ U β (le_trans (le_max_right _ _) hb) hn M N t g hp hs).mpr hex)
    have hzG : ∀ a : G.GroupsAt P, G.weight a.1 = 0 := by
      intro a
      by_contra ha
      exact h ⟨a, ha⟩
    have hzH : ∀ a : H.GroupsAt P, H.weight a.1 = 0 := by
      intro a
      by_contra ha
      exact h' ⟨a, ha⟩
    constructor
    · simp [GasData.coeff, hzG, hzH]
    · simp [GasData.envelope, GasData.absWeight, hzG, hzH]

/-- Coefficients and absolute envelopes agree on any pattern in both
reference patches, including patterns with no valid groups. -/
theorem interfaceMarkedGas_commonPatch_coeff_envelope_eq :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)),
        (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M) →
        (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N) →
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        let G := interfaceMarkedGasData U hn M β t
        let H := interfaceMarkedGasData U hn N β t
        G.coeff P = H.coeff P ∧ G.envelope P = H.envelope P := by
  obtain ⟨b₁, h₁⟩ := interfaceMarkedGas_actualPattern_coeff_envelope_eq
  obtain ⟨b₂, h₂⟩ := interfaceMarkedGas_actualValidGroup_transport
  refine ⟨max b₁ b₂, ?_⟩
  intro C₀ U β hb n Θ₁ Θ₂ hn M N t P hpM hpN hs
  let G := interfaceMarkedGasData U hn M β t
  let H := interfaceMarkedGasData U hn N β t
  change G.coeff P = H.coeff P ∧ G.envelope P = H.envelope P
  by_cases h : ∃ a : G.GroupsAt P, G.Valid a.1
  · obtain ⟨a, ha⟩ := h
    have hp : G.pattern a.1 ⊆
        interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N) := by
      rw [a.2.2]
      exact hpN
    have he := h₁ U β (le_trans (le_max_left _ _) hb) hn M N t a.1 ha hp hs
    change G.coeff (G.pattern a.1) = H.coeff (G.pattern a.1) ∧
      G.envelope (G.pattern a.1) = H.envelope (G.pattern a.1) at he
    rwa [a.2.2] at he
  · have h' : ¬ ∃ b : H.GroupsAt P, H.Valid b.1 := by
      rintro ⟨b, hb'⟩
      obtain ⟨a, ha, _, _⟩ := h₂ U β (le_trans (le_max_right _ _) hb) hn N M t P b hb' hpM hs
      exact h ⟨a, ha⟩
    have hzG : ∀ a : G.GroupsAt P, G.weight a.1 = 0 := by
      intro a
      have ha : ¬ G.Valid a.1 := fun hv => h ⟨a, hv⟩
      simp [GasData.weight, ha]
    have hzH : ∀ a : H.GroupsAt P, H.weight a.1 = 0 := by
      intro a
      have ha : ¬ H.Valid a.1 := fun hv => h' ⟨a, hv⟩
      simp [GasData.weight, ha]
    constructor
    · simp [GasData.coeff, hzG, hzH]
    · simp [GasData.envelope, GasData.absWeight, hzG, hzH]

end
end TiltedIsing.Impl.Interface
