-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualRangeValidityIff
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasLocalWeights

/-! # Weight preservation for actual common-pattern transport -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- One actual eligible-range equivalence preserves the pattern of every
supported configuration and transports every valid one to a valid configuration. -/
theorem interfaceMarkedGas_actualPattern_range_weight_pattern_validity_iff :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (hp : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        let P := (interfaceMarkedGasData U hn M β t).pattern g
        let A := Set.range (interfaceGasEligibleObj U hn M β t P)
        let B := Set.range (interfaceGasEligibleObj U hn N β t P)
        ∃ e : A ≃ B,
          (∀ a, (interfaceMarkedGasData U hn M β t).foot a.1 =
            (interfaceMarkedGasData U hn N β t).foot (e a).1) ∧
          (∀ a l, (interfaceMarkedGasData U hn M β t).objWeight a.1 l =
            (interfaceMarkedGasData U hn N β t).objWeight (e a).1 l) ∧
          ∀ (c : {c : (interfaceMarkedGasData U hn M β t).Config // ↑c.support ⊆ A}),
          (interfaceMarkedGasData U hn M β t).weight c.1 =
            (interfaceMarkedGasData U hn N β t).weight (supportedConfigEquiv A B e c).1 ∧
          (interfaceMarkedGasData U hn N β t).pattern (supportedConfigEquiv A B e c).1 =
            (interfaceMarkedGasData U hn M β t).pattern c.1 ∧
          ((interfaceMarkedGasData U hn M β t).Valid c.1 ↔
            (interfaceMarkedGasData U hn N β t).Valid (supportedConfigEquiv A B e c).1) ∧
          (IsGroup (interfaceMarkedGasData U hn M β t).ov c.1 ↔
            IsGroup (interfaceMarkedGasData U hn N β t).ov (supportedConfigEquiv A B e c).1) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualPattern_range_validity_iff
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hp hs
  obtain ⟨e, hf, hw, hc, hv⟩ := hβ₀ U β hβ hn M N t g hg hp hs
  let P := (interfaceMarkedGasData U hn M β t).pattern g
  let A := Set.range (interfaceGasEligibleObj U hn M β t P)
  let B := Set.range (interfaceGasEligibleObj U hn N β t P)
  refine ⟨e, hf, hw, ?_⟩
  intro c
  refine ⟨GasData.weight_supportedConfigEquiv _ _ A B e c (hv c) hw, ?_, hv c, hc c⟩
  let d := supportedConfigEquiv A B e c
  ext x
  simp only [GasData.pattern, Finset.mem_biUnion]
  constructor
  · rintro ⟨o, ho, hx⟩
    let b : B := ⟨o, d.2 ho⟩
    let a := e.symm b
    refine ⟨a.1, (supportedConfigEquiv_mem_support A B e c a).mp ?_, ?_⟩
    · have hval : (e a).1 = o := congrArg Subtype.val (e.apply_symm_apply b)
      rw [hval]
      exact ho
    · rw [hf a]
      simpa [a, b] using hx
  · rintro ⟨o, ho, hx⟩
    let a : A := ⟨o, c.2 ho⟩
    exact ⟨(e a).1, (supportedConfigEquiv_mem_support A B e c a).mpr ho, (hf a) ▸ hx⟩

/-- The supported valid groups at a common pattern admit a weight-preserving
reindexing. -/
theorem interfaceMarkedGas_actualPattern_supportedValidGroups_weightedEquiv :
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
        let A := Set.range (interfaceGasEligibleObj U hn M β t P)
        let B := Set.range (interfaceGasEligibleObj U hn N β t P)
        ∃ e : {c : {c : G.Config // ↑c.support ⊆ A} //
          G.Valid c.1 ∧ IsGroup G.ov c.1 ∧ G.pattern c.1 = P} ≃
          {c : {c : H.Config // ↑c.support ⊆ B} //
          H.Valid c.1 ∧ IsGroup H.ov c.1 ∧ H.pattern c.1 = P},
          ∀ c, G.weight c.1.1 = H.weight (e c).1.1 := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualPattern_range_weight_pattern_validity_iff
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hp hs
  obtain ⟨e, hf, hw, he⟩ := hβ₀ U β hβ hn M N t g hg hp hs
  refine ⟨(supportedConfigEquiv _ _ e).subtypeEquiv ?_, ?_⟩
  · intro c
    obtain ⟨hweight, hpat, hv, hc⟩ := he c
    exact and_congr hv (and_congr hc (by rw [hpat]))
  · intro c
    exact (he c.1).1

/-- Every valid group at a pattern is supported in that pattern's eligible range. -/
theorem interfaceMarkedGas_validGroup_support_eligible
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (g : (interfaceMarkedGasData U hn M β t).GroupsAt P)
    (hg : (interfaceMarkedGasData U hn M β t).Valid g.1) :
    ↑g.1.support ⊆ Set.range (interfaceGasEligibleObj U hn M β t P) := by
  intro o ho
  rcases g with ⟨c, hc, rfl⟩
  exact interfaceMarkedGas_supportedObj_isEligible U hn M β t c hg o ho

/-- Valid groups at a pattern are exactly the supported valid groups. -/
def interfaceMarkedGas_validGroups_supportedEquiv
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
    {g : (interfaceMarkedGasData U hn M β t).GroupsAt P //
      (interfaceMarkedGasData U hn M β t).Valid g.1} ≃
    {c : {c : (interfaceMarkedGasData U hn M β t).Config //
      ↑c.support ⊆ Set.range (interfaceGasEligibleObj U hn M β t P)} //
      (interfaceMarkedGasData U hn M β t).Valid c.1 ∧
      IsGroup (interfaceMarkedGasData U hn M β t).ov c.1 ∧
      (interfaceMarkedGasData U hn M β t).pattern c.1 = P} where
  toFun g := ⟨⟨g.1.1, interfaceMarkedGas_validGroup_support_eligible U hn M β t P g.1 g.2⟩,
    g.2, g.1.2.1, g.1.2.2⟩
  invFun c := ⟨⟨c.1.1, c.2.2.1, c.2.2.2⟩, c.2.1⟩
  left_inv := by intro g; cases g; rfl
  right_inv := by intro c; cases c; rfl

/-- Valid actual groups on a common pattern have a weight-preserving equivalence. -/
theorem interfaceMarkedGas_actualPattern_validGroups_weightedEquiv :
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
        ∃ e : {a : G.GroupsAt P // G.Valid a.1} ≃ {b : H.GroupsAt P // H.Valid b.1},
          ∀ a, G.weight a.1.1 = H.weight (e a).1.1 := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualPattern_supportedValidGroups_weightedEquiv
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg hp hs
  obtain ⟨e, he⟩ := hβ₀ U β hβ hn M N t g hg hp hs
  let P := (interfaceMarkedGasData U hn M β t).pattern g
  let a := interfaceMarkedGas_validGroups_supportedEquiv U hn M β t P
  let b := interfaceMarkedGas_validGroups_supportedEquiv U hn N β t P
  refine ⟨a.trans (e.trans b.symm), ?_⟩
  intro x
  exact he (a x)

end
end TiltedIsing.Impl.Interface
