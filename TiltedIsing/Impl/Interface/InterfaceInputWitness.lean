-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceHistoryBudget
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicFlexibleEnumeration
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicPresentationFatness
public import TiltedIsing.Impl.RG.MarkedWitnessEntropy
public import TiltedIsing.Impl.RG.MarkedWitnessFamily
public import TiltedIsing.Impl.Sos.SosMarkedInputFamily

/-! # The fixed Interface six-class witness family

This packages the actual duplicate-free periodic six-class family used by
the Interface marked-input argument.  Its constants are enlarged enough for
combining two source presentations.  The family-level geometry and rooted
counting estimates are proved from the periodic-union APIs at §4 [`sec:model-grassmann`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.RG
open scoped Classical

noncomputable section

/-- Fixed six-class constant for the Interface geometric witness family.
The factor twelve provides room for the two-family union budgets
(§4 [`sec:model-grassmann`]). -/
noncomputable def interfaceMarkedWitnessConstant : ℝ :=
  12 * max sosWitnessTorusRadiusConstant 1

/-- Distinct quotient patterns with the fixed Interface six-class
representation.  Presentations, component labels and roots are existential
data, not additional members (§4 [`sec:model-grassmann`]). -/
noncomputable def interfaceMarkedWitnessFamily (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :=
  markedWitnessFamilyAtBudget interfaceMarkedWitnessConstant β (interfaceHistoryBudget β) n Θ₁ Θ₂

/-- The fixed Interface constant dominates the two-family geometric budget. -/
theorem interfaceMarkedWitnessConstant_properties :
    0 < interfaceMarkedWitnessConstant ∧
      12 * sosWitnessTorusRadiusConstant ≤ interfaceMarkedWitnessConstant := by
  constructor
  · unfold interfaceMarkedWitnessConstant
    positivity
  · unfold interfaceMarkedWitnessConstant
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)

/-- The enlarged constant absorbs the two-family remainder and exceptional
orientation budgets used in the source construction (§4 [`sec:model-grassmann`]). -/
theorem interfaceMarkedWitnessConstant_twoFamilyBudgets (β : ℝ) (hβ : 0 < β) :
    2 * (sosWitnessTorusRadiusConstant * historyLength β / interfaceHistoryBudget β) ≤
        interfaceMarkedWitnessConstant *
          (historyThinThreshold β + historyLength β / interfaceHistoryBudget β) ∧
      12 * (sosWitnessTorusRadiusConstant * historyRadius β ^ 2 / historyLength β) ≤
        interfaceMarkedWitnessConstant * historyRadius β ^ 2 / historyLength β := by
  obtain ⟨hC, hdom⟩ := interfaceMarkedWitnessConstant_properties
  have hsos := sosWitnessTorusConstantProperties.1.le
  have hL : 0 < historyLength β := by unfold historyLength; positivity
  have hq : 0 ≤ historyLength β / interfaceHistoryBudget β :=
    div_nonneg hL.le (interfaceHistoryBudget_nonneg β)
  have hd : 0 ≤ historyThinThreshold β := Real.rpow_nonneg hβ.le _
  constructor
  · have h : 2 * sosWitnessTorusRadiusConstant ≤ interfaceMarkedWitnessConstant := by linarith
    rw [mul_div_assoc]
    nlinarith [mul_nonneg hC.le hd, mul_le_mul_of_nonneg_right h hq]
  · have h := mul_le_mul_of_nonneg_right hdom (sq_nonneg (historyRadius β))
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hL.le
    linarith

/-- Every member is a connected lozenge matching of the source minimum size. -/
theorem interfaceMarkedWitnessFamily_properties {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {W : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    (hW : W ∈ interfaceMarkedWitnessFamily β n Θ₁ Θ₂) :
    interfaceHistoryBudget β ≤ W.card ∧ TorusPatterns.IsLozengeMatching W ∧
      ((honeycombTorus n Θ₁ Θ₂).induce
        (TorusPatterns.lozengePatternSupport W : Set _)).Connected := by
  obtain ⟨hsize, root, p, hp⟩ := hW
  exact ⟨hsize, hp ▸ p.matching, hp ▸ p.connected⟩

/-- Every Interface witness is fat at the source radius with a vanishing
geometric error, by applying the presentation fatness lemma to its actual
six-class presentation (§4 [`sec:model-grassmann`]). -/
theorem interfaceMarkedWitnessFamily_member_fatness
    {β : ℝ} (hβ : 0 < β) (hR : 2 ≤ historyRadius β)
    {n Θ₁ Θ₂ : ℕ+}
    {W : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    (hW : W ∈ interfaceMarkedWitnessFamily β n Θ₁ Θ₂) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ hr : 0 < historyRadius β / 2,
      IsFatTorusPattern n Θ₁ Θ₂ (W : Set _) ⟨ε, hε⟩
        ⟨historyRadius β / 2, hr⟩ := by
  obtain ⟨_, root, p, hp⟩ := hW
  have hB : 0 < interfaceHistoryBudget β := by
    exact interfaceHistoryBudget_pos hβ
  have hL : 0 ≤ historyLength β := by
    unfold historyLength
    positivity
  have hd : 0 ≤ historyThinThreshold β := by
    unfold historyThinThreshold
    exact Real.rpow_nonneg hβ.le _
  have hδ : 0 ≤ interfaceMarkedWitnessConstant *
      (historyThinThreshold β + historyLength β / interfaceHistoryBudget β) :=
    mul_nonneg interfaceMarkedWitnessConstant_properties.1.le
      (add_nonneg hd (div_nonneg hL hB.le))
  have hfat := p.isFatTorus hR hδ
  have hε : 0 < 70 / historyRadius β + 32 *
      (interfaceMarkedWitnessConstant *
        (historyThinThreshold β + historyLength β / interfaceHistoryBudget β)) := by
    have hRpos : 0 < historyRadius β := by linarith
    positivity
  have hr : 0 < historyRadius β / 2 := by linarith
  refine ⟨_, hε, hr, ?_⟩
  simpa only [hp] using hfat

/-- The interface budget gives a smaller family at a fixed geometric constant. -/
theorem markedWitnessFamilyAtInterfaceBudget_subset {C β : ℝ} (hC : 0 ≤ C)
    (n Θ₁ Θ₂ : ℕ+) :
    markedWitnessFamilyAtBudget C β (interfaceHistoryBudget β) n Θ₁ Θ₂ ⊆
      markedWitnessFamily C β n Θ₁ Θ₂ := by
  rintro W ⟨hsize, root, p, hp⟩
  have hL : 0 ≤ historyLength β := by unfold historyLength; positivity
  have hq : historyLength β / interfaceHistoryBudget β ≤ historyLength β / historyBudget β := by
    change historyLength β / (2 * historyBudget β) ≤ _
    rw [mul_comm (2 : ℝ), div_mul_eq_div_div]
    have hB : 0 ≤ historyBudget β := by unfold historyBudget; positivity
    linarith [div_nonneg hL hB]
  exact ⟨(historyBudget_le_interfaceHistoryBudget β).trans hsize, root,
    p.mono (mul_le_mul_of_nonneg_left (add_le_add_right hq _) hC) le_rfl, hp⟩

/-- Rooted size-`s` members at the interface budget. -/
def rootedInterfaceWitnesses (C β : ℝ) (n Θ₁ Θ₂ : ℕ+) (s : ℕ)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  {W : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) //
    W ∈ markedWitnessFamilyAtBudget C β (interfaceHistoryBudget β) n Θ₁ Θ₂ ∧
      W.card = s ∧ root ∈ TorusPatterns.lozengePatternSupport W}

/-- The shared rooted counting bound applies to the interface family. -/
theorem rootedInterfaceWitnesses_uniformEntropy :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ K : ℝ, 0 ≤ K →
      Tendsto (markedWitnessUniformRate C c K) atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (s : ℕ+)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
        historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
        interfaceHistoryBudget β ≤ (s : ℝ) →
        Finite (rootedInterfaceWitnesses K β n Θ₁ Θ₂ s root) ∧
        (Nat.card (rootedInterfaceWitnesses K β n Θ₁ Θ₂ s root) : ℝ) ≤
          Real.exp (markedWitnessUniformRate C c K β * (s : ℝ)) := by
  obtain ⟨C, c, hC, hc, hcount⟩ := rootedMarkedWitnesses_uniformEntropy
  refine ⟨C, c, hC, hc, fun K hK => ?_⟩
  obtain ⟨hrate, hcounts⟩ := hcount K hK
  refine ⟨hrate, hcounts.mono fun β hβ n Θ₁ Θ₂ s root hsys hsize => ?_⟩
  obtain ⟨hfin, hbound⟩ :=
    hβ n Θ₁ Θ₂ s root hsys ((historyBudget_le_interfaceHistoryBudget β).trans hsize)
  let f (W : rootedInterfaceWitnesses K β n Θ₁ Θ₂ s root) :
      rootedMarkedWitnesses K β n Θ₁ Θ₂ s root :=
    ⟨W.val, markedWitnessFamilyAtInterfaceBudget_subset hK n Θ₁ Θ₂ W.property.1, W.property.2⟩
  have hf : Function.Injective f := by
    intro X Y h
    apply Subtype.ext
    exact congrArg (fun W : rootedMarkedWitnesses K β n Θ₁ Θ₂ s root => W.val) h
  letI := hfin
  exact ⟨Finite.of_injective f hf, (Nat.cast_le.mpr (Nat.card_le_card_of_injective f hf)).trans hbound⟩

/-- Rooted Interface witnesses have vanishing entropy uniformly over the
root and all admissible sufficiently large tori.  This is the rooted-count
clause at §4 [`sec:model-grassmann`]. -/
theorem interfaceMarkedWitnessFamily_uniformEntropy :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      Tendsto (markedWitnessUniformRate C c interfaceMarkedWitnessConstant)
        atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (s : ℕ+)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
        historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
        interfaceHistoryBudget β ≤ (s : ℝ) →
        Finite (rootedInterfaceWitnesses interfaceMarkedWitnessConstant
          β n Θ₁ Θ₂ s root) ∧
        (Nat.card (rootedInterfaceWitnesses interfaceMarkedWitnessConstant
          β n Θ₁ Θ₂ s root) : ℝ) ≤
          Real.exp (markedWitnessUniformRate C c
            interfaceMarkedWitnessConstant β * (s : ℝ)) := by
  obtain ⟨C, c, hC, hc, hresult⟩ := rootedInterfaceWitnesses_uniformEntropy
  have hK : 0 ≤ interfaceMarkedWitnessConstant :=
    interfaceMarkedWitnessConstant_properties.1.le
  obtain ⟨hrate, hcount⟩ := hresult interfaceMarkedWitnessConstant hK
  exact ⟨C, c, hC, hc, hrate, hcount⟩

end
end TiltedIsing.Impl.Interface
end

/-!
## Interface geometric witness family

### `interfaceMarkedWitnessFamily`

```lean
noncomputable def interfaceMarkedWitnessFamily (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :=
 markedWitnessFamilyAtBudget interfaceMarkedWitnessConstant β (interfaceHistoryBudget β) n Θ₁ Θ₂
```

* The carrier is the source quotient lozenge-pattern carrier; roots and six-class presentations are existential and do not multiply members.
* The minimum size and the denominator in the six-class remainder budget are
 `interfaceHistoryBudget β`. The exceptional-orientation budget uses
 the fixed enlarged Interface constant.

### `interfaceMarkedWitnessFamily_member_fatness`

```lean
theorem interfaceMarkedWitnessFamily_member_fatness
 {β : ℝ} (hβ : 0 < β) (hR: 2 ≤ historyRadius β)
 {n Θ₁ Θ₂ : ℕ+}
 {W: Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
 (hW: W ∈ interfaceMarkedWitnessFamily β n Θ₁ Θ₂):
 ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ hr: 0 < historyRadius β / 2,
 IsFatTorusPattern n Θ₁ Θ₂ (W: Set _) ⟨ε, hε⟩
 ⟨historyRadius β / 2, hr⟩
```

* The presentation's six classes supply the ball-closure/remainder decomposition; the proof checks the actual Interface constant's remainder fraction is nonnegative.
* The error is `70/R + 32 C*(dβ + L/Bβ)` and the radius is `R/2`.

### `interfaceMarkedWitnessFamily_uniformEntropy`

The statement is the Lean declaration above. It counts distinct rooted patterns, uniformly in the root, with `Finite` and `Nat.card` on the exact `rootedInterfaceWitnesses` carrier. The rate tends to zero and the torus-size hypothesis is explicit.

-/
