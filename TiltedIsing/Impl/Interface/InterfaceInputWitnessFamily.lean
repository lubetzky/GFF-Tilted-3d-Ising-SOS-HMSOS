-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceHistoryBudget
public import TiltedIsing.Impl.Interface.InterfaceInputWitness
public import TiltedIsing.Impl.Interface.InterfaceCoverConstants
public import TiltedIsing.Impl.Interface.InterfaceAuxiliaryWitnessConstant
public import TiltedIsing.Impl.Interface.Perturbation

/-! # The six-class witness family `𝒲_n^U` as a function of the perturbation

§4 [`sec:model-grassmann`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].
The paper's family `𝒲_n^U` (§4.1 [`sec:history-image-law`]) consists of the connected patterns with at
least `B = 2⌈√β⌉` tiles and a three-class representation, with remainder fraction `C_*β^{-1/10}` and
exceptional-orientation fraction `C_*R²/B`, where `C_*` covers the constants of the geometric and
coefficient constructions, including the sum of the errors from two copies. The Lean family
`interfaceSixClassFamily` is formulated differently: its members admit a six-class presentation
(`PeriodicSixUnionPresentation`) with remainder fraction `C(d_β + L/B)` and exceptional fraction
`C R²/L`, at the enlarged constant `C` below. It depends on the admissible perturbation `U`, so it is a
function of `U`, `β`, `n`, `Θ₁`, `Θ₂` (binding order `∀ U, 𝒲 U`, not `∃ 𝒲, ∀ U`).

The fixed constant is `12 · max(c_SOS, 1, C_cover, C_aux)`. Here `C_cover = interfaceCoverC`
is the three-stage stack cover constant, and `C_aux = interfaceAuxiliaryFatWitnessConstant`
bounds the auxiliary fat-envelope presentations. Rooted entropy and fatness hold at this
constant by the same uniform estimates for fixed nonnegative constants.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.RG
open scoped Classical

noncomputable section

/-- The fixed six-class constant of `𝒲_n^U`, as a function of the perturbation class. -/
noncomputable def interfaceWitnessConstantOf {C₀ : ℕ} (_U : InterfacePerturbation C₀) : ℝ :=
  12 * max (max (max sosWitnessTorusRadiusConstant 1) interfaceCoverC)
    interfaceAuxiliaryFatWitnessConstant

theorem interfaceWitnessConstantOf_nonneg {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    0 ≤ interfaceWitnessConstantOf U := by
  unfold interfaceWitnessConstantOf
  exact mul_nonneg (by norm_num)
    (interfaceAuxiliaryFatWitnessConstant_pos.le.trans (le_max_right _ _))

theorem interfaceCoverC_le_witnessConstantOf {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    interfaceCoverC ≤ interfaceWitnessConstantOf U := by
  unfold interfaceWitnessConstantOf
  have h1 : interfaceCoverC ≤ max (max (max sosWitnessTorusRadiusConstant 1) interfaceCoverC)
      interfaceAuxiliaryFatWitnessConstant :=
    (le_max_right _ _).trans (le_max_left _ _)
  have h0 : 0 < interfaceCoverC := interfaceCover_spec.1
  linarith

theorem interfaceMarkedWitnessConstant_le_witnessConstantOf {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    interfaceMarkedWitnessConstant ≤ interfaceWitnessConstantOf U := by
  unfold interfaceWitnessConstantOf interfaceMarkedWitnessConstant
  exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _)) (by norm_num)

/-- The shared witness constant dominates the auxiliary fat-envelope presentation constant. -/
theorem interfaceAuxiliaryFatWitnessConstant_le_witnessConstantOf {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    interfaceAuxiliaryFatWitnessConstant ≤ interfaceWitnessConstantOf U := by
  unfold interfaceWitnessConstantOf
  have h := le_max_right (max (max sosWitnessTorusRadiusConstant 1) interfaceCoverC)
    interfaceAuxiliaryFatWitnessConstant
  linarith [interfaceAuxiliaryFatWitnessConstant_pos]

/-- `𝒲_n^U` (§4 [`sec:model-grassmann`]): the distinct quotient patterns of size at least `B` with the
six-class representation at the enlarged constant of `U`. A function of `U`, `β`, `n`, `Θ₁`, `Θ₂`;
the shape expected by the witness-family interfaces of the conditional-locality statements. -/
noncomputable def interfaceSixClassFamily {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (n Θ₁ Θ₂ : ℕ+) : Set (Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :=
  markedWitnessFamilyAtBudget (interfaceWitnessConstantOf U) β (interfaceHistoryBudget β) n Θ₁ Θ₂

/-- The family of the unperturbed constant is contained in `𝒲_n^U`. -/
theorem interfaceMarkedWitnessFamily_subset_sixClassFamily {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {β : ℝ} (hβ : 0 ≤ β) (n Θ₁ Θ₂ : ℕ+) :
    interfaceMarkedWitnessFamily β n Θ₁ Θ₂ ⊆ interfaceSixClassFamily U β n Θ₁ Θ₂ :=
  markedWitnessFamilyAtBudget_mono (interfaceMarkedWitnessConstant_le_witnessConstantOf U) hβ
    (interfaceHistoryBudget_nonneg β)

/-- Every member of `𝒲_n^U` is a connected lozenge matching of the source minimum size. -/
theorem interfaceSixClassFamily_properties {C₀ : ℕ} {U : InterfacePerturbation C₀} {β : ℝ}
    {n Θ₁ Θ₂ : ℕ+} {W : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    (hW : W ∈ interfaceSixClassFamily U β n Θ₁ Θ₂) :
    interfaceHistoryBudget β ≤ W.card ∧ TorusPatterns.IsLozengeMatching W ∧
      ((honeycombTorus n Θ₁ Θ₂).induce
        (TorusPatterns.lozengePatternSupport W : Set _)).Connected := by
  obtain ⟨hsize, root, p, hp⟩ := hW
  exact ⟨hsize, hp ▸ p.matching, hp ▸ p.connected⟩

/-- Every member of `𝒲_n^U` is `fat` at the source radius with a vanishing geometric error
(§4 [`sec:model-grassmann`]), by its actual six-class presentation. -/
theorem interfaceSixClassFamily_member_fatness {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {β : ℝ} (hβ : 0 < β) (hR : 2 ≤ historyRadius β) {n Θ₁ Θ₂ : ℕ+}
    {W : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    (hW : W ∈ interfaceSixClassFamily U β n Θ₁ Θ₂) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ hr : 0 < historyRadius β / 2,
      IsFatTorusPattern n Θ₁ Θ₂ (W : Set _) ⟨ε, hε⟩ ⟨historyRadius β / 2, hr⟩ := by
  obtain ⟨_, root, p, hp⟩ := hW
  have hB : 0 < interfaceHistoryBudget β := by
    exact interfaceHistoryBudget_pos hβ
  have hL : 0 ≤ historyLength β := by
    unfold historyLength
    positivity
  have hd : 0 ≤ historyThinThreshold β := by
    unfold historyThinThreshold
    exact Real.rpow_nonneg hβ.le _
  have hδ : 0 ≤ interfaceWitnessConstantOf U *
      (historyThinThreshold β + historyLength β / interfaceHistoryBudget β) :=
    mul_nonneg (interfaceWitnessConstantOf_nonneg U)
      (add_nonneg hd (div_nonneg hL hB.le))
  have hfat := p.isFatTorus hR hδ
  have hε : 0 < 70 / historyRadius β + 32 *
      (interfaceWitnessConstantOf U *
        (historyThinThreshold β + historyLength β / interfaceHistoryBudget β)) := by
    have hRpos : 0 < historyRadius β := by linarith
    have : 0 ≤ 32 * (interfaceWitnessConstantOf U *
        (historyThinThreshold β + historyLength β / interfaceHistoryBudget β)) := by positivity
    positivity
  have hr : 0 < historyRadius β / 2 := by linarith
  refine ⟨_, hε, hr, ?_⟩
  simpa only [hp] using hfat

/-- Rooted members of `𝒲_n^U` have vanishing entropy uniformly over the root and all admissible
sufficiently large tori (the rooted-count clause at §4 [`sec:model-grassmann`]), for the constant of `U`. -/
theorem interfaceSixClassFamily_uniformEntropy {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      Tendsto (markedWitnessUniformRate C c (interfaceWitnessConstantOf U))
        atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (s : ℕ+)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
        historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
        interfaceHistoryBudget β ≤ (s : ℝ) →
        Finite (rootedInterfaceWitnesses (interfaceWitnessConstantOf U) β n Θ₁ Θ₂ s root) ∧
        (Nat.card (rootedInterfaceWitnesses (interfaceWitnessConstantOf U)
          β n Θ₁ Θ₂ s root) : ℝ) ≤
          Real.exp (markedWitnessUniformRate C c (interfaceWitnessConstantOf U) β * (s : ℝ)) := by
  obtain ⟨C, c, hC, hc, hresult⟩ := rootedInterfaceWitnesses_uniformEntropy
  obtain ⟨hrate, hcount⟩ := hresult (interfaceWitnessConstantOf U)
    (interfaceWitnessConstantOf_nonneg U)
  exact ⟨C, c, hC, hc, hrate, hcount⟩

end
end TiltedIsing.Impl.Interface
end

/-!
## Statement — `interfaceSixClassFamily` and its properties 

Source: §4 [`sec:model-grassmann`] (definition of `𝒲_n^U`), §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (uses), §4 [`sec:model-grassmann`] (rooted entropy, fatness).

```lean
noncomputable def interfaceSixClassFamily {C₀ : ℕ} (U: InterfacePerturbation C₀) (β : ℝ)
 (n Θ₁ Θ₂ : ℕ+): Set (Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :=
 markedWitnessFamilyAtBudget (interfaceWitnessConstantOf U) β (interfaceHistoryBudget β) n Θ₁ Θ₂
```

Quantifier order: `U` before `β, n, Θ₁, Θ₂` (the family is a function of the perturbation). The
fixed constant `interfaceWitnessConstantOf U = 12 max(c_SOS, 1, C_cover, C_aux)` dominates the two-family
constant of `InterfaceInputWitness` (`interfaceMarkedWitnessConstant_le_witnessConstantOf`,
`interfaceMarkedWitnessFamily_subset_sixClassFamily`) and the absolute constant `C_cover` of the
three-stage stack cover (`interfaceCoverC_le_witnessConstantOf`), which is what the geometric witnesses
of `InterfaceWitnessEnlargement` need. The auxiliary presentation constant `C_aux` is dominated by
`interfaceAuxiliaryFatWitnessConstant_le_witnessConstantOf`. The value is independent of `U`.

PROVEN: members are connected lozenge matchings of size at least `interfaceHistoryBudget β`
(`interfaceSixClassFamily_properties`); every member is `fat` with error `70/R + 32 K (dβ + L/B)` at
radius `R/2` (`interfaceSixClassFamily_member_fatness`); rooted counts are finite with uniform
vanishing entropy rate (`interfaceSixClassFamily_uniformEntropy`).
-/
