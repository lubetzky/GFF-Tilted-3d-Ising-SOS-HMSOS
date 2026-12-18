-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstThirdBudget
public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistorySector
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryBudget

/-! # Uniform auxiliary history budget using only lift-first windows -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal Classical
noncomputable section

/-- The auxiliary history sum with lift-first expanded-footprint restriction in a
finite set `W` of cylinder plaquettes: the sum over auxiliary histories over `M` with
`Q_r ⊆ W` of `e^{-tE(𝒳)}` for `N_3(M) > 0`, and its single empty term for `N_3(M) = 0`
(Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
def auxiliaryLiftFirstHistorySum (S : InterfaceMatchingSector) (t : ℝ)
    (W : Set (CylOrientedFace (auxiliaryPeriodMap S))) : ℝ≥0∞ :=
  if 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 then
    ∑' X : {X : AuxiliaryInterfaceHistory S // X.history.LiftFirstExpandedFootprintsIn W},
      ENNReal.ofReal (Real.exp (-t * X.1.history.excess))
  else 1

/-- Eq. (3.34) [`eq:interface-perturbed-auxiliary-budget`]: uniformly over all matching
sectors `M` of all diagonal tori, for all inverse temperatures `t ≥ t₀` and all finite sets `W`
of reference plaquettes of the matching's own cylinder, the auxiliary history sum is at most
`exp(ε*_t |W|)` with `ε*_t ≤ C e^{-ct}`. -/
def InterfaceLiftFirstAuxiliaryBudgetStatement : Prop :=
  ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, t₀ ≤ t →
    ∀ (S : InterfaceMatchingSector)
      (W : Finset (CylOrientedFace (auxiliaryPeriodMap S))),
      (W : Set _) ⊆ cylOrientedFace (auxiliaryPeriodMap S) ''
        orientedReferenceFaces (auxiliaryReference S) →
      auxiliaryLiftFirstHistorySum S t (W : Set _) ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-c * t) * W.card))

/-- Eq. (3.34) [`eq:interface-perturbed-auxiliary-budget`]: the a priori
bound for the auxiliary histories of every matching sector, uniformly in the sector. -/
theorem interfaceLiftFirstAuxiliaryBudget : InterfaceLiftFirstAuxiliaryBudgetStatement := by
  obtain ⟨C₃, t₃, hC₃, h3⟩ := cylLiftFirstHistorySum_le_lowerSum
  obtain ⟨C₁, t₁, hC₁, h1⟩ := cylLiftFirstAxisStage_bound
  have hM : 0 < max C₃ C₁ := lt_of_lt_of_le hC₃ (le_max_left _ _)
  refine ⟨max C₃ C₁ * (1 + Real.exp (1 / 64) + Real.exp (2 / 64)), 1 / 64,
    max (max t₃ (t₁ + 2)) (64 * Real.log (max C₃ C₁) + 2), by positivity, by norm_num, ?_⟩
  intro t ht S W hW
  have hexp : Real.exp (-(1 / 64) * t) = Real.exp (-t / 64) := by congr 1; ring
  rw [hexp]
  by_cases hN : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2
  swap
  · have hN0 : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 = 0 := Nat.eq_zero_of_not_pos hN
    simp only [auxiliaryLiftFirstHistorySum, if_neg hN]
    exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by positivity))
  have ht3 : t₃ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht1 : t₁ + 2 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have htl : 64 * Real.log (max C₃ C₁) + 2 ≤ t := (le_max_right _ _).trans ht
  unfold auxiliaryLiftFirstHistorySum
  rw [if_pos hN]
  -- notation
  let P := auxiliaryPeriodMap S
  let φ := auxiliaryReference S
  have hinj : CylNoVerticalPeriod P := cylNoVerticalPeriod_auxiliary S hN
  have hfin : CylFiniteIndex P := cylFiniteIndex_auxiliary S hN
  have hperφ : CylPeriodic P φ := auxiliaryReference_periodic S
  have hendsφ : HasVerticalEnds φ := auxiliaryReference_hasVerticalEnds S hN
  let a₀ : Prop := lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0
  let a₁ : Prop := lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0
  let ε₃ : ℝ := C₃ * Real.exp (-t / 64)
  let u : ℝ := t - ε₃
  let ε₁ : ℝ := C₁ * Real.exp (-u / 64)
  let v : ℝ := u - ε₁
  let ε₂ : ℝ := C₁ * Real.exp (-v / 64)
  obtain ⟨⟨hu, hv⟩, hsum⟩ := auxiliaryBudget_rates C₃ C₁ t u ε₁ v hC₃ hC₁ htl rfl rfl rfl
  have hε₁0 : 0 ≤ ε₁ := by positivity
  have hWφ : (W : Set (CylOrientedFace P)) ⊆ cylFaces P φ := hW
  let Ψ : CylTwoStepHistory P φ (auxiliaryReference_isMonotone S) → Prop :=
    CylLowerAdmissible a₀ a₁
  let f : {X : AuxiliaryInterfaceHistory S // X.history.LiftFirstExpandedFootprintsIn (W : Set _)} →
      {Y : CylCompleteHistory P φ (auxiliaryReference_isMonotone S) //
        Y.LiftFirstExpandedFootprintsIn (W : Set _) ∧ Ψ Y.lower} :=
    fun X => ⟨X.val.history, X.2, X.val.lowerAdmissible⟩
  have hf : Function.Injective f := fun X Y h =>
    Subtype.ext (AuxiliaryInterfaceHistory.ext' (congrArg Subtype.val h))
  have hE1 := ENNReal.tsum_comp_le_tsum_of_injective hf
    (fun Y => ENNReal.ofReal (Real.exp (-t * Y.val.excess)))
  -- step E2: the third stage
  have hE2 := h3 t ht3 P hinj hfin φ (auxiliaryReference_isMonotone S) hperφ hendsφ W hWφ Ψ
  -- step E3: the lower stages
  have hanti0 : AntitoneIn 0 φ := antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) 0
  have hIn : ∀ O : CylOuterLayer P φ, (a₁ → HasFiberEnds 1 O.intermediate) →
      ∀ B : Finset (CylOrientedFace P),
      (∑' F : {F : Finset (CylAxisDefect P 1 O.intermediate) //
          CylLiftFirstAxisFamilyAllowed 1 O.intermediate (B : Set _) F ∧ (¬ a₁ → F = ∅)},
        ∏ d ∈ F.1, cylAxisWeight u O.intermediate d) ≤
        ENNReal.ofReal (Real.exp (ε₁ * B.card)) := by
    intro O hends B
    by_cases ha : a₁
    · have hN1 : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 := Nat.pos_of_ne_zero ha
      have hb := h1 u (by linarith) P 1 (cylRotNoVerticalPeriod_auxiliary S 1 hN1)
        (cylRotFiniteIndex_auxiliary S 1 hN1) O.intermediate O.intermediatePeriodic.1
        (hends ha) (antitoneIn1_of_hmsosSurface O.intermediateHmsos) B
      refine le_trans ?_ hb
      let f : {F : Finset (CylAxisDefect P 1 O.intermediate) //
          CylLiftFirstAxisFamilyAllowed 1 O.intermediate (B : Set _) F ∧ (¬ a₁ → F = ∅)} →
          {F : Finset (CylAxisDefect P 1 O.intermediate) //
            CylLiftFirstAxisFamilyAllowed 1 O.intermediate (B : Set _) F} := fun F => ⟨F.1, F.2.1⟩
      have hf : Function.Injective f := fun F G h => by
        apply Subtype.ext
        have h' : (f F).1 = (f G).1 := by rw [h]
        exact h'
      exact ENNReal.tsum_comp_le_tsum_of_injective hf
        (fun F => ∏ d ∈ F.1, cylAxisWeight u O.intermediate d)
    · refine (tsum_prod_le_one_of_empty _ _ (fun F hF => hF.2 ha)).trans ?_
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by positivity))
  have hOut : (∑' F : {F : Finset (CylAxisDefect P 0 φ) //
        CylLiftFirstAxisFamilyAllowed 0 φ (W : Set _) F ∧ (¬ a₀ → F = ∅)},
        ∏ d ∈ F.1, cylAxisWeight (u - ε₁) φ d) ≤ ENNReal.ofReal (Real.exp (ε₂ * W.card)) := by
    by_cases ha : a₀
    · have hN0 : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 := Nat.pos_of_ne_zero ha
      have hb := h1 (u - ε₁) (by linarith) P 0 (cylRotNoVerticalPeriod_auxiliary S 0 hN0)
        (cylRotFiniteIndex_auxiliary S 0 hN0) φ hperφ (auxiliaryReference_hasFiberEnds S 0 ha)
        hanti0 W
      refine le_trans ?_ hb
      let f : {F : Finset (CylAxisDefect P 0 φ) //
          CylLiftFirstAxisFamilyAllowed 0 φ (W : Set _) F ∧ (¬ a₀ → F = ∅)} →
          {F : Finset (CylAxisDefect P 0 φ) //
            CylLiftFirstAxisFamilyAllowed 0 φ (W : Set _) F} := fun F => ⟨F.1, F.2.1⟩
      have hf : Function.Injective f := fun F G h => by
        apply Subtype.ext
        have h' : (f F).1 = (f G).1 := by rw [h]
        exact h'
      exact ENNReal.tsum_comp_le_tsum_of_injective hf
        (fun F => ∏ d ∈ F.1, cylAxisWeight (u - ε₁) φ d)
    · refine (tsum_prod_le_one_of_empty _ _ (fun F hF => hF.2 ha)).trans ?_
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by positivity))
  have hEn0 : a₀ → CylFamilyEnergyAdd P 0 φ := fun ha => by
    have hN0 : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 := Nat.pos_of_ne_zero ha
    exact cylFamilyEnergyAdd_of (cylRotNoVerticalPeriod_auxiliary S 0 hN0)
      (cylRotFiniteIndex_auxiliary S 0 hN0) hperφ (auxiliaryReference_hasFiberEnds S 0 ha) hanti0
  have hEn1 : ∀ O : CylOuterLayer P φ, a₁ → HasFiberEnds 1 O.intermediate →
      CylFamilyEnergyAdd P 1 O.intermediate := fun O ha hends => by
    have hN1 : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 := Nat.pos_of_ne_zero ha
    exact cylFamilyEnergyAdd_of (cylRotNoVerticalPeriod_auxiliary S 1 hN1)
      (cylRotFiniteIndex_auxiliary S 1 hN1) O.intermediatePeriodic.1 hends
      (antitoneIn1_of_hmsosSurface O.intermediateHmsos)
  have hE3 := cylLiftFirstLowerSum_le_of_stages (hφ := auxiliaryReference_isMonotone S) hinj hfin hperφ
    hendsφ W hWφ a₀ a₁ u ε₁ ε₂ hEn0 hEn1 hOut hIn
  -- assembly
  calc (∑' X : {X : AuxiliaryInterfaceHistory S // X.history.LiftFirstExpandedFootprintsIn (W : Set _)},
        ENNReal.ofReal (Real.exp (-t * X.1.history.excess)))
      ≤ _ := hE1
    _ ≤ _ := hE2
    _ ≤ ENNReal.ofReal (Real.exp (ε₃ * W.card)) *
        ENNReal.ofReal (Real.exp ((ε₁ + ε₂) * W.card)) := mul_le_mul' le_rfl hE3
    _ = ENNReal.ofReal (Real.exp ((ε₃ + ε₁ + ε₂) * W.card)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2
        ring
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right hsum (by positivity)

end
end TiltedIsing.Impl.Interface

/-!
## Auxiliary history budget, eq. (3.34) [`eq:interface-perturbed-auxiliary-budget`] and 

`theorem interfaceLiftFirstAuxiliaryBudget: InterfaceLiftFirstAuxiliaryBudgetStatement`

* The absolute constants `C`, `c` and `t₀` precede the inverse temperature, sector and window.
* The quantifier ranges over every matching sector, and `W` is a finite set of its oriented reference orbits.
* `auxiliaryLiftFirstHistorySum` uses the revised expanded footprint in all three stages and
 weights each admissible history by `exp (-t * excess)`. An inactive vertical step gives the single empty history.
* The right-hand side is the source bound `exp (C * exp (-c * t) * W.card)`.
-/
