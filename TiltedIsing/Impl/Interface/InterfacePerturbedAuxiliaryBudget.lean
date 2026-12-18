-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCylThirdStagePred
public import TiltedIsing.Impl.Interface.InterfacePerturbedCylSectorStages
public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryBudgetRates
public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv
public import TiltedIsing.Impl.Sos.SmallLocalitySupport

/-! # The a priori bound for the auxiliary histories of a matching sector

`lem:interface-perturbed-auxiliary-sorting`, display `eq:interface-perturbed-auxiliary-budget`
(Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]): the successive use of the three one-step a priori bounds
(the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]) over the cylinder `ℤ³/Γ_M`. The third step is `cylHistorySum_le_lowerSum_pred`, the
second and first steps are `cylLowerSum_le_of_stages` with the stage bound `cylAxisStage_bound` in the
directions `1` and `0`, and the rates are combined in `auxiliaryBudget_rates`. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section
open scoped Classical

/-- A separated family of nonempty defects whose patch combination is the reference is empty. -/
theorem cylDefects_empty_of_patch_eq {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i : Fin 3}
    {R : Cube → Bool} (F : Finset (CylAxisDefect P i R)) (hF : CylAxisDefectFamilySeparated F)
    (hne : ∀ d ∈ F, d.support.Nonempty) (heq : combineCylAxisDefectFamily P i R F hF = R) :
    F = ∅ := by
  by_contra hFne
  obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hFne
  obtain ⟨v, hv⟩ := hne d hd
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective v
  have hx : x ∈ axisDefectSupport i d.configuration R := by
    rw [d.supportLiftEq]
    exact hv
  rw [axisDefectSupport_eq_changedCube_image] at hx
  obtain ⟨c, hc, hcx⟩ := hx
  have hcl : axisPlanePoint i c ∈ cylAxisSupportLift P i d.support := by
    change (QuotientAddGroup.mk (axisPlanePoint i c) : CylAxisSquareTorus P i) ∈ d.support
    rw [hcx]; exact hv
  have := combineCylAxisDefectFamily_eq_on_support F hF d hd c hcl
  rw [heq] at this
  exact hc this.symm

theorem AuxiliaryInterfaceHistory.ext' {S : InterfaceMatchingSector}
    {X Y : AuxiliaryInterfaceHistory S} (h : X.history = Y.history) : X = Y := by
  cases X
  cases Y
  cases h
  rfl

/-- The sector conventions of an auxiliary history are the admissibility of its lower part. -/
theorem AuxiliaryInterfaceHistory.lowerAdmissible {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) :
    CylLowerAdmissible (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0)
      (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0) X.history.lower := by
  refine ⟨fun h0 => ?_, fun h0 => (X.outerStep.2 h0).2, fun h1 => ?_, fun h1 => ?_⟩
  · have h0' : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 = 0 := not_not.mp h0
    refine cylDefects_empty_of_patch_eq _ X.history.lower.outerSeparated
      X.history.lower.outerSupportsNonempty ?_
    rw [← X.history.lower.intermediateIsPatch]
    exact X.outerStep.1 h0'
  · have h1' : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 = 0 := not_not.mp h1
    refine cylDefects_empty_of_patch_eq _ X.history.lower.innerSeparated
      X.history.lower.innerSupportsNonempty ?_
    rw [← X.history.lower.finalIsPatch]
    exact X.innerStep.1 h1'
  · exact ⟨(X.innerStep.2 h1).2.1, (X.innerStep.2 h1).2.2⟩

theorem tsum_prod_le_one_of_empty {α : Type} (p : Finset α → Prop) (w : α → ℝ≥0∞)
    (h : ∀ F, p F → F = ∅) :
    (∑' F : {F : Finset α // p F}, ∏ d ∈ F.1, w d) ≤ 1 := by
  by_cases hne : Nonempty {F : Finset α // p F}
  · obtain ⟨F0⟩ := hne
    rw [tsum_eq_single F0 (fun b hb => absurd (Subtype.ext ((h _ b.2).trans (h _ F0.2).symm)) hb)]
    rw [h _ F0.2]
    simp
  · rw [not_nonempty_iff] at hne
    simp [tsum_empty]

/-- Eq. (3.34) [`eq:interface-perturbed-auxiliary-budget`]: the a priori
bound for the auxiliary histories of every matching sector, uniformly in the sector. -/
theorem interfacePerturbedAuxiliaryBudget : InterfacePerturbedAuxiliaryBudgetStatement := by
  obtain ⟨C₃, t₃, hC₃, h3⟩ := cylHistorySum_le_lowerSum_pred
  obtain ⟨C₁, t₁, hC₁, h1⟩ := cylAxisStage_bound
  have hM : 0 < max C₃ C₁ := lt_of_lt_of_le hC₃ (le_max_left _ _)
  refine ⟨max C₃ C₁ * (1 + Real.exp (1 / 64) + Real.exp (2 / 64)), 1 / 64,
    max (max t₃ (t₁ + 2)) (64 * Real.log (max C₃ C₁) + 2), by positivity, by norm_num, ?_⟩
  intro t ht S W hW
  have hexp : Real.exp (-(1 / 64) * t) = Real.exp (-t / 64) := by congr 1; ring
  rw [hexp]
  by_cases hN : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2
  swap
  · have hN0 : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 = 0 := Nat.eq_zero_of_not_pos hN
    have := auxiliaryHistorySum_le_of_noVertical S t W
      (max C₃ C₁ * (1 + Real.exp (1 / 64) + Real.exp (2 / 64))) (1 / 64) (by positivity) hN0
    rwa [hexp] at this
  have ht3 : t₃ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht1 : t₁ + 2 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have htl : 64 * Real.log (max C₃ C₁) + 2 ≤ t := (le_max_right _ _).trans ht
  unfold auxiliaryHistorySum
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
  -- step E1: embed the auxiliary histories
  let Ψ : CylTwoStepHistory P φ (auxiliaryReference_isMonotone S) → Prop :=
    fun h => CylLowerAdmissible a₀ a₁ h
  have hE1 : (∑' X : {X : AuxiliaryInterfaceHistory S // X.history.ExpandedFootprintsIn (W : Set _)},
      ENNReal.ofReal (Real.exp (-t * X.1.history.excess))) ≤
      ∑' Y : {Y : CylCompleteHistory P φ (auxiliaryReference_isMonotone S) //
        Y.OldFootprintsIn (W : Set _) ∧ Ψ Y.lower},
        ENNReal.ofReal (Real.exp (-t * Y.1.excess)) := by
    let Φ : {X : AuxiliaryInterfaceHistory S // X.history.ExpandedFootprintsIn (W : Set _)} →
        {Y : CylCompleteHistory P φ (auxiliaryReference_isMonotone S) //
          Y.OldFootprintsIn (W : Set _) ∧ Ψ Y.lower} :=
      fun X => ⟨X.1.history, X.1.history.OldFootprintsIn_of_expanded X.2, X.1.lowerAdmissible⟩
    have hΦ : Function.Injective Φ := by
      intro X Y h
      exact Subtype.ext (AuxiliaryInterfaceHistory.ext' (congrArg Subtype.val h))
    exact ENNReal.tsum_comp_le_tsum_of_injective hΦ
      (fun Y => ENNReal.ofReal (Real.exp (-t * Y.1.excess)))
  -- step E2: the third stage
  have hE2 := h3 t ht3 P hinj hfin φ (auxiliaryReference_isMonotone S) hperφ hendsφ W hWφ Ψ
  -- step E3: the lower stages
  have hanti0 : AntitoneIn 0 φ := antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) 0
  have hIn : ∀ O : CylOuterLayer P φ, (a₁ → HasFiberEnds 1 O.intermediate) →
      ∀ B : Finset (CylOrientedFace P),
      (∑' F : {F : Finset (CylAxisDefect P 1 O.intermediate) //
          CylAxisFamilyAllowed 1 O.intermediate (B : Set _) F ∧ (¬ a₁ → F = ∅)},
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
          CylAxisFamilyAllowed 1 O.intermediate (B : Set _) F ∧ (¬ a₁ → F = ∅)} →
          {F : Finset (CylAxisDefect P 1 O.intermediate) //
            CylAxisFamilyAllowed 1 O.intermediate (B : Set _) F} := fun F => ⟨F.1, F.2.1⟩
      have hf : Function.Injective f := fun F G h => by
        apply Subtype.ext
        have h' : (f F).1 = (f G).1 := by rw [h]
        exact h'
      exact ENNReal.tsum_comp_le_tsum_of_injective hf
        (fun F => ∏ d ∈ F.1, cylAxisWeight u O.intermediate d)
    · refine (tsum_prod_le_one_of_empty _ _ (fun F hF => hF.2 ha)).trans ?_
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by positivity))
  have hOut : (∑' F : {F : Finset (CylAxisDefect P 0 φ) //
        CylAxisFamilyAllowed 0 φ (W : Set _) F ∧ (¬ a₀ → F = ∅)},
        ∏ d ∈ F.1, cylAxisWeight (u - ε₁) φ d) ≤ ENNReal.ofReal (Real.exp (ε₂ * W.card)) := by
    by_cases ha : a₀
    · have hN0 : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 := Nat.pos_of_ne_zero ha
      have hb := h1 (u - ε₁) (by linarith) P 0 (cylRotNoVerticalPeriod_auxiliary S 0 hN0)
        (cylRotFiniteIndex_auxiliary S 0 hN0) φ hperφ (auxiliaryReference_hasFiberEnds S 0 ha)
        hanti0 W
      refine le_trans ?_ hb
      let f : {F : Finset (CylAxisDefect P 0 φ) //
          CylAxisFamilyAllowed 0 φ (W : Set _) F ∧ (¬ a₀ → F = ∅)} →
          {F : Finset (CylAxisDefect P 0 φ) //
            CylAxisFamilyAllowed 0 φ (W : Set _) F} := fun F => ⟨F.1, F.2.1⟩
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
  have hE3 := cylLowerSum_le_of_stages (hφ := auxiliaryReference_isMonotone S) hinj hfin hperφ
    hendsφ W hWφ a₀ a₁ u ε₁ ε₂ hEn0 hEn1 hOut hIn
  -- assembly
  calc (∑' X : {X : AuxiliaryInterfaceHistory S // X.history.ExpandedFootprintsIn (W : Set _)},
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
end

/-!
## `lem:interface-perturbed-auxiliary-sorting`, display
`eq:interface-perturbed-auxiliary-budget` (Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`])

```lean
theorem interfacePerturbedAuxiliaryBudget: InterfacePerturbedAuxiliaryBudgetStatement
```

where `InterfacePerturbedAuxiliaryBudgetStatement` is the statement in
`InterfacePerturbedAuxiliaryHistorySector.lean` (constants chosen before the sector `S`, the window
`W`, and `t ≥ t₀`; `auxiliaryHistorySum S t W ≤ exp(C e^{-ct} |W|)`).

* No premise is added to the statement; the proof ingredients are theorems:
 `cylHistorySum_le_lowerSum_pred` (third step), `cylLowerSum_le_of_stages` with
 `cylAxisStage_bound` (second and first steps, directions `1`, `0`), `auxiliaryBudget_rates`.
* Accepted readings (see the carrier statement): the exact
 case split of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`] (`outerStep`, `innerStep`), and the active-direction clauses
 (first-exit end test of the sorting fibre for the defects, ends of the intermediate surface on the
 active inner fibre) of the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`].
* Not covered here: the identification of the windowed sums at `M_Γ` with the physical
 expanded-footprint sums; node 4 is in `InterfacePerturbedPositivePrimitive.lean`.
-/
