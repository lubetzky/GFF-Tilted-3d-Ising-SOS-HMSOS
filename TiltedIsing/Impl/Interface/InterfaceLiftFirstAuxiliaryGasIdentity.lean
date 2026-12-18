-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryNormalizedConfig
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryJointExpansion
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryNormalizedConfig

/-! # Reindexing the active auxiliary primitive completion as a signed gas -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector) (t : ℝ)

local notation "S₀" => U.sectorEquiv s
local notation "G" => auxiliaryLiftFirstNormalizedGasData U s t

/-- The joint finite-multiplicity index of the active positive primitive completion. -/
abbrev AuxiliaryLiftFirstJointMarkConfig (hS : AuxiliarySectorVerticalActive S₀) :=
  Σ X : AuxiliaryInterfaceHistory S₀, AuxiliaryLiftFirstHistoryMarkConfig U s X hS

/-- All marks with positive multiplicity in this joint term are eligible. -/
def AuxiliaryLiftFirstJointEligible (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (p : AuxiliaryLiftFirstJointMarkConfig U s hS) : Prop :=
  ∀ m ∈ p.2.support, AuxiliaryLiftFirstActualMarkEligible U s p.1 hS m

/-- Omitting ineligible decorations removes only zero summands of the actual primitive series. -/
theorem auxiliaryLiftFirstJointWeight_zero_of_ineligible (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (p : AuxiliaryLiftFirstJointMarkConfig U s hS) (hp : ¬ AuxiliaryLiftFirstJointEligible U s hS p) :
    auxiliaryLiftFirstHistoryMarkedConfigWeight U s t p.1 hS p.2 = 0 := by
  have hw : ∃ m ∈ p.2.support, ¬ AuxiliaryLiftFirstActualMarkEligible U s p.1 hS m := by
    by_contra h
    apply hp
    intro m hm
    by_contra hh
    exact h ⟨m, hm, hh⟩
  obtain ⟨m, hm, hn⟩ := hw
  unfold auxiliaryLiftFirstHistoryMarkedConfigWeight Finsupp.prod
  dsimp only
  rw [Finset.prod_eq_zero hm, mul_zero]
  rw [auxiliaryLiftFirstActualMarkWeight_eq_zero_of_ineligible U s t p.1 hS m hn,
    zero_pow (Finsupp.mem_support_iff.mp hm), zero_div]

/-- The primitive marked histories with eligible support are precisely the valid normalized
gas configurations, with their original mark multiplicities. -/
def auxiliaryLiftFirstJointGasEquiv (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s)) :
    {p : AuxiliaryLiftFirstJointMarkConfig U s hS // AuxiliaryLiftFirstJointEligible U s hS p} ≃
      {g : (G).Config // (G).Valid g} := by
  let A (X : AuxiliaryInterfaceHistory S₀) :=
    {c : AuxiliaryLiftFirstHistoryMarkConfig U s X hS // ∀ m ∈ c.support, AuxiliaryLiftFirstActualMarkEligible U s X hS m}
  let B (F : AuxiliaryLiftFirstCompatibleBlocks S₀) := AuxiliaryLiftFirstNormalizedMarkOn U s t F.val →₀ ℕ
  let e₁ : {p : AuxiliaryLiftFirstJointMarkConfig U s hS // AuxiliaryLiftFirstJointEligible U s hS p} ≃
      Σ X : AuxiliaryInterfaceHistory S₀, A X :=
    { toFun := fun p => ⟨p.val.1, ⟨p.val.2, p.2⟩⟩
      invFun := fun p => ⟨⟨p.1, p.2.val⟩, p.2.2⟩ }
  let e₂ : (Σ X : AuxiliaryInterfaceHistory S₀, A X) ≃ Σ F : AuxiliaryLiftFirstCompatibleBlocks S₀, B F :=
    Equiv.sigmaCongr (auxiliaryLiftFirstNormalizedBlocksEquiv (S := U.sectorEquiv s) hS) fun X =>
      (Finsupp.restrictSupportEquiv {m | AuxiliaryLiftFirstActualMarkEligible U s X hS m} ℕ).trans
        (Finsupp.domCongr (auxiliaryLiftFirstEligibleMarkEquiv U s t X hS)).toEquiv
  exact e₁.trans (e₂.trans (auxiliaryLiftFirstGasValidConfigEquiv U s t))

/-- This reindexing preserves the actual excess weight and each labelled multiplicity factorial. -/
theorem auxiliaryLiftFirstJointGasEquiv_weight (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (p : {p : AuxiliaryLiftFirstJointMarkConfig U s hS // AuxiliaryLiftFirstJointEligible U s hS p}) :
    (G).weight (auxiliaryLiftFirstJointGasEquiv U s t hS p).val =
      auxiliaryLiftFirstHistoryMarkedConfigWeight U s t p.val.1 hS p.val.2 := by
  let X := p.val.1
  let e := auxiliaryLiftFirstEligibleMarkEquiv U s t X hS
  let a := p.val.2.subtypeDomain (AuxiliaryLiftFirstActualMarkEligible U s X hS)
  let b := Finsupp.domCongr e a
  let F := auxiliaryLiftFirstNormalizedBlocks (S := U.sectorEquiv s) hS X
  rw [GasData.weight_eq_prod _ (auxiliaryLiftFirstJointGasEquiv U s t hS p).2]
  change ((auxiliaryGasBlocksCounts F).sumElim b.extendDomain).prod (G).objWeight = _
  refine (Finsupp.prod_sumElim (auxiliaryGasBlocksCounts F)
    (b.extendDomain : (Σ x : (G).Lab, (G).Mk x) →₀ ℕ) (G).objWeight).trans ?_
  have hmul : (auxiliaryGasBlocksCounts F).prod ((G).objWeight ∘ Sum.inl) =
      Real.exp (-t * X.history.excess) := by
    rw [Finsupp.prod, auxiliaryGasBlocksCounts_support, (auxiliaryLiftFirstNormalizedBlocks_weightData U s hS X).1]
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro A hA
    simp [Function.comp_apply, GasData.objWeight, auxiliaryGasBlocksCounts, auxiliaryLiftFirstNormalizedGasData,
      Finsupp.onFinset_apply, hA]
  rw [hmul, auxiliaryLiftFirstHistoryMarkedConfigWeight]
  apply congrArg (Real.exp (-t * X.history.excess) * ·)
  change b.extendDomain.prod ((G).objWeight ∘ Sum.inr) = _
  rw [Finsupp.extendDomain_eq_embDomain_subtype, Finsupp.prod_embDomain]
  have hb : b = a.embDomain e.toEmbedding := by
    rw [Finsupp.embDomain_eq_mapDomain]
    exact Finsupp.equivMapDomain_eq_mapDomain e a
  rw [hb, Finsupp.prod_embDomain]
  have hp : ∀ m ∈ p.val.2.support, AuxiliaryLiftFirstActualMarkEligible U s X hS m := p.2
  rw [← Finsupp.prod_subtypeDomain_index hp]
  apply Finset.prod_congr rfl
  intro m _
  have hm : (G).mw (e m).val.1 (e m).val.2 =
      m.val.elim (auxiliaryReferenceMarkWeight U s t) (auxiliaryLiftFirstInteractionWeight U s t) :=
    auxiliaryLiftFirstEligibleMarkEquiv_weight U s t X hS m
  change ((G).mw (e m).val.1 (e m).val.2) ^ (a m) / ((a m).factorial : ℝ) =
    (m.val.elim (auxiliaryReferenceMarkWeight U s t) (auxiliaryLiftFirstInteractionWeight U s t)) ^
      (a m) / ((a m).factorial : ℝ)
  rw [hm]

/-- Statement for the active exact signed-gas clause of Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`].
The perturbation U is fixed before the common lower bound t₀. The statement
quantifies the temperature and each matching sector where the third stage is
active. The carrier is the actual matching cylinder, and each gas term is a
finite family of disjoint connected marked groups. The terms use signed
activities, and absolute summability holds on the same index. -/
theorem interfaceLiftFirstAuxiliaryPrimitive_eq_normalizedGas :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ s : U.family.Sector,
    AuxiliarySectorVerticalActive (U.sectorEquiv s) →
    let gas := auxiliaryLiftFirstNormalizedGasData U s t
    let w : {𝒢 : Finset gas.Config // ValidFamily gas.ov 𝒢} → ℝ :=
      fun 𝒢 => ∏ g ∈ 𝒢.val, gas.weight g
    Summable (fun 𝒢 => ‖w 𝒢‖) ∧
      interfacePerturbedPositivePrimitiveCompletion U s t = ENNReal.ofReal (∑' 𝒢, w 𝒢) := by
  obtain ⟨t₀, ht₀⟩ := interfaceLiftFirstAuxiliaryPrimitive_eq_jointMarkedSum U
  refine ⟨t₀, fun t ht s hs => ?_⟩
  let D := auxiliaryLiftFirstNormalizedGasData U s t
  let f (p : AuxiliaryLiftFirstJointMarkConfig U s hs) := auxiliaryLiftFirstHistoryMarkedConfigWeight U s t p.1 hs p.2
  have ⟨hSum, hPrim⟩ := ht₀ t ht s hs
  let e := auxiliaryLiftFirstJointGasEquiv U s t hs
  have he (p : {p : AuxiliaryLiftFirstJointMarkConfig U s hs // AuxiliaryLiftFirstJointEligible U s hs p}) :
      D.weight (e p).val = f p.val := auxiliaryLiftFirstJointGasEquiv_weight U s t hs p
  have hValid : Summable (fun g : {g : D.Config // D.Valid g} => ‖D.weight g.val‖) := by
    apply e.summable_iff.mp
    exact ((show Summable (fun p => ‖f p‖) from hSum).subtype _).congr (fun p => congrArg norm (he p).symm)
  have hWeightSupp : Function.support D.weight ⊆ {g | D.Valid g} := by
    intro g hg
    by_contra hn
    change ¬ D.Valid g at hn
    exact hg (by rw [GasData.weight, ite_eq_right hn])
  have hRawSupp : Function.support f ⊆ {p | AuxiliaryLiftFirstJointEligible U s hs p} := by
    intro p hp
    by_contra hn
    exact hp (auxiliaryLiftFirstJointWeight_zero_of_ineligible U s t hs p hn)
  have hTsum : (∑' g : D.Config, D.weight g) = ∑' p, f p := by
    rw [← tsum_subtype_eq_of_support_subset hWeightSupp, ← tsum_subtype_eq_of_support_subset hRawSupp]
    exact (e.tsum_eq (fun g => D.weight g.val)).symm.trans (tsum_congr he)
  refine ⟨?_, ?_⟩
  · have hFull : Summable (fun g : D.Config => ‖D.weight g‖) := by
      change Summable ((fun g : D.Config => ‖D.weight g‖) ∘
        (Subtype.val : {g : D.Config // D.Valid g} → D.Config)) at hValid
      apply (summable_subtype_iff_indicator.mp hValid).congr
      intro g
      by_cases hg : D.Valid g
      · exact Set.indicator_of_mem (show g ∈ {g | D.Valid g} from hg) _
      · refine (Set.indicator_of_notMem (show g ∉ {g | D.Valid g} from hg) _).trans ?_
        have hz : D.weight g = 0 := ite_eq_right hg
        exact norm_zero.symm.trans (congrArg norm hz).symm
    refine ((markedGasFamilyEquiv D.ov D.ov_symm).summable_iff.mpr hFull).congr fun F => ?_
    exact congrArg norm
      (familyConfig_prod D.ov D.weight (fun g g' h => GasData.weight_add h) D.weight_zero F.val F.2)
  · rw [← D.weight_tsum_eq, hTsum]
    exact hPrim

end
end TiltedIsing.Impl.Interface
