-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorEnlargedGroups
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryEnvelope
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryCost

/-! # Numerical bounds on the regrouped auxiliary windows -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal Topology
noncomputable section

/-- The absolute envelope of the thin terms of the actual active auxiliary
coefficient, at fixed geometry and weight temperature (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
def auxiliaryGasRegroupedThinEnvelope {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector)
    (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (t : ℝ) (P : Finset (U.family.Plaquette (some s))) : ℝ≥0∞ :=
  let G := auxiliaryNormalizedGasData U s t
  let D := auxiliaryNormalizedGasData U s 0
  let Q := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose
  ∑' F : {F : Finset G.Config // ValidFamily G.ov F},
    if mixedComponents Q F.val = {F.val} ∧ mixedFamilyPattern Q F.val = P ∧
      β ^ (-(1 / 10 : ℝ)) * (P.card : ℝ) ≤
        ∑ g ∈ F.val.filter (fun g =>
          ((D.pattern g).card : ℝ) ≤ interfaceHistoryBudget β * auxiliaryGasCost U s g),
            ((D.pattern g).card : ℝ)
    then G.absWeight (familyConfig F.val) else 0

/-- The thin absolute envelope of a single regrouped auxiliary block obeys
the decay rate at its enlarged window size. The predicate selects the
actual overlap block and the source high-cost mass test at the doubled
budget (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGas_regroupedThinEnvelope_thinRate {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop, ∀ (s : U.family.Sector)
      (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
      (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R),
      ∀ (P : Finset (U.family.Plaquette (some s))),
      P ⊆ interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s)) →
      auxiliaryGasRegroupedThinEnvelope U s hS β L hL R hR β P ≤
        ENNReal.ofReal (Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (P.card : ℝ))) := by
  filter_upwards [auxiliaryGasFamilyThinWindowEnvelope_thinRate U] with β hb
  intro s hS L hL R hR P hP
  unfold auxiliaryGasRegroupedThinEnvelope
  dsimp only
  let G := auxiliaryNormalizedGasData U s β
  let D := auxiliaryNormalizedGasData U s 0
  let Q := (auxiliaryGas_exists_enlargedGroupWindows U s hS β L hL R hR).choose
  have hpat (g : G.Config) : G.pattern g = D.pattern g :=
    congrArg (fun f => g.support.biUnion f) (auxiliaryGas_foot_eq U s β 0)
  have hQ := (auxiliaryGas_exists_enlargedGroupWindows U s hS β L hL R hR).choose_spec.2
  refine le_trans ?_ (hb s hS P hP)
  unfold auxiliaryGasFamilyThinWindowEnvelope
  apply ENNReal.tsum_le_tsum
  intro F
  split
  · rename_i hF
    have hmem : F.val ∈ mixedComponents Q F.val := by rw [hF.1]; exact Finset.mem_singleton_self _
    have hcover := ((hQ F.val).2 F.val hmem).1
    rw [hF.2.1] at hcover
    unfold GasData.pattern at hcover
    rw [auxiliaryGas_foot_eq U s 0 β] at hcover
    have htest := hF.2.2
    change β ^ (-(1 / 10 : ℝ)) * (P.card : ℝ) ≤
      ∑ g ∈ F.val.filter (fun g =>
        ((D.pattern g).card : ℝ) ≤ interfaceHistoryBudget β * auxiliaryGasCost U s g),
          ((D.pattern g).card : ℝ) at htest
    simp_rw [← hpat] at htest
    rw [ite_eq_left ⟨hcover, htest⟩]
  · exact bot_le

/-- The absolute envelope of the fat terms over the actual enlarged overlap blocks
(Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). The geometry is fixed at β and the weight temperature is t. -/
def auxiliaryGasRegroupedFatEnvelope {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (t : ℝ) (P : Finset (U.family.Plaquette (some s))) : ℝ≥0∞ :=
  let Q := (auxiliaryGas_exists_enlargedGroupWindows U s hS β L hL R hR).choose
  let G := auxiliaryNormalizedGasData U s t
  let D := auxiliaryNormalizedGasData U s 0
  ∑' F : {F : Finset G.Config // ValidFamily G.ov F},
    if mixedComponents Q F.val = {F.val} ∧ mixedFamilyPattern Q F.val = P ∧
      (∑ g ∈ F.val.filter (fun g =>
        ((D.pattern g).card : ℝ) ≤ interfaceHistoryBudget β * auxiliaryGasCost U s g),
          ((D.pattern g).card : ℝ)) < β ^ (-(1 / 10 : ℝ)) * (P.card : ℝ)
    then G.absWeight (familyConfig F.val) else 0

/-- The complementary fat absolute sum over the same actual regrouped
auxiliary blocks is bounded by the absolute gas on their enlarged contact
window. The resulting exponential rate tends to zero (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGas_regroupedFatEnvelope_vanishingRate {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (s : U.family.Sector)
        (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
        (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R),
        ∀ (P : Finset (U.family.Plaquette (some s))),
          P ⊆ interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s)) →
          auxiliaryGasRegroupedFatEnvelope U s hS β L hL R hR β P ≤
            ENNReal.ofReal (Real.exp (η β * (P.card : ℝ))) := by
  obtain ⟨η, hη, hb⟩ := auxiliaryGasWindowAbsSum_vanishingRate U
  refine ⟨η, hη, ?_⟩
  filter_upwards [hb] with β hb
  intro s hS L hL R hR P hP
  unfold auxiliaryGasRegroupedFatEnvelope
  dsimp only
  let G := auxiliaryNormalizedGasData U s β
  let Q := (auxiliaryGas_exists_enlargedGroupWindows U s hS β L hL R hR).choose
  have hQ := (auxiliaryGas_exists_enlargedGroupWindows U s hS β L hL R hR).choose_spec.2
  let w (g : G.Config) := if G.pattern g ⊆ P then G.absWeight g else 0
  have hbound : (∑' g : G.Config, w g) ≤ _ := hb s hS P hP
  rw [markedGas_tsum_eq G.ov G.ov_symm w] at hbound
  refine le_trans ?_ hbound
  apply ENNReal.tsum_le_tsum
  intro F
  split
  · rename_i hF
    have hmem : F.val ∈ mixedComponents Q F.val := by rw [hF.1]; exact Finset.mem_singleton_self _
    have hcover := ((hQ F.val).2 F.val hmem).1
    rw [hF.2.1] at hcover
    unfold GasData.pattern at hcover
    rw [auxiliaryGas_foot_eq U s 0 β] at hcover
    exact (ite_eq_left hcover : w (familyConfig F.val) = G.absWeight (familyConfig F.val)).ge
  · exact bot_le

end
end TiltedIsing.Impl.RG
