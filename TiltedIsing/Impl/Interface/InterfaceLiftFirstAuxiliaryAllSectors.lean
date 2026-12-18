-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryAbsoluteBudget
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryReferenceBudget
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # All-sector finite-window budget and the jointly convergent active expansion -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S" => U.sectorEquiv s
local notation "P" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S

/-- The absolute sum of the labelled configurations of a matching cylinder inside a finite
reference window. In the inactive vertical sector there are only reference marks. -/
def interfaceLiftFirstAuxiliaryMarkedWindowAbsSum (t : ℝ) (W : Finset (CylOrientedFace P)) : ℝ≥0∞ :=
  if hS : 0 < lozengeCount (S).n (S).Θ₁ (S).Θ₂ (S).matching 2 then
    ∑' X : {X : AuxiliaryInterfaceHistory S // X.history.LiftFirstExpandedFootprintsIn (W : Set _)},
      ∑' m : AuxiliaryLiftFirstHistoryMarkConfig U s X.1 hS,
        if ∀ a ∈ m.support,
          auxiliaryLiftFirstMarkFootprint U s X.1 hS a ⊆ auxiliaryWindowContactFaces U s W
        then ENNReal.ofReal |auxiliaryLiftFirstHistoryMarkedConfigWeight U s t X.1 hS m| else 0
  else
    ∑' c : AuxiliaryReferenceMark U s →₀ ℕ,
      if ∀ m ∈ c.support, auxiliaryReferenceMarkFootprint U s m ⊆ auxiliaryWindowContactFaces U s W
      then ENNReal.ofReal |auxiliaryReferenceConfigWeight U s t c| else 0

/-- The matching-cylinder absolute budget of Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]. The rate
`δₜ = U.normC * exp (-U.normc * t)` works uniformly in the matching. -/
theorem interfaceLiftFirstAuxiliaryMarkedAllSectors_absBudget :
    ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ t ≥ t₀, ∀ (s : U.family.Sector)
      (W : Finset (CylOrientedFace (auxiliaryPeriodMap (U.sectorEquiv s)))),
      (W : Set _) ⊆ cylOrientedFace (auxiliaryPeriodMap (U.sectorEquiv s)) ''
        orientedReferenceFaces (auxiliaryReference (U.sectorEquiv s)) →
      interfaceLiftFirstAuxiliaryMarkedWindowAbsSum U s t W ≤
        ENNReal.ofReal (Real.exp ((3 * (U.normC * Real.exp (-U.normc * t)) +
          C * Real.exp (-c * (t - U.normC * Real.exp (-U.normc * t)))) * (W.card : ℝ))) := by
  obtain ⟨C, c, t₁, hC, hc, hb⟩ := interfaceLiftFirstAuxiliaryMarkedWindow_absBudget U
  refine ⟨C, c, max U.threshold t₁, hC, hc, ?_⟩
  intro t ht s W hW
  unfold interfaceLiftFirstAuxiliaryMarkedWindowAbsSum
  split
  · rename_i hS
    exact hb t ((le_max_right _ _).trans ht) s hS W hW
  · refine (auxiliaryReferenceConfig_local_abs_le U s t ((le_max_left _ _).trans ht) _).trans ?_
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    let δ := U.normC * Real.exp (-U.normc * t)
    have hδ : 0 ≤ δ := mul_nonneg U.normC_pos.le (Real.exp_nonneg _)
    have hcard : ((auxiliaryWindowContactFaces U s W).card : ℝ) ≤ W.card := by
      exact_mod_cast Finset.card_image_le
    have hWδ := mul_nonneg (Nat.cast_nonneg (α := ℝ) W.card) hδ
    have hr := mul_nonneg (mul_nonneg hC.le (Real.exp_nonneg (-c * (t - δ))))
      (Nat.cast_nonneg (α := ℝ) W.card)
    change _ * δ ≤ (3 * δ + C * Real.exp (-c * (t - δ))) * W.card
    nlinarith [mul_le_mul_of_nonneg_right hcard hδ]

end
end TiltedIsing.Impl.Interface

/-!
## Revised all-sector absolute budget, Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`] and 

`theorem interfaceLiftFirstAuxiliaryMarkedAllSectors_absBudget`

* The perturbation is fixed before the constants and the common threshold.
* Every sufficiently large inverse temperature, every matching sector and every
 finite window of its reference faces enter after the threshold.
* The left side is the absolute sum of all factorial-weighted labelled terms
 supported in W, with the revised history footprints in the active branch and
 all reference-mark multiplicities in the inactive branch.
* The right side is the exponential bound in the window cardinality with rate
 3δ_t plus the shifted positive history budget rate.
-/
