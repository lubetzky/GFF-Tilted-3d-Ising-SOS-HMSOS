-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryAbsoluteBudget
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
def interfaceAuxiliaryMarkedWindowAbsSum (t : ℝ) (W : Finset (CylOrientedFace P)) : ℝ≥0∞ :=
  if 0 < lozengeCount (S).n (S).Θ₁ (S).Θ₂ (S).matching 2 then
    ∑' X : {X : AuxiliaryInterfaceHistory S // X.history.ExpandedFootprintsIn (W : Set _)},
      ∑' m : AuxiliaryHistoryMarkConfig U s X.1,
        if ∀ a ∈ m.support,
          auxiliaryMarkFootprint U s X.1 a ⊆ auxiliaryWindowContactFaces U s W
        then ENNReal.ofReal |auxiliaryHistoryMarkedConfigWeight U s t X.1 m| else 0
  else
    ∑' c : AuxiliaryReferenceMark U s →₀ ℕ,
      if ∀ m ∈ c.support, auxiliaryReferenceMarkFootprint U s m ⊆ auxiliaryWindowContactFaces U s W
      then ENNReal.ofReal |auxiliaryReferenceConfigWeight U s t c| else 0

/-- The matching-cylinder absolute budget of Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]. The rate
`δₜ = U.normC * exp (-U.normc * t)` works uniformly in the matching. -/
theorem interfaceAuxiliaryMarkedAllSectors_absBudget :
    ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ t ≥ t₀, ∀ (s : U.family.Sector)
      (W : Finset (CylOrientedFace (auxiliaryPeriodMap (U.sectorEquiv s)))),
      (W : Set _) ⊆ cylOrientedFace (auxiliaryPeriodMap (U.sectorEquiv s)) ''
        orientedReferenceFaces (auxiliaryReference (U.sectorEquiv s)) →
      interfaceAuxiliaryMarkedWindowAbsSum U s t W ≤
        ENNReal.ofReal (Real.exp ((3 * (U.normC * Real.exp (-U.normc * t)) +
          C * Real.exp (-c * (t - U.normC * Real.exp (-U.normc * t)))) * (W.card : ℝ))) := by
  obtain ⟨C, c, t₁, hC, hc, hb⟩ := interfaceAuxiliaryMarkedWindow_absBudget U
  refine ⟨C, c, max U.threshold t₁, hC, hc, ?_⟩
  intro t ht s W hW
  unfold interfaceAuxiliaryMarkedWindowAbsSum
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

/-!
## `interfaceAuxiliaryMarkedAllSectors_absBudget`

```lean
theorem interfaceAuxiliaryMarkedAllSectors_absBudget :
    ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ t ≥ t₀, ∀ (s : U.family.Sector)
      (W : Finset (CylOrientedFace (auxiliaryPeriodMap (U.sectorEquiv s)))),
      (W : Set _) ⊆ cylOrientedFace (auxiliaryPeriodMap (U.sectorEquiv s)) ''
        orientedReferenceFaces (auxiliaryReference (U.sectorEquiv s)) →
      interfaceAuxiliaryMarkedWindowAbsSum U s t W ≤
        ENNReal.ofReal (Real.exp ((3 * (U.normC * Real.exp (-U.normc * t)) +
          C * Real.exp (-c * (t - U.normC * Real.exp (-U.normc * t)))) * (W.card : ℝ)))
```

* Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]. The fixed `U : InterfacePerturbation C₀` is the admissible perturbation.
* The temperature ranges over the a priori regime. The constants precede both the temperature and matching.
* `s` selects the matching. The type of `W` and the reference-image premise give a finite set of
  reference face orbits on its own cylinder.
* `interfaceAuxiliaryMarkedWindowAbsSum` is the sum of absolute weights with histories and marks
  supported in the window. The branch `N₃ = 0` has only reference marks.
* The right side uses the source factor `3`, the contact rate `δₜ`, and the auxiliary budget rate
  at the shifted temperature. The bound `δₜ ≤ C' exp (-c' t)` holds with equality for
  `C' = U.normC`, `c' = U.normc`.
-/

end
end TiltedIsing.Impl.Interface
