-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarFinalGroups

/-! # The thin and fat parts of the exact planar marked coefficient -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)
variable (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))

local notation "G" => auxiliaryLiftFirstPlanarWindowGas U φ T

/-- The high-cost mass of a final planar group counts the raw tiles of
those marked base groups whose mass times the doubled budget reaches
their raw size. The inequality at the threshold agrees with the torus
filter (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
def auxiliaryLiftFirstPlanarHighCostMass (t β : ℝ) (L : ℕ) (R : ℝ)
    (w : AuxiliaryLiftFirstPlanarSummand U φ T t β L R) : ℝ :=
  let size (g : AuxiliaryLiftFirstPlanarEnlargedAtom U φ T t β L R) :=
    ((G t).pattern g.val.val).card
  ∑ g ∈ w.val.filter (fun g =>
    (size g : ℝ) ≤ interfaceHistoryBudget β * auxiliaryLiftFirstPlanarGasCost U φ T g.val.val),
      (size g : ℝ)

/-- The planar analogue of the torus split uses absolute values of the
exact signed summand weights, with their occurrence multiplicities. -/
def auxiliaryLiftFirstPlanarSplitEnvelope (thin : Bool) (t β : ℝ) (L : ℕ) (R : ℝ) : ℝ≥0∞ :=
  ∑' w : AuxiliaryLiftFirstPlanarSummand U φ T t β L R,
    if decide (β ^ (-(1 / 10 : ℝ)) * (T.card : ℝ) ≤
      auxiliaryLiftFirstPlanarHighCostMass U φ T t β L R w) = thin then
      ENNReal.ofReal |∏ g ∈ w.val, (G t).weight g.val.val|
    else 0

/-- The two filters partition the actual planar absolute sum. -/
theorem auxiliaryLiftFirst_planarSplitEnvelope_add (t β : ℝ) (L : ℕ) (R : ℝ) :
    auxiliaryLiftFirstPlanarSplitEnvelope U φ T true t β L R +
      auxiliaryLiftFirstPlanarSplitEnvelope U φ T false t β L R =
        auxiliaryLiftFirstPlanarAbsoluteSum U φ T t β L R := by
  unfold auxiliaryLiftFirstPlanarSplitEnvelope auxiliaryLiftFirstPlanarAbsoluteSum
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro w
  split <;> simp_all

/-- The signed planar coefficient is dominated by the sum of the two
exact marked envelopes. -/
theorem auxiliaryLiftFirst_planarCoefficient_le_splitEnvelopes (t β : ℝ) (L : ℕ) (R : ℝ) :
    ENNReal.ofReal |auxiliaryLiftFirstPlanarCoefficient U φ T t β L R| ≤
      auxiliaryLiftFirstPlanarSplitEnvelope U φ T true t β L R +
        auxiliaryLiftFirstPlanarSplitEnvelope U φ T false t β L R := by
  rw [auxiliaryLiftFirst_planarSplitEnvelope_add]
  let w (s : AuxiliaryLiftFirstPlanarSummand U φ T t β L R) := ∏ g ∈ s.val, (G t).weight g.val.val
  change ENNReal.ofReal |∑' s, w s| ≤ ∑' s, ENNReal.ofReal |w s|
  by_cases h : (∑' s, ENNReal.ofReal |w s|) = ⊤
  · rw [h]
    exact le_top
  have hs : Summable (fun s => |w s|) := by
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.summable_toReal h
  have hn : Summable (fun s => ‖w s‖) := by simpa only [Real.norm_eq_abs] using hs
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun s => abs_nonneg (w s)) hs]
  exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn)

end
end TiltedIsing.Impl.RG
