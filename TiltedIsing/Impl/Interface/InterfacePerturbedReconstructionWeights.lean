-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.HistoryContactVariation

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # Relative weights and deletion estimates for the positive contact interaction -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped symmDiff

noncomputable section

/-- The relative Boltzmann weight used in §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. Restricting the label set via
`keep` selects the potential used in both contact terms. -/
def interfacePerturbedRelativeHistoryWeight {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (w : Option U.family.Sector) (keep : U.family.Label w → Prop)
    (I reference : Finset (U.family.Plaquette w)) (E : ℝ) : ℝ :=
  Real.exp (-β * E + (restrictedContactEnergy U.family β w keep I -
    restrictedContactEnergy U.family β w keep reference))

/-- The numerical deletion ratio at eq. (6.16) [`eq:interface-perturbed-positive-deletion-ratio`], given the geometric estimate on the
number of plaquettes changed by deletion. Label restrictions are allowed on both histories. -/
theorem interfacePerturbedPositiveDeletionRatio_of_difference_bound {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) (hβ : U.threshold ≤ β)
    (w : Option U.family.Sector)
    (keep : U.family.Label w → Prop) (I J : Finset (U.family.Plaquette w))
    (Eremaining Egroup : ℝ) (size : ℕ)
    (hchange : by
      classical
      exact (((I \ J) ∪ (J \ I)).card : ℝ) ≤ 2 * size + Egroup) :
    Real.exp (-β * (Eremaining + Egroup) + restrictedContactEnergy U.family β w keep I) /
      Real.exp (-β * Eremaining + restrictedContactEnergy U.family β w keep J) ≤
        Real.exp (2 * (U.normC * Real.exp (-U.normc * β)) * size) *
          Real.exp (-(β - U.normC * Real.exp (-U.normc * β)) * Egroup) := by
  have hv := (interfaceContactVariation U.family U.normC U.normc U.threshold U.normC_pos
    U.normc_pos U.threshold_pos U.contactNorm β hβ w keep (fun _ => True) I J).2.2.1
  have hε : 0 ≤ U.normC * Real.exp (-U.normc * β) :=
    mul_nonneg U.normC_pos.le (Real.exp_pos _).le
  have hd := (le_abs_self _).trans (hv.trans (mul_le_mul_of_nonneg_right hchange hε))
  rw [← Real.exp_sub, ← Real.exp_add, Real.exp_le_exp]
  nlinarith only [hd]

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Two-sided variation after restricting the labels and the old footprints (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
The old-footprint condition holds in particular when the enlarged patterns are confined to the
window. The bound is uniform over label restrictions, including finite exhaustions. -/
theorem interfacePerturbedRestrictedHistory_variation {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) (hβ : U.threshold ≤ β)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWφ : (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1)
    (hW : X.FootprintsIn (W : Set _)) :
    |restrictedContactEnergy U.family β (interfacePhysicalContactWorld U hn M) keep
        (interfacePhysicalContactFaces U hn M hM X.periodicInterface) -
      restrictedContactEnergy U.family β (interfacePhysicalContactWorld U hn M) keep
        (interfacePhysicalContactFaces U hn M hM φ)| ≤
      (U.normC * Real.exp (-U.normc * β)) * (2 * W.card + X.excess) := by
  classical
  let I := interfacePhysicalContactFaces U hn M hM X.periodicInterface
  let J := interfacePhysicalContactFaces U hn M hM φ
  have hε : 0 ≤ U.normC * Real.exp (-U.normc * β) :=
    mul_nonneg U.normC_pos.le (Real.exp_pos _).le
  have hv := (interfaceContactVariation U.family U.normC U.normc U.threshold U.normC_pos
    U.normc_pos U.threshold_pos U.contactNorm β hβ (interfacePhysicalContactWorld U hn M)
    keep (fun _ => True) I J).2.2.1
  have hc : ((((I \ J) ∪ (J \ I)).card : ℕ) : ℝ) ≤
      ((interfaceQuotientFaces n Θ₁ Θ₂ X.interface ∆
        interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard : ℝ) := by
    exact_mod_cast interfacePhysicalContactFaces_difference_card_le U hn M hM
      X.periodicInterface φ
  exact hv.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (hc.trans (interfaceHistory_symmetricDifferenceBound X W hWφ hW).2.1) hε)

end

end TiltedIsing.Impl.Interface
