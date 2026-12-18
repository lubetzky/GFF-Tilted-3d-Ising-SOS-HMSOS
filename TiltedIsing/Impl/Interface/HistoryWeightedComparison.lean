-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.HistoryContactVariation

/-! # Shifted-temperature comparison for weighted histories

The comparison in the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`], before application of the
positive-budget bound. All sums use extended nonnegative reals and the
actual complete-history carrier, so convergence is not assumed.
This file does not claim the final weighted-budget node.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Actual complete histories with every old footprint in `W`,
eq. (3.30) [`eq:interface-perturbed-history-budget`]. There is no ordering, padding, or transition-height cutoff. -/
def InterfaceHistoriesIn
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :=
  {X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ // X.FootprintsIn (W : Set _)}

/-- The literal nonnegative sum over histories at inverse temperature `t`.
The component-family identification and positive-budget estimate are
separate obligations. -/
def interfaceUnweightedHistorySum (t : ℝ)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) : ℝ≥0∞ :=
  ∑' X : InterfaceHistoriesIn (φ := φ) (hφ := hφ) W,
    ENNReal.ofReal (Real.exp (-t * X.1.excess))

/-- The actual weighted history sum in eq. (3.30) [`eq:interface-perturbed-history-budget`], on the same
physical contact-face carrier as `interfaceContactVariation_history`. -/
def interfaceWeightedHistorySum {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (t : ℝ) (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) : ℝ≥0∞ :=
  ∑' X : InterfaceHistoriesIn (φ := φ) (hφ := hφ) W,
    ENNReal.ofReal (Real.exp (-t * X.1.excess +
      restrictedContactEnergy U.family t (interfacePhysicalContactWorld U hn M) keep
        (interfacePhysicalContactFaces U hn M hM X.1.periodicInterface) -
      restrictedContactEnergy U.family t (interfacePhysicalContactWorld U hn M) keep
        (interfacePhysicalContactFaces U hn M hM φ)))

/-- The weighted history sum is bounded by the shifted-temperature
unweighted sum times `exp (2 ε_t |W|)` (the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]).
No activity estimate, summability, or independent-deletion assertion is
assumed. The subsequent positive-budget bound remains separate. -/
theorem interfaceWeightedHistorySum_le_shifted {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (t : ℝ) (ht : U.threshold ≤ t)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWφ : (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1) :
    interfaceWeightedHistorySum (φ := φ) (hφ := hφ) U t hn M hM keep W ≤
      ENNReal.ofReal (Real.exp (2 * (U.normC * Real.exp (-U.normc * t)) * W.card)) *
        interfaceUnweightedHistorySum (φ := φ) (hφ := hφ)
          (t - U.normC * Real.exp (-U.normc * t)) W := by
  unfold interfaceWeightedHistorySum interfaceUnweightedHistorySum
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro X
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hv := interfaceContactVariation_history U t ht hn M hM keep X.1 W hWφ X.2
  linarith

end
end TiltedIsing.Impl.Interface
