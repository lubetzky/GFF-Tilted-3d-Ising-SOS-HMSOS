-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrderedDilation
public import TiltedIsing.Impl.Reference.NativeUVInputC3BareVertex
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrderedDilation
import all TiltedIsing.Impl.RG.FiniteWindowLiftProofs
import all TiltedIsing.Impl.RG.SelectedFiniteWindowSelectionDilation
import all TiltedIsing.Impl.RG.ReferencePlanarFirstOrderQuadratic
import Mathlib.Tactic

/-! # The two lowest ordered quadratic coefficients -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters

/-- The constant coupling order has no ordered two-field output. -/
theorem finiteWindow_orderedQuadratic_zero (w : Window)
    (β : Fin 2 → Bool × Bool) (a : Slots 2 0) :
    ordered w 0 Fin.elim0 β a = 0 := by
  rw [ordered_eq_sum]
  apply smul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i _
  have h := referenceUV_bareSelectedCoefficient_count w.L (referenceUV_gaussianTorusPotential w.L)
    (Fin.elim0 : Fin 0 → Bool) i a
  omega

/-- At first coupling order the only quadratic contraction is a
same-chirality contraction at a single bare density site. The transported
C.3 band is zero there, before any fermion alternation. -/
theorem finiteWindow_orderedQuadratic_one_eq_zero_of_topBand (w : Window)
    (β : Fin 2 → Bool × Bool) (a : Slots 2 0)
    (k : ℤ) (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (hN : (w.M : ℤ) = (M : ℤ) + k + 1) (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    (htop : ∀ n, (packet7C3Parameters w.D).uvCutoff w.L (w.M : ℤ) n =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2) * w.L) top M n) :
    ordered w 1 Fin.elim0 β a = 0 := by
  have hLine (ω : Bool) : nativeLine w ω 0 = 0 := by
    rw [nativeLine_eq_dilatedTopBand w ω 0 k top M hM hN hk htop, smul_zero,
      nativeUVC3TopSpatialBand_at_zero, mul_zero]
  rw [ordered_eq_sum]
  apply smul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i _
  have h : nativeWindowSelectionDensity w 1 Fin.elim0 i a = 0 := by
    funext x
    have hZero := firstOrderQuadratic_bandLogDensity_zero i a
      (fun ω y => -nativeLine w ω y) (fun ω => by rw [hLine, neg_zero]) x
    rw [← referencePlanar_bareSelection_bandLogDensity w.L
      (referenceUV_gaussianTorusPotential w.L)] at hZero
    simpa only [nativeWindowSelectionDensity, ReferenceUVSelectedCoefficient.bandLogDensity,
      referenceUV_bandOccurrenceCovariance, neg_neg, Fintype.card_fin, Pi.zero_apply] using hZero
  rw [finiteWindow_orderedQuadraticSelection, h, VectorMeasure.withDensity_zero, VectorMeasure.map_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
