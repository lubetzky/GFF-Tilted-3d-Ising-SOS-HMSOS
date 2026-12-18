-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowFormFourier
public import TiltedIsing.Impl.RG.JetKernelMomentumRepresentative
public import TiltedIsing.Impl.RG.JetKernelLowEquivalence
import Mathlib.Tactic

/-!
# Physical symbols determine the actual low forms
 The anchor Fourier series is evaluated modulo
reciprocal momentum only inside the integral. The remaining spectra
are arbitrary finite measures; the original first field and all its
actual jets supply the summable anchor.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The relative Fourier phase has no first-leg contribution, since
only its coordinate origin is fixed at zero. -/
theorem jetRestPhase_eq {n : ℕ} (α : Fin (n + 1) → Fin 4)
    (q : Fin (n + 1) → ℂ) (z : RGAnchoredPositionTuple n) :
    (∏ i : Fin n, Complex.exp (Complex.I *
      ((jetLabelSign (α i.succ) * momentumPairing ((q i.succ).re, (q i.succ).im)
        (rgIntegerDisplacement (z.val i.succ))) : ℂ))) =
    Complex.exp (Complex.I * ((∑ i, jetLabelSign (α i) *
      momentumPairing ((q i).re, (q i).im) (rgIntegerDisplacement (z.val i))) : ℂ)) := by
  rw [Fin.sum_univ_succ, z.property]
  simp only [rgIntegerDisplacement, Prod.fst_zero, Prod.snd_zero, Int.cast_zero,
    momentumPairing, sourceMomentumDot, mul_zero, add_zero, zero_add,
    Complex.ofReal_zero, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

/-- The joint integrand of a single derivative word factors into the
Fourier slice and the original product density. -/
theorem JetKernel.lowSectorFourier_eq_slice {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 1))
    (α : Fin (n + 1) → Fin 4) (m : Fin (n + 1) → JetMultiIndex)
    (q : Fin (n + 1) → ℂ)
    (hrec : InfraredReciprocalMomentum
      (-(jetWordMomentum p (fun i => (α i, m i)) +
        jetRestMomentum α (fun i => q i.succ)) - jetSignedCoordinates (α 0) (q 0))) :
    K.lowSectorFourier φ (fun i => (α i, m i)) (fun i => q i.succ) =
      (jetLatticeFourier ((φ 0 (α 0)).jet (m 0)).latticeValue
          (jetSignedCoordinates (α 0) (q 0)) *
        (∑' z : RGAnchoredPositionTuple n,
          K.value (n + 1) (fun i => (α i, m i)) z.val *
            Complex.exp (Complex.I * ((∑ i, jetLabelSign (α i) *
              momentumPairing ((q i).re, (q i).im)
                (rgIntegerDisplacement (z.val i))) : ℂ))) *
        (∏ i : Fin n, jetLegMultiplier (α i.succ) (m i.succ)
          ((q i.succ).re, (q i.succ).im))) *
      ∏ i : Fin n, (φ i.succ (α i.succ)).density (q i.succ) := by
  unfold lowSectorFourier
  have hfield : (fun b => φ.jetValue 0 (α 0, m 0) b) =
      ((φ 0 (α 0)).jet (m 0)).latticeValue := rfl
  rw [hfield]
  rw [jetLatticeFourier_eq_of_reciprocal_sub _ _ _ hrec]
  have he (z : RGAnchoredPositionTuple n) :
      φ.restIntegrand (fun i => (α i, m i)) z (fun i => q i.succ) =
      Complex.exp (Complex.I * ((∑ i, jetLabelSign (α i) *
        momentumPairing ((q i).re, (q i).im) (rgIntegerDisplacement (z.val i))) : ℂ)) *
        (∏ i : Fin n, jetLegMultiplier (α i.succ) (m i.succ)
          ((q i.succ).re, (q i.succ).im)) *
        ∏ i : Fin n, (φ i.succ (α i.succ)).density (q i.succ) := by
    simp only [JetLowFamily.restIntegrand, JetLowFunction.jet_density,
      Finset.prod_mul_distrib]
    rw [jetRestPhase_eq α q z]
    ring
  simp_rw [he]
  rw [show (∑' z : RGAnchoredPositionTuple n,
      K.value (n + 1) (fun i => (α i, m i)) z.val *
        (Complex.exp (Complex.I * ((∑ i, jetLabelSign (α i) *
          momentumPairing ((q i).re, (q i).im)
            (rgIntegerDisplacement (z.val i))) : ℂ)) * _ * _)) =
      (∑' z : RGAnchoredPositionTuple n,
        K.value (n + 1) (fun i => (α i, m i)) z.val *
          Complex.exp (Complex.I * ((∑ i, jetLabelSign (α i) *
            momentumPairing ((q i).re, (q i).im)
              (rgIntegerDisplacement (z.val i))) : ℂ))) *
        (∏ i : Fin n, jetLegMultiplier (α i.succ) (m i.succ)
          ((q i.succ).re, (q i.succ).im)) *
        ∏ i : Fin n, (φ i.succ (α i.succ)).density (q i.succ) by
      simp only [← mul_assoc, tsum_mul_right]]
  ring

/-- Summing the actual derivative words gives exactly the complete
symbol, multiplied by the first Fourier series and original densities. -/
theorem JetKernel.lowSectorFourier_jetSum_eq_symbol {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 1))
    (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℂ)
    (hR : 0 < R) (hRπ : R < Real.pi) (hφ : φ.SummableFirst)
    (hk : ‖jetSignedCoordinates (α 0) (q 0)‖ ≤ Real.pi)
    (hrec : InfraredReciprocalMomentum
      (-(jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) +
        jetRestMomentum α (fun i => q i.succ)) - jetSignedCoordinates (α 0) (q 0))) :
    (∑ m : Fin (n + 1) → JetMultiIndex,
      K.lowSectorFourier φ (fun i => (α i, m i)) (fun i => q i.succ)) =
      (jetLatticeFourier (φ 0 (α 0)).latticeValue (jetSignedCoordinates (α 0) (q 0)) *
        K.symbol n α (fun i => ((q i).re, (q i).im))) *
        ∏ i : Fin n, (φ i.succ (α i.succ)).density (q i.succ) := by
  have he (m : Fin (n + 1) → JetMultiIndex) :=
    K.lowSectorFourier_eq_slice n φ α m q hrec
  simp_rw [he]
  rw [← Finset.sum_mul]
  rw [K.firstFourier_jetSum_eq_symbol n α q (φ 0 (α 0)) hR hRπ
    (hφ (α 0, JetMultiIndex.zero)) hk]

end TiltedIsing.Impl.RG
