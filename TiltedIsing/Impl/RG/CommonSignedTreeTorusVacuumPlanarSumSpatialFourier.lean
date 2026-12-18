-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSections
public import TiltedIsing.Impl.RG.InfraredTorusSymbolFourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # The full-lattice equation for the absorbed planar covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory

private theorem vacuumPlanar_spatialFourier_convolution
    (a : (ℤ × ℤ) → ℂ) (A B : ℝ × ℝ → ℂ)
    (ha : Summable fun y => ‖a y‖) (hB : Integrable B (volume.prod volume))
    (hFourier : ∀ q, B q ≠ 0 → (∑' y : ℤ × ℤ, a y *
      Complex.exp (-Complex.I * (momentumPairing q (rgIntegerDisplacement y) : ℂ))) = A q)
    (x : ℤ × ℤ) :
    shellInverseFourierInterpolation (fun q => A q * B q) (rgIntegerDisplacement x) =
      ∑' y, a y * shellInverseFourierInterpolation B (rgIntegerDisplacement (x-y)) := by
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  let phase (y : ℤ × ℤ) (q : ℝ × ℝ) :=
    Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement y) : ℂ))
  let f (y : ℤ × ℤ) q := a y * (B q * phase (x-y) q)
  have hphase (z : ℤ × ℤ) (q : ℝ × ℝ) : ‖phase z q‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hf (y : ℤ × ℤ) : Integrable (f y) μ := by
    have hc : Continuous (phase (x-y)) := by unfold phase; fun_prop [momentumPairing]
    apply Integrable.const_mul _ _
    exact hB.mul_bdd hc.aestronglyMeasurable (Filter.Eventually.of_forall (fun q => (hphase _ q).le))
  have hn (y : ℤ × ℤ) (q : ℝ × ℝ) : ‖f y q‖ = ‖a y‖ * ‖B q‖ := by
    simp only [f, norm_mul, hphase, mul_one]
  have hs : Summable fun y => ∫ q, ‖f y q‖ ∂μ := by
    simp_rw [hn, integral_const_mul]
    exact ha.mul_right _
  have he (q : ℝ × ℝ) : A q * B q * phase x q = ∑' y, f y q := by
    by_cases h : B q = 0
    · simp [h, f]
    rw [← hFourier q h, ← tsum_mul_right, ← tsum_mul_right]
    apply tsum_congr
    intro y
    have hshift : momentumPairing q (rgIntegerDisplacement (x-y)) =
        momentumPairing q (rgIntegerDisplacement x) - momentumPairing q (rgIntegerDisplacement y) := by
      simp only [momentumPairing, rgIntegerDisplacement, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
      ring
    have hmul : phase (x-y) q =
        Complex.exp (-Complex.I * (momentumPairing q (rgIntegerDisplacement y) : ℂ)) * phase x q := by
      change Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement (x-y)) : ℂ)) = _
      rw [← Complex.exp_add, hshift]
      congr 1
      push_cast
      ring
    change _ = a y * (B q * phase (x-y) q)
    rw [hmul]
    ring
  unfold shellInverseFourierInterpolation
  simp only [Complex.real_smul]
  change _ * (∫ q, A q * B q * phase x q ∂μ) = _
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hf hs, ← tsum_mul_left]
  apply tsum_congr
  intro y
  rw [show f y = (fun q => a y * (B q * phase (x-y) q)) from rfl, integral_const_mul]
  ring

/-- On the plane the exact absorbed multiplier satisfies the
spatial resolvent equation. The coefficient in the spatial row is
the inverse Fourier transform of the unabsorbed diagonal multiplied
by the common compensating jet. -/
theorem vacuumPlanar_spatialAbsorption_eq_resolvent_of_fourier
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (j w : Fin 2)
    (hfactor : ∀ q, 1 + vacuumPlanarSectionDiagonal O j w q *
      vacuumPlanarSectionJet P w q ≠ 0) :
    let C := vacuumPlanarSectionDiagonal O j w
    let A := fun q => C q * vacuumPlanarSectionJet P w q
    let B := physicalTorusUVLocalCorrection P O j w
    let a (x : ℤ × ℤ) := shellInverseFourierInterpolation A (rgIntegerDisplacement x)
    let b (x : ℤ × ℤ) := shellInverseFourierInterpolation C (rgIntegerDisplacement x)
    let v (x : ℤ × ℤ) := shellInverseFourierInterpolation B (rgIntegerDisplacement x)
    Continuous A →
    (∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart A x = 0) →
    (∀ q, B q ≠ 0 → |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi) →
    Summable (fun y => ‖a y‖) → Integrable B (volume.prod volume) →
    Integrable (fun q => A q * B q) (volume.prod volume) →
    ∀ x z : ℤ × ℤ, v (x-z) = b (x-z) - ∑' y : ℤ × ℤ, a (x-y) * v (y-z) := by
  intro C A B a b v hA hseam hB ha hBi hAB x z
  have hC (q : ℝ × ℝ) : C q = B q + A q * B q := by
    have h : B q = C q / (1 + A q) := (vacuumPlanarSectionDiagonal_absorb P O j w q).symm
    calc
      _ = (1 + A q) * B q := by rw [h, mul_div_cancel₀ _ (hfactor q)]
      _ = _ := by rw [add_mul, one_mul]
  have hFourier (q : ℝ × ℝ) (hq : B q ≠ 0) :
      (∑' y : ℤ × ℤ, a y * Complex.exp (-Complex.I *
        (momentumPairing q (rgIntegerDisplacement y) : ℂ))) = A q :=
    infraredSymbol_lattice_fourier A hA hseam ha.of_norm q (hB q hq)
  have hconv := vacuumPlanar_spatialFourier_convolution a A B ha hBi hFourier (x-z)
  have hsplit : b (x-z) = v (x-z) +
      shellInverseFourierInterpolation (fun q => A q * B q) (rgIntegerDisplacement (x-z)) := by
    let E (q : ℝ × ℝ) :=
      Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement (x-z)) : ℂ))
    have hE : Continuous E := by unfold E; fun_prop [momentumPairing]
    have hEn (q : ℝ × ℝ) : ‖E q‖ ≤ 1 := (Complex.norm_exp_I_mul_ofReal _).le
    have hl := hBi.mul_bdd hE.aestronglyMeasurable (Filter.Eventually.of_forall hEn)
    have hr := hAB.mul_bdd hE.aestronglyMeasurable (Filter.Eventually.of_forall hEn)
    change b (x-z) = _
    unfold b v shellInverseFourierInterpolation
    change _ • (∫ q, C q * E q ∂(volume.prod volume)) = _
    simp_rw [hC, add_mul]
    rw [integral_add hl hr, smul_add]
  have he : (∑' y : ℤ × ℤ, a y * v (x - z - y)) =
      ∑' y : ℤ × ℤ, a (x - y) * v (y - z) := by
    let e := (Equiv.neg (ℤ × ℤ)).trans (Equiv.addLeft x)
    rw [← e.tsum_eq (fun y => a (x-y) * v (y-z))]
    apply tsum_congr
    intro y
    simp only [e, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addLeft]
    congr 1 <;> abel
  rw [hsplit, hconv]
  change v (x-z) = v (x-z) + (∑' y, a y * v (x-z-y)) - _
  rw [he, add_sub_cancel_right]

end TiltedIsing.Impl.RG.Packet3

