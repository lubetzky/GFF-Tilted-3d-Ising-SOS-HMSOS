-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledScalar
public import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorReadout
import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorSymmetry
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellReserve
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellNormalConvergence
import Mathlib.Tactic

/-! # Scalar Taylor rows from the marked sampled recurrence -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- At fixed physical edge positions, the marked mass recurrence gives
the centered Taylor rows required by the sampled scalar comparison.
The series is for the signed shell difference itself. The bound holds
on a closed disc inside half the common analytic radius. The
constant absorbing the (3/4) to (1/2) reserve precedes the
torus, twist, stop and number of source marks
(eq. (5.40) [`eq:finite-source-shell-difference`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledScalarTaylorRows_of_markedRecurrence
    {a b c c' : ℝ} (ha : 0 < a) (hc' : 0 < c') (hcc' : c' < c) (p : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧
      ∀ {E : Finset CoefficientRgEdge} (R B ρ r₀ : ℝ) (hB : 0 ≤ B) (hρ : ρ < r₀ / 2)
        (hr₀ : 0 < r₀) (J : ℕ) (f : ℕ → CoefficientRgFiniteSource E → ℂ)
        (mass : (m : ℕ) → (Fin (m + 1) → E) → ℕ → ℝ),
        (∀ j < J, a ≤ dyadicScale j * R) →
        (∀ j < J, f j 0 = 0) →
        (∀ j < J, AnalyticOnNhd ℂ (f j) (Metric.ball 0 r₀)) →
        (∀ m e j, 0 ≤ mass m e j) →
        (∀ m e, mass m e 0 ≤ B ^ (m + 1) * dyadicSourceTerm (3 / 4) c R 0) →
        (∀ m e k, k + 1 < J → mass m e (k + 1) ≤
          Real.exp (b * Real.log 2) * mass m e k +
            B ^ (m + 1) * dyadicSourceTerm (3 / 4) c R (k + 1)) →
        (∀ j < J, ∀ m e, ‖coefficientRgSourceTaylorReadout (f j) e‖ ≤
          ((j : ℝ) + 1) ^ p * mass m e j) →
        ∀ j < J, Nonempty (HmsosSampledScalarTaylorRows E ρ (L * B)
          (dyadicSourceTerm (1 / 2) c' R j) (f j)) := by
  obtain ⟨C, hC, hrec⟩ := hmsosSampledShell_halfPower_of_markedRecurrence a b c c' ha hc' hcc' p
  let L := max 1 C
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨L, hL, ?_⟩
  intro E R B ρ r₀ hB hρ hr₀ J f mass hscale hzero hseries hnonneg hseed hstep hread j hj
  let W (m : ℕ) (e : Fin m → E) := coefficientRgSourceTaylorReadout (f j) e
  refine ⟨{
    coefficient := fun m e => W (m + 1) e
    bound := ?_
    expansion := ?_ }⟩
  · intro m e
    have hmarked := hrec R (B ^ (m + 1)) (mass m e)
      (pow_nonneg hB _) (hseed m e) j (hnonneg m e j)
      (fun k hk => hstep m e k ((Nat.succ_le_of_lt hk).trans_lt hj)) (hscale j hj)
    refine (hread j hj m e).trans (hmarked.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (by unfold dyadicSourceTerm dyadicWeight; positivity)
    rw [mul_pow, mul_comm (L ^ (m + 1))]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hB _)
    exact (le_max_right 1 C).trans (le_self_pow₀ hL (Nat.succ_ne_zero m))
  · intro A hA
    have hsumAt (A' : CoefficientRgFiniteSource E) (hA' : ‖A'‖ < r₀ / 2) :
        HasSum (fun m => coefficientRgSourceTaylorSum m (W m) A') (f j A') := by
      simpa only [W, coefficientRgSourceTaylorSum_eq_diagonalDerivative, smul_eq_mul] using
        normalizedTaylor_hasSum hr₀ (hseries j hj) A' hA'
    have hsum := hsumAt A (hA.trans_lt hρ)
    have hz := hsumAt 0 (by simpa only [norm_zero] using half_pos hr₀)
    rw [hzero j hj] at hz
    have hW0 (e : Fin 0 → E) : W 0 e = 0 :=
      coefficientRgSourceTaylor_degreeZero_eq_zero_of_hasSum _ hz e
    have hconstant : coefficientRgSourceTaylorSum 0 (W 0) A = 0 :=
      by simp [coefficientRgSourceTaylorSum, hW0]
    change f j A = ∑' m, coefficientRgSourceTaylorSum (m + 1) (W (m + 1)) A
    simpa only [Finset.sum_range_one, hconstant, zero_add, hsum.tsum_eq] using
      (hsum.summable.sum_add_tsum_nat_add 1).symm

end TiltedIsing.Impl.Transfer

end
