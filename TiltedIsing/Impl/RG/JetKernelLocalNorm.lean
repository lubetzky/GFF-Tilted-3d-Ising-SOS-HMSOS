-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLocalReadout
import Mathlib.Tactic

/-!
# Analytic norm carrier of the local endpoints

§5.4.1 [`sec:infrared-scales`]. On-site support collapses only the
position sum in the norm. Every field/derivative word and its factorial
normalization are retained. In particular the genuine local embedding
has finite norm; it is not merely an algebraic representative.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- For an on-site kernel the norm's relative-position sum has exactly
one potentially nonzero term. No occurrence or label sum is discarded. -/
theorem JetKernel.IsOnsite.sectorNorm_eq {p : Fin 2 → ℝ × ℝ} {K : JetKernel p}
    (hK : K.IsOnsite) (κ s : ℝ) (n : ℕ) (a : Fin (n + 1) → JetLeg) :
    K.sectorNorm κ s n a =
      ENNReal.ofReal (‖K.value (n + 1) a (fun _ => 0)‖ * s ^ jetWordOrder a) := by
  rw [K.sectorNorm_eq_at κ s n a 0]
  let z : RGAnchoredPositionTuple n := ⟨fun _ => 0, rfl⟩
  have hd : jetPositionDiameter (fun _ : Fin (n + 1) => (0 : ℤ × ℤ)) = 0 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro ij _
      simp [rgIntegerDisplacement]
    · exact bot_le
  have hw : jetPositionWeight κ s (fun _ : Fin (n + 1) => (0 : ℤ × ℤ)) = 1 := by
    rw [jetPositionWeight, hd]
    simp
  rw [tsum_eq_single z]
  · simp only [z, add_zero, hw, mul_one]
  · intro x hx
    have hn : ¬ ∀ i j, x.val i = x.val j := by
      intro he
      apply hx
      apply Subtype.ext
      funext i
      exact (he i 0).trans x.property
    simp only [add_zero, hK _ _ _ hn, norm_zero, zero_mul, ENNReal.ofReal_zero]

/-- Each degree of an on-site kernel has finite norm, including the
full finite sum over jet labels. -/
theorem JetKernel.IsOnsite.degreeNorm_lt_top {p : Fin 2 → ℝ × ℝ} {K : JetKernel p}
    (hK : K.IsOnsite) (κ s : ℝ) (n : ℕ) : K.degreeNorm κ s n < ⊤ := by
  unfold JetKernel.degreeNorm
  apply ENNReal.mul_lt_top
  · simp [Nat.factorial_pos]
  · rw [tsum_fintype]
    apply ENNReal.sum_lt_top.mpr
    intro a _
    rw [hK.sectorNorm_eq]
    exact ENNReal.ofReal_lt_top

/-- A degree with identically zero coefficients contributes exactly
zero, before considering any dimensional or derivative weights. -/
theorem JetKernel.degreeNorm_eq_zero_of_value_zero {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (n : ℕ)
    (hK : ∀ a x, K.value (n + 2) a x = 0) : K.degreeNorm κ s n = 0 := by
  have hh (a : Fin (n + 2) → JetLeg) : K.sectorNorm κ s (n + 1) a = 0 := by
    rw [K.sectorNorm_eq_at κ s (n + 1) a 0]
    simp only [hK, norm_zero, zero_mul, ENNReal.ofReal_zero, tsum_zero]
  simp only [degreeNorm, hh, tsum_zero, mul_zero]

/-- Finite-degree on-site kernels belong to the finite norm carrier.
This is proved from the actual coefficients rather than a separate
endpoint certificate. -/
theorem JetKernel.IsOnsite.finiteAt_of_degree_bound {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} (hK : K.IsOnsite) (D : ℕ)
    (hD : ∀ n, D < n → ∀ a x, K.value n a x = 0)
    (κ ρ s : ℝ) : K.FiniteAt κ ρ s := by
  unfold JetKernel.FiniteAt JetKernel.normAt
  rw [tsum_eq_sum (s := Finset.range (D + 1))]
  · apply ENNReal.sum_lt_top.mpr
    intro n _
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hK.degreeNorm_lt_top κ s n)
  · intro n hn
    have hd : D < n + 2 := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    rw [K.degreeNorm_eq_zero_of_value_zero κ s n (hD _ hd), mul_zero]

/-- The local embedding has no coefficients beyond quartic degree. -/
theorem JetKernel.localize_value_eq_zero_of_four_lt (p : Fin 2 → ℝ × ℝ)
    (s : ℝ) (l : JetLocalCoefficients) (n : ℕ) (hn : 4 < n)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (JetKernel.localize p s l).value n a x = 0 := by
  have h2 : n ≠ 2 := by omega
  have h4 : n ≠ 4 := by omega
  simp [JetKernel.localize, JetKernel.add, JetKernel.finSum,
    jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, h2, h4]

/-- The actual local endpoint lies in the norm carrier at every positive
scale used by the flow (and the extended formula is finite at all real
scale parameters). -/
theorem JetKernel.localize_finiteAt (p : Fin 2 → ℝ × ℝ) (κ ρ s : ℝ)
    (l : JetLocalCoefficients) : (JetKernel.localize p s l).FiniteAt κ ρ s :=
  (JetKernel.localize_isOnsite p s l).finiteAt_of_degree_bound 4
    (JetKernel.localize_value_eq_zero_of_four_lt p s l) κ ρ s

end TiltedIsing.Impl.RG
