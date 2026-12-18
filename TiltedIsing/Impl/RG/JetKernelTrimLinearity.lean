-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTaylorRow
public import TiltedIsing.Impl.RG.JetKernelMoments
public import TiltedIsing.Impl.RG.JetKernelQuadraticTaylorMass
import Mathlib.Tactic

/-!
# Absolute convergence for linearity of sampled trimming

Finite kernel norms supply
all input moments. A uniformly bounded sampling coefficient preserves
absolute convergence, so addition may pass through the Taylor sums.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Each integrated sampling coefficient is uniformly bounded, including
all real interpolation offsets and both Taylor orders. -/
theorem jetTaylorSampling_norm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (k : ℕ),
      JetSamplingKernel.Valid D k → ∀ (r : ℕ) (z y : ℤ × ℤ),
        ‖jetTaylorSampling D k r z y‖ ≤ C := by
  obtain ⟨C, c, hC, hc, hb⟩ := jetTaylorSampling_output_mass_le
  refine ⟨C, hC, ?_⟩
  intro D k hd r z y
  have hh := hb D k hd 0 (by norm_num) hc.le 1
    (jetQuadraticRelativeEquiv.symm z) 1 r
  simp only [jetPositionWeight, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
    one_mul, jetQuadraticRelativeEquiv] at hh
  have hz : (jetQuadraticRelativeEquiv.symm z).val 1 = z := rfl
  simp only [hz, mul_one] at hh
  have hy : ‖jetTaylorSampling D k r z y‖ₑ ≤ ENNReal.ofReal C :=
    (ENNReal.le_tsum (f := fun y => ‖jetTaylorSampling D k r z y‖ₑ) y).trans hh
  rw [← ofReal_norm] at hy
  exact (ENNReal.ofReal_le_ofReal_iff hC.le).mp hy

/-- Every ordered sampled Taylor summand is absolutely summable in
its full input positions. The sampling coefficient is evaluated at a
fixed output site; no output convergence is assumed. -/
theorem JetKernel.FiniteAt.taylor_input_summable {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (j : Fin (n + 2))
    (m : JetMultiIndex) (c : ℂ) (y : ℤ × ℤ) :
    Summable (fun x : RGAnchoredPositionTuple (n + 1) =>
      K.value (n + 2) a x.val * jetTaylorMonomial (x.val j) m * c *
        jetTaylorSampling D k m.order (x.val j) y) := by
  obtain ⟨C, hC, hb⟩ := jetTaylorSampling_norm_bound
  have hm := hK.diameter_moment_summable hκ hρ hs n a m.order m.property
  apply (hm.mul_right (‖c‖ * C)).of_norm_bounded
  intro x
  simp only [norm_mul]
  have hmon := jetTaylorMonomial_norm_le_diameter x j m
  have hsam := hb D k hd m.order (x.val j) y
  have hh := mul_le_mul hmon hsam (norm_nonneg _) (by positivity :
    0 ≤ (jetPositionDiameter x.val : ℝ) ^ m.order)
  calc
    _ = ‖K.value (n + 2) a x.val‖ * ‖c‖ *
        (‖jetTaylorMonomial (x.val j) m‖ * ‖jetTaylorSampling D k m.order (x.val j) y‖) := by ring
    _ ≤ ‖K.value (n + 2) a x.val‖ * ‖c‖ *
        ((jetPositionDiameter x.val : ℝ) ^ m.order * C) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

/-- The actual quadratic Taylor input sum has absolute convergence
from the finite kernel norm, for every derivative word in the formula. -/
theorem JetKernel.FiniteAt.quadratic_taylor_input_summable {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (a : Fin 2 → JetLeg) (m : JetMultiIndex) (y : ℤ × ℤ) :
    Summable (fun z : ℤ × ℤ => K.value 2 a ![0, z] * jetTaylorMonomial z m *
      (Nat.factorial m.order : ℂ) * jetTaylorSampling D k m.order z y) := by
  have hh := hK.taylor_input_summable hκ hρ hs D k hd 0 a 1 m
    (Nat.factorial m.order : ℂ) y
  convert hh.comp_injective jetQuadraticRelativeEquiv.symm.injective using 1
  rfl

/-- Addition passes through the actual quadratic remainder formula,
with convergence supplied by the two kernel norms. -/
theorem JetKernel.quadraticTrimCoefficient_add_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (a : Fin 2 → JetLeg) (y : ℤ × ℤ) :
    (K.add L).quadraticTrimCoefficient D k a y =
      K.quadraticTrimCoefficient D k a y + L.quadraticTrimCoefficient D k a y := by
  unfold quadraticTrimCoefficient
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs
  · simp only [JetKernel.add, add_mul]
    exact (hK.quadratic_taylor_input_summable hκ hρ hs D k hd _ m y).tsum_add
      (hL.quadratic_taylor_input_summable hκ hρ hs D k hd _ m y)
  · exact (add_zero _).symm

end TiltedIsing.Impl.RG
