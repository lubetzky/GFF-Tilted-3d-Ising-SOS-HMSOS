-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusDistance
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic

/-! # Fourier identification of lattice image sums

The discrete Fourier representation used in the proof of Corollary 5.35 [`cor:infrared-torus`] is derived
from the absolutely convergent image sum. The reciprocal frequencies
are first carried intrinsically as characters of the actual quotient.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The unnormalized Fourier transform on a finite additive quotient,
with the negative sign in the source Fourier convention (the proof of Corollary 5.35 [`cor:infrared-torus`]). -/
@[expose] noncomputable def infraredFiniteFourier {Q : Type*}
    [AddCommGroup Q] [Fintype Q] (f : Q → ℂ) (χ : AddChar Q ℂ) : ℂ :=
  ∑ x, f x * χ (-x)

/-- Fourier inversion on an arbitrary finite additive quotient. -/
theorem infraredFiniteFourier_inversion {Q : Type*}
    [AddCommGroup Q] [Fintype Q] (f : Q → ℂ) (x : Q) :
    (Fintype.card Q : ℂ)⁻¹ * ∑ χ : AddChar Q ℂ,
      infraredFiniteFourier f χ * χ x = f x := by
  have hcard : (Fintype.card Q : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold infraredFiniteFourier
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have he (y : Q) : (∑ χ : AddChar Q ℂ, f y * χ (-y) * χ x) =
      f y * (if x - y = 0 then (Fintype.card Q : ℂ) else 0) := by
    simp_rw [mul_assoc, ← AddChar.map_add_eq_mul, neg_add_eq_sub]
    rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
  simp_rw [he, sub_eq_zero]
  simp only [mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  field_simp

/-- The Fourier transform of the actual image sum is the full lattice
Fourier series at the pulled-back quotient character. Absolute convergence
justifies grouping by the period lattice; no spectral identification is
assumed. -/
theorem infraredTwistedPeriodization_fourier
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (f : ℤ × ℤ → ℂ) (hf : Summable (fun x => ‖f x‖))
    (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :
    infraredFiniteFourier (infraredTwistedPeriodization Γ (fun _ => 1) f) χ =
      ∑' x : ℤ × ℤ, f x * χ (-(x : (ℤ × ℤ) ⧸ Γ)) := by
  have hs : Summable (fun x : ℤ × ℤ => f x * χ (-(x : (ℤ × ℤ) ⧸ Γ))) := by
    apply Summable.of_norm
    simpa only [norm_mul, χ.norm_apply, mul_one] using hf
  have hp : Summable (fun p : ((ℤ × ℤ) ⧸ Γ) × Γ =>
      f (infraredTorusImageEquiv Γ p) * χ (-(infraredTorusImageEquiv Γ p : (ℤ × ℤ) ⧸ Γ))) :=
    hs.comp_injective (infraredTorusImageEquiv Γ).injective
  rw [← (infraredTorusImageEquiv Γ).tsum_eq
    (fun x => f x * χ (-(x : (ℤ × ℤ) ⧸ Γ))), hp.tsum_prod, tsum_fintype]
  unfold infraredFiniteFourier
  apply Finset.sum_congr rfl
  intro q hq
  simp only [infraredTwistedPeriodization, one_mul, infraredTorusImageEquiv_quotient]
  exact (tsum_mul_right).symm

/-- Spectral representation of the convergent quotient image sum.
The coefficients on the right are derived lattice Fourier series. -/
theorem infraredTwistedPeriodization_fourier_inversion
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (f : ℤ × ℤ → ℂ) (hf : Summable (fun x => ‖f x‖))
    (q : (ℤ × ℤ) ⧸ Γ) :
    infraredTwistedPeriodization Γ (fun _ => 1) f q =
      (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ)⁻¹ *
        ∑ χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ,
          (∑' x : ℤ × ℤ, f x * χ (-(x : (ℤ × ℤ) ⧸ Γ))) * χ q := by
  rw [← infraredFiniteFourier_inversion
    (infraredTwistedPeriodization Γ (fun _ => 1) f) q]
  simp_rw [infraredTwistedPeriodization_fourier Γ f hf]

end TiltedIsing.Impl.RG
