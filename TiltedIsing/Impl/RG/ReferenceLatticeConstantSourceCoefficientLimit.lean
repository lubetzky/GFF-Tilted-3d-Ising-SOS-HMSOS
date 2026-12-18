-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeNewtonLimits
public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSource
public import TiltedIsing.Impl.RG.ReferenceLatticeHarmonicConnected
import Mathlib.Tactic

/-! # Coefficientwise limits of the constant-source determinant -/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

private theorem linear_product_coeff {ι : Type} [Fintype ι] (a : ι → ℂ) (n : ℕ) :
    (∏ i, (1 - Polynomial.C (a i) * Polynomial.X : Polynomial ℂ)).coeff n =
      MvPolynomial.aeval (fun i => -a i) (MvPolynomial.esymm ι ℂ n) := by
  simp only [sub_eq_add_neg, ← neg_mul]
  rw [Finset.prod_one_add]
  simp only [Polynomial.finset_sum_coeff]
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X]
  rw [Finset.powersetCard_eq_filter]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s hs
  have hh : (∏ i ∈ s, (-Polynomial.C (a i) * Polynomial.X)) =
      Polynomial.C (∏ i ∈ s, -a i) * Polynomial.X ^ s.card := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    simpa only [map_neg] using
      (map_prod (Polynomial.C : ℂ →+* Polynomial ℂ) (fun i => -a i) s).symm
  rw [hh]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, eq_comm]

/-- Every coefficient of the fixed-lattice constant-source determinant has an
ultraviolet limit. -/
theorem referenceLatticeConstantSourcePolynomial_coeff_tendsto
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (ω : Bool) (n : ℕ) : ∃ c : ℂ,
    Tendsto (fun N : ℕ =>
      (referenceLatticeConstantSourcePolynomial (referenceLatticeDatum χ B hB N) ω).coeff n)
      atTop (𝓝 c) := by
  have htrace : ∀ k : ℕ, 0 < k → ∃ c : ℂ, Tendsto (fun N =>
      ∑ i : ReferenceLatticeRetainedMode χ B hB N,
        (-referenceLatticeRawPropagatorMultiplier χ B N ω i.1) ^ k) atTop (𝓝 c) := by
    intro k hk
    obtain ⟨c, hc⟩ := referenceLattice_positive_trace_tendsto χ B hB ω k hk
    refine ⟨(-1) ^ k * c, ?_⟩
    convert hc.const_mul ((-1 : ℂ) ^ k) using 1
    funext N
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show -referenceLatticeRawPropagatorMultiplier χ B N ω i.1 =
      (-1 : ℂ) * referenceLatticeRawPropagatorMultiplier χ B N ω i.1 by ring, mul_pow]
  obtain ⟨c, hc⟩ := referenceLattice_elementarySymmetric_tendsto_of_traces
    (fun N => ReferenceLatticeRetainedMode χ B hB N)
    (fun N i => -referenceLatticeRawPropagatorMultiplier χ B N ω i.1) htrace n
  refine ⟨c, ?_⟩
  convert hc using 1
  funext N
  change (∏ i : ReferenceLatticeRetainedMode χ B hB N,
    (1 - Polynomial.C (referenceLatticeRawPropagatorMultiplier χ B N ω i.1) * Polynomial.X)).coeff n = _
  exact linear_product_coeff _ _

/-- At each fixed lattice, the polarized zero-transfer coefficients converge to
coefficients of the logarithmic derivative of the limiting harmonic series. -/
theorem referenceLatticePolarizedZeroTransfer_tendsto
    (profile : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K)
    (a : ℝ) (ha : 0 < a) (hB : (a • S).det ≠ 0)
    (v : (ℤ × ℤ) → ℂ) (hv : Summable (fun p => ‖v p‖)) (hv0 : v 0 = 1) :
    ∃ A : Bool → ℕ → ℂ, ∀ ω r,
      Tendsto (fun N => referenceLatticePolarizedZeroTransfer
        (referenceLatticeDatum profile (a • S) hB N) v ω r) atTop
        (𝓝 (PowerSeries.coeff r
          (PowerSeries.derivative (R := ℂ)
            (referenceLatticeHarmonicLimitSeries A (referenceLatticeVolume (a • S) : ℂ)) *
            (referenceLatticeHarmonicLimitSeries A (referenceLatticeVolume (a • S) : ℂ))⁻¹))) := by
  have h : ∀ σ m, ∃ c : ℂ, Tendsto (fun N =>
      (referenceLatticeConstantSourcePolynomial (referenceLatticeDatum profile (a • S) hB N) σ).coeff m)
      atTop (𝓝 c) := fun σ m =>
    referenceLatticeConstantSourcePolynomial_coeff_tendsto profile (a • S) hB σ m
  choose A hA using h
  exact ⟨A, fun ω r => referenceLatticePolarizedZeroTransfer_tendsto_of_chiral
    profile K hK hdet hvol S hS a ha hB ω r v hv hv0 A hA⟩

end TiltedIsing.Impl.RG
