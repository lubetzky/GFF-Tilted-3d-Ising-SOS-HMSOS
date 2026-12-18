-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceMassMomentRatio
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # Signed coupling orders of the S5 matching-scale mass jet

Both finite moments keep the original modes and covariance. Formal vacuum
division gives the coupling coefficients after subtracting disconnected
vacuum contributions. The Cauchy product evaluates this series at the
physical coupling whenever its signed orders are absolutely summable.
-/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- Covariance of the actual initial S5 band on its two-block mode carrier. -/
@[expose] noncomputable def o4GaussianUVCovariance
    (D : AdaptedInfraredCutoffData) (N : ℕ) (L : ℝ) (i : Fin (irDim (o4UVRadius D N) L)) : ℂ :=
  let b := o4UVRadius D N
  let P := gmt20MatchingParameters D
  let t := (irEquiv b L).symm i
  let p := adaptedMode L t.1.val
  (L : ℂ)^2 * ((P.irCutoff b 0 p - P.irCutoff b N p : ℝ) : ℂ) /
    P.dispersion t.2 (P.modeMomentum L t.1.val)

/-- The finite ordinary vacuum, as a series in the single bare coupling. -/
@[expose] noncomputable def o4GaussianUVVacuumSeries
    (D : AdaptedInfraredCutoffData) (N : ℕ) (L : ℝ) : PowerSeries ℂ :=
  let b := o4UVRadius D N
  let U := substitute (o4GaussianVertex D 1 N L)
  PowerSeries.mk fun k => if k < 4 * irDim b L + 2 then
    (k.factorial : ℂ)⁻¹ * scalarPart (partialWick (o4GaussianUVCovariance D N L) (U ^ k))
    else 0

/-- The signed finite marked moment in the four centered S5 probes,
as a series in the single bare coupling. -/
@[expose] noncomputable def o4GaussianUVMassMomentSeries
    (D : AdaptedInfraredCutoffData) (N : ℕ) (L : ℝ) (a : O4SourceLabel) : PowerSeries ℂ :=
  let b := o4UVRadius D N
  let U := substitute (o4GaussianVertex D 1 N L)
  let J := substitute (o4UnitBilinear b L a)
  PowerSeries.mk fun k => if k < 4 * irDim b L + 1 then
    (k.factorial : ℂ)⁻¹ * o4CenteredBilinearFunctional b L a
      (partialWick (o4GaussianUVCovariance D N L) (U ^ k * J))
    else 0

/-- The coupling-order series after signed vacuum subtraction in the
centered mass channel. -/
@[expose] noncomputable def o4GaussianUVMassConnectedSeries
    (D : AdaptedInfraredCutoffData) (N : ℕ) (L : ℝ) (a : O4SourceLabel) : PowerSeries ℂ :=
  (o4GaussianUVVacuumSeries D N L)⁻¹ * o4GaussianUVMassMomentSeries D N L a

private theorem o4GaussianVertex_eq_smul_unit
    (D : AdaptedInfraredCutoffData) (g : ℝ) (N : ℕ) (L : ℝ) :
    o4GaussianVertex D g N L = (g : ℂ) • o4GaussianVertex D 1 N L := by
  unfold o4GaussianVertex
  rw [smul_smul]
  simp only [Complex.ofReal_one, div_eq_mul_inv]
  congr 1
  push_cast
  ring

private theorem sum_weighted_coeff_mk_of_cutoff (b : ℕ) (f : ℕ → ℂ) (z : ℂ) :
    HasSum (fun k => PowerSeries.coeff k (PowerSeries.mk fun k =>
      if k < b then f k else 0) * z ^ k) (∑ k ∈ Finset.range b, f k * z ^ k) := by
  have h : ∀ k ∉ Finset.range b, (if k < b then f k else 0) * z ^ k = 0 := by
    intro k hk
    rw [ite_eq_right (fun hk' => hk (Finset.mem_range.mpr hk')), zero_mul]
  have hh : HasSum (fun k => (if k < b then f k else 0) * z ^ k)
      (∑ k ∈ Finset.range b, (if k < b then f k else 0) * z ^ k) :=
    hasSum_sum_of_ne_finset_zero h
  simp only [PowerSeries.coeff_mk]
  have he : (∑ k ∈ Finset.range b, (if k < b then f k else 0) * z ^ k) =
      ∑ k ∈ Finset.range b, f k * z ^ k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [ite_eq_left (Finset.mem_range.mp hk)]
  rw [← he]
  exact hh

private theorem o4VacuumSeries_constantCoeff
    (D : AdaptedInfraredCutoffData) (N : ℕ) (L : ℝ) :
    PowerSeries.constantCoeff (o4GaussianUVVacuumSeries D N L) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [o4GaussianUVVacuumSeries, PowerSeries.coeff_mk, pow_zero,
    partialWick_one, scalarPart_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
  exact ite_eq_left (by omega)

private theorem o4VacuumSeries_hasSum (D : AdaptedInfraredCutoffData)
    (g : ℝ) (N : ℕ) (L : ℝ) :
    HasSum (fun k => PowerSeries.coeff k (o4GaussianUVVacuumSeries D N L) * (g : ℂ)^k)
      (scalarPart (o4GaussianWeight D g N 0 L)) := by
  unfold o4GaussianUVVacuumSeries
  convert sum_weighted_coeff_mk_of_cutoff _ _ _ using 1
  change scalarPart (partialWick (o4GaussianUVCovariance D N L)
    (expTrunc (substitute (o4GaussianVertex D g N L)))) = _
  simp only [expTrunc, o4GaussianVertex_eq_smul_unit D g N L, map_smul, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [smul_pow, map_smul, smul_eq_mul]
  ring

private theorem o4MassMomentSeries_hasSum (D : AdaptedInfraredCutoffData)
    (g : ℝ) (N : ℕ) (L : ℝ) (a : O4SourceLabel) :
    HasSum (fun k => PowerSeries.coeff k (o4GaussianUVMassMomentSeries D N L a) * (g : ℂ)^k)
      (o4CenteredBilinearFunctional (o4UVRadius D N) L a
        (o4GaussianSourceWeight D g N a 0 L).snd) := by
  unfold o4GaussianUVMassMomentSeries
  convert sum_weighted_coeff_mk_of_cutoff _ _ _ using 1
  rw [o4GaussianSourceWeight_zero_snd_eq_moments, o4GaussianVertex_eq_smul_unit D g N L,
    map_smul, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [smul_pow, smul_mul_assoc, map_smul, smul_eq_mul]
  unfold o4GaussianUVCovariance
  ring

/-- At any finite cutoff and period, absolute convergence of the
signed coupling orders identifies their sum with the actual S5 mass jet.
The vacuum identity is an exact Cauchy product, so this step needs
no quantitative lower bound on the finite-volume partition value. -/
theorem o4GaussianFiniteSourceJet_zero_mass_eq_tsum_of_summable
    (D : AdaptedInfraredCutoffData) (g : ℝ) (N : ℕ) (L : ℝ)
    (a : O4SourceLabel) (ha : a.1 ≠ a.2)
    (hv : scalarPart (o4GaussianWeight D g N 0 L) ≠ 0)
    (hs : Summable fun k =>
      ‖PowerSeries.coeff k (o4GaussianUVMassConnectedSeries D N L a) * (g : ℂ)^k‖) :
    o4GaussianFiniteSourceJet D g N 0 a a L =
      ∑' k, PowerSeries.coeff k (o4GaussianUVMassConnectedSeries D N L a) * (g : ℂ)^k := by
  let V := o4GaussianUVVacuumSeries D N L
  let J := o4GaussianUVMassMomentSeries D N L a
  let K := o4GaussianUVMassConnectedSeries D N L a
  let z : ℂ := g
  let v := fun k => PowerSeries.coeff k V * z^k
  let j := fun k => PowerSeries.coeff k J * z^k
  let c := fun k => PowerSeries.coeff k K * z^k
  have hvn : Summable fun k => ‖v k‖ := by
    apply summable_of_ne_finset_zero (s := Finset.range (4 * irDim (o4UVRadius D N) L + 2))
    intro k hk
    simp only [v, V, o4GaussianUVVacuumSeries, PowerSeries.coeff_mk]
    rw [ite_eq_right (fun h => hk (Finset.mem_range.mpr h)), zero_mul, norm_zero]
  have hK : V * K = J := by
    change V * (V⁻¹ * J) = J
    rw [← mul_assoc, V.mul_inv_cancel (by rw [o4VacuumSeries_constantCoeff]; exact one_ne_zero),
      one_mul]
  have hConv (n : ℕ) : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, v p.1 * c p.2) = j n := by
    simp only [v, c, j]
    rw [← hK, PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
    ring
  have h :=
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hvn hs
  change (∑' k, v k) * (∑' k, c k) =
    ∑' n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, v p.1 * c p.2 at h
  simp only [hConv] at h
  rw [(o4VacuumSeries_hasSum D g N L).tsum_eq,
    (o4MassMomentSeries_hasSum D g N L a).tsum_eq] at h
  rw [o4GaussianFiniteSourceJet_zero_mass_eq_moment_div D g N L a ha hv]
  exact (div_eq_iff hv).mpr (h.symm.trans (mul_comm _ _))

end TiltedIsing.Impl.RG
