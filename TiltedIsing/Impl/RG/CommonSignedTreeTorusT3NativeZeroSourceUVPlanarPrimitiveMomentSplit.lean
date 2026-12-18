-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveMoments
public import TiltedIsing.Impl.Grassmann.Berezin
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldActivityNilpotence
import TiltedIsing.Impl.Grassmann.ExpAdd
import Mathlib.Tactic

/-! # Splitting the compensator from the resummed planar correction moment -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann PowerSeries

private theorem nativeUVPlanarPrimitive_exp_eq_sum
    {m N : ℕ} (P : PowerSeries (Algebra m)) (hP : P^N = 0) :
    IsNilpotent.exp P = ∑ r ∈ Finset.range N, ((r.factorial : ℂ)⁻¹) • P^r := by
  rw [IsNilpotent.exp_eq_sum hP]
  apply Finset.sum_congr rfl
  intro r _
  ext k
  simp only [coeff_smul]
  change ((r.factorial : ℚ)⁻¹) • (coeff k (P^r) : Algebra m) =
    ((r.factorial : ℂ)⁻¹) • (coeff k (P^r) : Algebra m)
  simpa only [Rat.cast_inv, Rat.cast_natCast] using
    (grassmann_rat_smul ((r.factorial : ℚ)⁻¹) (coeff k (P^r))).symm

private theorem nativeUVPlanarPrimitive_exp_eq_activity
    {m : ℕ} (P : PowerSeries (Algebra m)) (h₀ : coeff 0 P = 0)
    (hP : IsNilpotent P) :
    IsNilpotent.exp P = vacuumPlanarSpatial_activityExp P := by
  obtain ⟨N, hN⟩ := hP
  ext k
  rw [nativeUVPlanarPrimitive_exp_eq_sum P (pow_eq_zero_of_le (le_max_left N (k+1)) hN)]
  simp only [map_sum, coeff_smul, vacuumPlanarSpatial_activityExp, coeff_mk]
  symm
  apply Finset.sum_subset (Finset.range_mono (le_max_right N (k+1)))
  intro r _ hr
  have hr' : k < r := by
    simp only [Finset.mem_range, not_lt] at hr
    omega
  rw [vacuumPlanarSpatial_activityCoeff_pow_eq_zero P h₀ k r hr', smul_zero]

/-- At every primitive degree the sum of the finite section's signed
correction moments splits into the positive outer exponential followed
by right multiplication by the exact Gaussian compensator. In
particular the two series here use the same shell moment and the same
finite survivor map when that moment is inserted for `E`. -/
theorem physicalT3_nativeUVPlanarPrimitiveMoments_hasSum_of_compensator
    {m : ℕ} {B : Type*} [AddCommGroup B] [Module ℂ B] [TopologicalSpace B] [T2Space B]
    (P : PowerSeries (Algebra m)) (J : Matrix (Fin m) (Fin m) ℂ)
    (h₀ : coeff 0 P = 0)
    (hAug : ∀ j, ExteriorAlgebra.algebraMapInv (coeff j P) = (0 : ℂ))
    (E : Algebra m →ₗ[ℂ] B) (k : ℕ) :
    HasSum (fun r : ℕ => ((r.factorial : ℂ)⁻¹) •
      E (coeff k ((P + C (bilinearForm m J))^r)))
      (E (coeff k (vacuumPlanarSpatial_activityExp P) * bilinearExp m J)) := by
  let Q := bilinearForm m J
  have hP : IsNilpotent P := fieldActivityExterior_isNilpotent P hAug
  have hQ : IsNilpotent Q := ⟨m+1, bilinearForm_pow_eq_zero J⟩
  have hC : IsNilpotent (C Q) := ⟨m+1, by rw [← map_pow, bilinearForm_pow_eq_zero, map_zero]⟩
  have hComm : Commute P (C Q) := by
    change P * C Q = C Q * P
    ext j
    rw [coeff_mul_C, coeff_C_mul]
    exact (bilinearForm_commute J _).eq.symm
  obtain ⟨N, hN⟩ := hComm.isNilpotent_add hP hC
  have hExp : IsNilpotent.exp Q = bilinearExp m J := by
    rw [IsNilpotent.exp_eq_sum (bilinearForm_pow_eq_zero J)]
    change (∑ r ∈ Finset.range (m+1), ((r.factorial : ℚ)⁻¹) • Q^r) =
      finiteExp (m+1) Q
    unfold finiteExp
    apply Finset.sum_congr rfl
    intro r _
    simpa only [Rat.cast_inv, Rat.cast_natCast] using
      (grassmann_rat_smul ((r.factorial : ℚ)⁻¹) (Q^r)).symm
  have hFactor : IsNilpotent.exp (P + C Q) =
      vacuumPlanarSpatial_activityExp P * C (bilinearExp m J) := by
    rw [IsNilpotent.exp_add_of_commute hComm hP hC,
      nativeUVPlanarPrimitive_exp_eq_activity P h₀ hP, ← hQ.map_exp C, hExp]
  have hSum := physicalT3_nativeUVPlanarPrimitiveMoments_hasSum_of_pow_eq_zero
    (P + C Q) E hN k
  rw [← nativeUVPlanarPrimitive_exp_eq_sum _ hN, hFactor, coeff_mul_C] at hSum
  exact hSum

end TiltedIsing.Impl.RG.Packet3
