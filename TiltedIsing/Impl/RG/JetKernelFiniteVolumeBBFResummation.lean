-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFClassReadout
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! # Normalized finite shell from a convergent connected series

Lemma 5.36 [`lem:finite-size-source-kernels`]. The vacuum contribution exponentiates
to the scalar removed by normalization. The positive-degree output
exponentiates to the next partition in the finite class recursion.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann
open scoped FirstSourceGaussianBanach

/-- The vacuum coordinate is the exterior algebra augmentation. -/
theorem grassmannScalarPart_eq_augmentation (d : ℕ) :
    grassmannScalarPart d =
      (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ).toLinearMap := by
  apply (monomialBasis d).ext
  intro U
  by_cases hU : U = ∅
  · subst U
    change (monomialBasis d).coord ∅ ((monomialBasis d) ∅) =
      ExteriorAlgebra.algebraMapInv ((monomialBasis d) ∅)
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      monomialBasis_empty, map_one]
  · have hpos : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU)
    have haug : ExteriorAlgebra.algebraMapInv (monomialBasis d U) = (0 : ℂ) := by
      change ExteriorAlgebra.algebraMapInv ((Pi.basisFun ℂ (Fin (2 * d))).ExteriorAlgebra U) = _
      rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (2 * d)))
        (n := U.card) rfl, ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, map_list_prod]
      simp only [List.map_ofFn, Function.comp_def, ExteriorAlgebra.algebraMapInv,
        ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply, List.ofFn_const, List.prod_replicate]
      exact zero_pow hpos.ne'
    simpa [grassmannScalarPart, Module.Basis.coord_apply, hU, Ne.symm hU] using haug.symm

set_option backward.isDefEq.respectTransparency false in
private theorem finiteVolume_exp_eq_nilpotent_exp {d : ℕ}
    (V : Algebra d) (hV : IsNilpotent V) :
    NormedSpace.exp V = IsNilpotent.exp V := by
  obtain ⟨k, hk⟩ := hV
  rw [IsNilpotent.exp_eq_sum hk, NormedSpace.exp_eq_tsum_rat]
  exact tsum_eq_sum (s := Finset.range k) fun i hi => by
    have hki : k ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
    rw [pow_eq_zero_of_le hki hk, smul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- For a convergent connected series of the actual shell moments, the
positive-degree sum represents the normalized finite partition and the
vacuum factor is nonzero. The scalar and positive-degree sums use
the same original moment series. -/
theorem finiteVolumeNormalizedPartitionStep_eq_exp_of_connectedSum
    {n m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (ξ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (V A : Algebra n) (hV : IsNilpotent V) (hA : IsNilpotent A) (hVA : Commute V A)
    (W : Algebra d) (hW : IsNilpotent W) (z : ℂ) :
    let E : Algebra n →L[ℂ] Algebra d := ((externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (ξ.prod ψ)).toLinearMap).toContinuousLinearMap
    let f := firstSourceExternalMomentSeries E.toLinearMap (V + A)
    Summable (fun r => ‖firstSourceOrdinaryLogCoefficient f r‖) →
    (∑' r, firstSourceOrdinaryLogCoefficient f r) = z • 1 + W →
    grassmannScalarPart d (finiteVolumeShellMoment C ξ ψ
        (IsNilpotent.exp V * IsNilpotent.exp A)) = Complex.exp z ∧
      finiteVolumeNormalizedPartitionStep C ξ ψ A (IsNilpotent.exp V) =
        IsNilpotent.exp W := by
  intro E f hsum hWsum
  have hE : E 1 = 1 := by
    dsimp only [E]
    change externalCovarianceFunctional C (ExteriorAlgebra.map (ξ.prod ψ) 1) = 1
    rw [map_one]
    simp [← externalCovarianceFunctional_doubled]
  have hexp := firstSourceFunctional_exp_log_of_summable E hE (V + A) hsum
  change NormedSpace.exp (∑' r, firstSourceOrdinaryLogCoefficient f r) =
    E (NormedSpace.exp (V + A)) at hexp
  have hz : Commute (z • 1 : Algebra d) W := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes z W
  have hscalarExp : NormedSpace.exp (z • 1 : Algebra d) =
      algebraMap ℂ (Algebra d) (Complex.exp z) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
      Complex.exp_eq_exp_ℂ]
  let +nondep : NormedAlgebra ℚ (Algebra d) := NormedAlgebra.restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (Algebra n) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [hWsum, NormedSpace.exp_add_of_commute hz, hscalarExp,
    finiteVolume_exp_eq_nilpotent_exp W hW,
    NormedSpace.exp_add_of_commute hVA, finiteVolume_exp_eq_nilpotent_exp V hV,
    finiteVolume_exp_eq_nilpotent_exp A hA, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul] at hexp
  change Complex.exp z • IsNilpotent.exp W =
    finiteVolumeShellMoment C ξ ψ (IsNilpotent.exp V * IsNilpotent.exp A) at hexp
  have hwScalar : grassmannScalarPart d (IsNilpotent.exp W) = 1 := by
    rw [grassmannScalarPart_eq_augmentation]
    change ExteriorAlgebra.algebraMapInv (IsNilpotent.exp W) = _
    rw [IsNilpotent.map_exp hW]
    have hp : IsNilpotent ((ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ) W) :=
      hW.map (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)
    rw [isNilpotent_iff_eq_zero.mp hp, IsNilpotent.exp_zero]
  have hscalar : grassmannScalarPart d (finiteVolumeShellMoment C ξ ψ
      (IsNilpotent.exp V * IsNilpotent.exp A)) = Complex.exp z := by
    rw [← hexp, map_smul, hwScalar, smul_eq_mul, mul_one]
  refine ⟨hscalar, ?_⟩
  dsimp only [finiteVolumeNormalizedPartitionStep]
  rw [hscalar, ← hexp, smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero z), one_smul]

set_option backward.isDefEq.respectTransparency false in
/-- Resummation on the weighted chart. A signed coefficient identity at
each perturbative order and absolute sums in the chart and the vacuum
sector give the actual normalized partition. There is no uniform bound
on the finite exterior-algebra norm in this bridge. -/
theorem finiteVolumeNormalizedPartitionStep_eq_chart_and_vacuum_of_signedCoefficients
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] (κ ρ s : ℝ)
    {n m d : ℕ} {M : Type*} [Fintype M]
    (p : Fin 2 → ℝ × ℝ) (α : M → Fin 4) (q : M → ℝ × ℝ)
    (η : M → GeneratorSpace d) (weight : ℕ → ℂ)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (ξ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (V A : Algebra n) (hV : IsNilpotent V) (hA : IsNilpotent A) (hVA : Commute V A)
    (T : ℕ → FiniteVolumeJetChart Γ) (vacuum : ℕ → ℂ)
    (hT : Summable (fun r => ‖T r‖)) (hv : Summable (fun r => ‖vacuum r‖)) :
    let E : Algebra n →ₗ[ℂ] Algebra d := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (ξ.prod ψ)).toLinearMap
    let L := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E (V + A))
    let W := finiteVolumeJetRowPolynomial Γ p α q η weight
      (finiteVolumeJetChartDecode Γ κ ρ s (∑' r, T r))
    IsNilpotent W →
    (∀ r U, (monomialBasis d).coord U (L r) =
      vacuum r * (monomialBasis d).coord U 1 +
        finiteVolumeJetChartCoefficientCLM Γ κ ρ s p α q η weight LinearMap.id U (T r)) →
    grassmannScalarPart d (finiteVolumeShellMoment C ξ ψ
      (IsNilpotent.exp V * IsNilpotent.exp A)) = Complex.exp (∑' r, vacuum r) ∧
    finiteVolumeNormalizedPartitionStep C ξ ψ A (IsNilpotent.exp V) = IsNilpotent.exp W := by
  intro E L W hW hcoeff
  let probe (U : Finset (Fin (2 * d))) :=
    finiteVolumeJetChartCoefficientCLM Γ κ ρ s p α q η weight LinearMap.id U
  have hprobe U : Summable (fun r => ‖probe U (T r)‖) :=
    (hT.mul_left ‖probe U‖).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun r => (probe U).le_opNorm (T r))
  have hlog : Summable (fun r => ‖L r‖) := by
    apply firstSourceExternal_norm_summable_of_coordinates
    intro U
    let c := (monomialBasis d).coord U 1
    apply ((hv.mul_right ‖c‖).add (hprobe U)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro r
    rw [hcoeff r U]
    simpa only [Pi.add_apply, norm_mul, c, probe] using
      norm_add_le (vacuum r * (monomialBasis d).coord U 1) (probe U (T r))
  have hlogsum : (∑' r, L r) = (∑' r, vacuum r) • 1 + W := by
    apply (monomialBasis d).ext_elem
    intro U
    let obs := ((monomialBasis d).coord U).toContinuousLinearMap
    change obs (∑' r, L r) = obs ((∑' r, vacuum r) • 1 + W)
    rw [obs.map_tsum hlog.of_norm, map_add, map_smul, smul_eq_mul]
    change (∑' r, (monomialBasis d).coord U (L r)) =
      (∑' r, vacuum r) * (monomialBasis d).coord U 1 + (monomialBasis d).coord U W
    simp_rw [hcoeff]
    rw [(hv.of_norm.mul_right _).tsum_add (hprobe U).of_norm, tsum_mul_right]
    congr 1
    change (∑' r, probe U (T r)) = _
    rw [← (probe U).map_tsum hT.of_norm]
    dsimp [probe, W]
    rw [finiteVolumeJetChartCoefficientCLM_apply, ExteriorAlgebra.map_id, AlgHom.id_apply]
  exact (finiteVolumeNormalizedPartitionStep_eq_exp_of_connectedSum C ξ ψ V A hV hA hVA
    W hW (∑' r, vacuum r) hlog hlogsum)

set_option backward.isDefEq.respectTransparency false in
/-- The normalized partition component of weighted-chart resummation. -/
theorem finiteVolumeNormalizedPartitionStep_eq_chart_of_signedCoefficients
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] (κ ρ s : ℝ)
    {n m d : ℕ} {M : Type*} [Fintype M]
    (p : Fin 2 → ℝ × ℝ) (α : M → Fin 4) (q : M → ℝ × ℝ)
    (η : M → GeneratorSpace d) (weight : ℕ → ℂ)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (ξ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (V A : Algebra n) (hV : IsNilpotent V) (hA : IsNilpotent A) (hVA : Commute V A)
    (T : ℕ → FiniteVolumeJetChart Γ) (vacuum : ℕ → ℂ)
    (hT : Summable (fun r => ‖T r‖)) (hv : Summable (fun r => ‖vacuum r‖)) :
    let E : Algebra n →ₗ[ℂ] Algebra d := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (ξ.prod ψ)).toLinearMap
    let L := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E (V + A))
    let W := finiteVolumeJetRowPolynomial Γ p α q η weight
      (finiteVolumeJetChartDecode Γ κ ρ s (∑' r, T r))
    IsNilpotent W →
    (∀ r U, (monomialBasis d).coord U (L r) =
      vacuum r * (monomialBasis d).coord U 1 +
        finiteVolumeJetChartCoefficientCLM Γ κ ρ s p α q η weight LinearMap.id U (T r)) →
    finiteVolumeNormalizedPartitionStep C ξ ψ A (IsNilpotent.exp V) = IsNilpotent.exp W := by
  intro E L W hW hcoeff
  exact (finiteVolumeNormalizedPartitionStep_eq_chart_and_vacuum_of_signedCoefficients
    Γ κ ρ s p α q η weight C ξ ψ V A hV hA hVA T vacuum hT hv hW hcoeff).2

end TiltedIsing.Impl.RG
