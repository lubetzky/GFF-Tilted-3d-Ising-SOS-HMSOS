-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMatrixAbsorption
public import Mathlib.RingTheory.PowerSeries.Basic
public import TiltedIsing.Impl.Grassmann.Berezin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVGaussian
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # The vacuum correction determinant in the formal correction variable -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Reference.TwoBlock
open scoped Matrix

/-- The pure compensator moment at zero primitive activity is the
full Gaussian determinant in the correction variable, coefficient by
coefficient. The determinant identity is first compared on the
complement of its finite root set. The resulting formal identity
holds at every coefficient, with every compensator factorial. -/
theorem physicalT3_nativeUVPlanarScalarMoment_eq_det
    {m : ℕ} (C J : Matrix (Fin m) (Fin m) ℂ) :
    let F := PowerSeries.mk (fun n =>
      ((n.factorial : ℂ)⁻¹) * gaussianCovarianceFunctional C ((bilinearForm m J)^n))
    let A : Matrix (Fin m) (Fin m) (PowerSeries ℂ) :=
      1 + (PowerSeries.X : PowerSeries ℂ) • (J.transpose * C).map PowerSeries.C
    F = A.det := by
  classical
  intro F A
  let c (n : ℕ) := ((n.factorial : ℂ)⁻¹) * gaussianCovarianceFunctional C ((bilinearForm m J)^n)
  let p := ∑ n ∈ Finset.range (m+1), Polynomial.monomial n (c n)
  let K := J.transpose * C
  let D : Matrix (Fin m) (Fin m) (Polynomial ℂ) :=
    1 + (Polynomial.X : Polynomial ℂ) • K.map Polynomial.C
  have hF : F = (p : PowerSeries ℂ) := by
    apply PowerSeries.ext
    intro n
    simp only [F, PowerSeries.coeff_mk, Polynomial.coeff_coe, p, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial]
    change c n = ∑ j ∈ Finset.range (m+1), if j = n then c j else 0
    by_cases hn : n ∈ Finset.range (m+1)
    · rw [Finset.sum_eq_single_of_mem n hn (fun j _ hj => ite_eq_right hj), if_pos rfl]
    · have h : m+1 ≤ n := Nat.le_of_not_lt (fun h => hn (Finset.mem_range.mpr h))
      have hc : c n = 0 := by
        dsimp only [c]
        rw [pow_eq_zero_of_le h (bilinearForm_pow_eq_zero J), map_zero, mul_zero]
      rw [hc]
      symm
      exact Finset.sum_eq_zero (fun j hj => ite_eq_right (fun e : j = n => hn (e ▸ hj)))
  have hEvalD (t : ℂ) : D.det.eval t = (1 + (t • J).transpose * C).det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    rw [Matrix.transpose_smul, Matrix.smul_mul]
    change D.map (Polynomial.evalRingHom t) = 1 + t • K
    apply Matrix.ext
    intro i j
    by_cases h : i = j <;> simp [D, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, h] <;> exact mul_comm _ _
  have hEvalP (t : ℂ) : p.eval t = gaussianCovarianceFunctional C (bilinearExp m (t • J)) := by
    have hForm : bilinearForm m (t • J) = t • bilinearForm m J := by
      simp only [bilinearForm, Finset.smul_sum, smul_smul, Matrix.smul_apply, smul_eq_mul]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial, bilinearExp, finiteExp,
      hForm, smul_pow, map_sum, map_smul, smul_eq_mul, c]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hD : D.det ≠ 0 := by
    intro h
    have h0 := hEvalD 0
    rw [h] at h0
    simp at h0
  have hDet : p = D.det := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Polynomial.finite_setOfPred_isRoot hD).infinite_compl.mono
    intro t ht
    change ¬ D.det.eval t = 0 at ht
    have ha : (1 + (t • J).transpose * C).det ≠ 0 := (hEvalD t).symm ▸ ht
    have h := vacuumPlanarMatrixAbsorption C (t • J) (1 : Algebra m) ha
    rw [one_mul, gaussianCovarianceFunctional_one', mul_one] at h
    exact (hEvalP t).trans (h.trans (hEvalD t).symm)
  rw [hF, hDet, ← Polynomial.coeToPowerSeries.ringHom_apply, RingHom.map_det]
  congr 1
  change D.map Polynomial.coeToPowerSeries.ringHom =
    1 + (PowerSeries.X : PowerSeries ℂ) • K.map PowerSeries.C
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [D, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, h] <;> exact mul_comm _ _

/-- The scalar slice of the actual bivariate correction moment is the
formal determinant of its pure compensator. Taking the primitive
constant coefficient preserves the original covariance and makes the
surviving generator map immaterial for this scalar slice. -/
theorem physicalT3_nativeUVPlanarPrimitiveZeroMoment_eq_scalarDet
    {m d : ℕ} (C J : Matrix (Fin m) (Fin m) ℂ)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (P : PowerSeries (Algebra m))
    (hP : PowerSeries.coeff 0 P = bilinearForm m J) :
    let F := PowerSeries.mk (fun r : ℕ => PowerSeries.mk (fun k =>
      ((r.factorial : ℂ)⁻¹) •
        finiteVolumeShellMoment C LinearMap.id emit (PowerSeries.coeff k (P^r))))
    let ε : Algebra d →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
    let A : Matrix (Fin m) (Fin m) (PowerSeries ℂ) :=
      1 + (PowerSeries.X : PowerSeries ℂ) • (J.transpose * C).map PowerSeries.C
    PowerSeries.map ε.toRingHom (PowerSeries.map
      (PowerSeries.constantCoeff : PowerSeries (Algebra d) →+* Algebra d) F) = A.det := by
  intro F ε A
  rw [← physicalT3_nativeUVPlanarScalarMoment_eq_det C J]
  apply PowerSeries.ext
  intro r
  simp only [F, PowerSeries.coeff_map, PowerSeries.coeff_mk, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, ← PowerSeries.coeff_zero_eq_constantCoeff, ← AlgHom.toLinearMap_apply,
    ε, ← grassmannScalarPart_eq_augmentation, map_smul, smul_eq_mul]
  rw [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply,
    PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, hP]

end TiltedIsing.Impl.RG.Packet3
