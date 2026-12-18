-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelTorus
import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import Mathlib.Tactic

/-! # First incoming defect in the actual finite shell logarithm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped BigOperators

private theorem shellLogCoefficient_eq_repeatedCumulant {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (P : ExteriorMap n n)
    (V : Algebra n) (r : ℕ) :
    let M := ExteriorAlgebra.map ((LinearMap.id : ExteriorMap n n).prod P)
    let E := externalCovarianceFunctional C
    finiteVolumeBBFGridLogCoefficient C P V r =
      ((r.factorial : ℂ)⁻¹) • firstSourceCumulantMultilinear (V := Fin r) E
        (fun _ => M V) := by
  intro M E
  have hM : firstSourceExternalMomentSeries (E.comp M.toLinearMap) V =
      firstSourceExternalMomentSeries E (M V) := by
    ext k
    simp [firstSourceExternalMomentSeries, ← map_pow]
  change firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries (E.comp M.toLinearMap) V) r = _
  rw [hM, firstSourceCumulantMultilinear_gaussian,
    firstSourceGaussianRepeatedCumulant_log_coefficient, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero r), one_smul]

/-- At a fixed connected order, the difference caused by the incoming
finite defect is the sum over the first changed endpoint. All earlier
slots are bulk slots. The later slots use the full input. The identity
holds in the whole retained exterior algebra, including its vacuum. -/
theorem shellLogCoefficient_add_sub_eq_firstEndpoint {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (P : ExteriorMap n n)
    (V Δ : Algebra n) (r : ℕ) :
    let M := ExteriorAlgebra.map ((LinearMap.id : ExteriorMap n n).prod P)
    let E := externalCovarianceFunctional C
    finiteVolumeBBFGridLogCoefficient C P (V + Δ) r - finiteVolumeBBFGridLogCoefficient C P V r =
      ((r.factorial : ℂ)⁻¹) • ∑ i : Fin r,
        firstSourceCumulantMultilinear E
          (fun j => if j < i then M V else if j = i then M Δ else M (V + Δ)) := by
  classical
  intro M E
  rw [shellLogCoefficient_eq_repeatedCumulant, shellLogCoefficient_eq_repeatedCumulant,
    ← smul_sub]
  apply congrArg (fun z : Algebra n => ((r.factorial : ℂ)⁻¹) • z)
  rw [← neg_sub (firstSourceCumulantMultilinear E (fun _ : Fin r => M V))
    (firstSourceCumulantMultilinear E (fun _ : Fin r => M (V + Δ)))]
  have h :=
    (firstSourceCumulantMultilinear (V := Fin r) E).map_sub_map_piecewise
      (fun _ => M V) (fun _ => M (V + Δ)) Finset.univ
  simp only [Finset.piecewise_univ, Finset.mem_univ, true_implies] at h
  rw [h, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let f := firstSourceCumulantMultilinear (V := Fin r) E
  let a (j : Fin r) := if j < i then M V else M (V + Δ)
  have h₁ : (fun j : Fin r => if j < i then M V else if i = j then M V - M (V + Δ)
      else M (V + Δ)) = Function.update a i (-M Δ) := by
    funext j
    by_cases hij : j = i
    · subst j
      simp [map_add]
    · simp [Function.update_of_ne hij, hij, Ne.symm hij, a]
  have h₂ : (fun j : Fin r => if j < i then M V else if j = i then M Δ else M (V + Δ)) =
      Function.update a i (M Δ) := by
    funext j
    by_cases hij : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hij, hij, a]
  rw [h₁, h₂]
  exact neg_eq_iff_eq_neg.mpr (f.map_update_neg a i (M Δ))

/-- Apply the endpoint subtraction to the two inputs on the actual
common shifted grid, in its prescribed field units and active space. -/
theorem GridModes.shellLogCoefficient_sub_eq_firstEndpoint {n j : ℕ}
    (F : GridModes n) (D : KernelChart) (m r : ℕ)
    (u : KernelState D j) (R : PosWord → Raw)
    (l : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {S : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource S) (δ : Algebra n) :
    letI _sites := F.sites
    let C := finiteVolumeBBFGridCovariance F.period F.twist F.index (D.mult j u.1)
    let P := finiteVolumeActiveModeProjection (F.slow (j+1))
    let M := ExteriorAlgebra.map ((LinearMap.id : ExteriorMap n n).prod P)
    let E := externalCovarianceFunctional C
    let V := F.bulk j (D.input u.1 u.2) + F.sourceValue m j S A (D.sourceInput u R l)
    let Δ := ExteriorAlgebra.map (diracScalarGeneratorMap
      ((1 + KernelChart.z u.1) ^ (-(1/2 : ℂ))) id id) δ
    finiteVolumeBBFGridLogCoefficient C P (V + Δ) r - finiteVolumeBBFGridLogCoefficient C P V r =
      ((r.factorial : ℂ)⁻¹) • ∑ i : Fin r,
        firstSourceCumulantMultilinear E
          (fun j => if j < i then M V else if j = i then M Δ else M (V + Δ)) := by
  letI _sites := F.sites
  intro C P M E V Δ
  exact shellLogCoefficient_add_sub_eq_firstEndpoint C P V Δ r

end TiltedIsing.Impl.RG.Packet3

