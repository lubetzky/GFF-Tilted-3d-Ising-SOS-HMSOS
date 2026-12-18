-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVFiniteShellCoefficients
import Mathlib.Tactic

/-! # Regrouping the incoming formal action before shell integration

A fixed output coefficient of the composite exponential,
integration and logarithm depends only on the incoming coefficients
below its joint multi-index. The finite summand labels may include the
incoming exterior degree.
-/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem le_of_mem_finsuppAntidiag {V : Type*} [DecidableEq V]
    {s : ℕ} {d : V →₀ ℕ} {a : ℕ →₀ V →₀ ℕ}
    (ha : a ∈ Finset.finsuppAntidiag (Finset.range s) d) {i : ℕ}
    (hi : i ∈ Finset.range s) : a i ≤ d := by
  intro j
  rw [← (Finset.mem_finsuppAntidiag.mp ha).1, Finsupp.finsetSum_apply]
  exact Finset.single_le_sum (fun k _ => Nat.zero_le (a k j)) hi

/-- Reconstruction of the incoming action only needs joint coefficients
below the output multi-index. The bound includes the zero multi-index. -/
theorem referenceUV_formalSourceShellStep_coeff_congr {V A B : Type*}
    [DecidableEq V] [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [Algebra ℚ A] [Algebra ℚ B] [IsScalarTower ℚ ℂ A] [IsScalarTower ℚ ℂ B]
    (E : A →ₗ[ℂ] B) (hE : E 1 = 1) (W U : MvPowerSeries V A)
    (hW : W.constantCoeff = 0) (hU : U.constantCoeff = 0)
    (d : V →₀ ℕ) (h : ∀ a ≤ d, coeff a W = coeff a U) :
    coeff d (referenceUV_formalSourceShellStep E.toAddMonoidHom W) =
      coeff d (referenceUV_formalSourceShellStep E.toAddMonoidHom U) := by
  rw [referenceUV_formalSourceShellStep_coeff_finite E.toAddMonoidHom hE W hW d,
    referenceUV_formalSourceShellStep_coeff_finite E.toAddMonoidHom hE U hU d]
  simp only [referenceUV_finiteLog, map_sum, LinearMap.map_smul_of_tower]
  refine Finset.sum_congr rfl fun s _ => congrArg (_ • ·) ?_
  rw [coeff_pow, coeff_pow]
  refine Finset.sum_congr rfl fun a ha => Finset.prod_congr rfl fun i hi => ?_
  rw [map_sub, map_sub]
  congr 1
  rw [referenceUV_formalShellPartition_coeff_finite E W hW,
    referenceUV_formalShellPartition_coeff_finite E U hU]
  refine Finset.sum_congr rfl fun t _ => congrArg (_ • ·) ?_
  refine Finset.sum_congr rfl fun b hb => congrArg E ?_
  refine Finset.prod_congr rfl fun j hj => h _ ?_
  exact (le_of_mem_finsuppAntidiag hb hj).trans (le_of_mem_finsuppAntidiag ha hi)

/-- The exponential part of a shell on a reconstructed action. At
each ordered incoming vertex the summand label can be chosen independently.
The factorial is the one in the formal exponential. -/
theorem referenceUV_formalShellPartition_coeff_sum_vertices {V I A B : Type*}
    [DecidableEq V] [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (E : A →ₗ[ℂ] B) (W : MvPowerSeries V A) (hW : W.constantCoeff = 0)
    (d : V →₀ ℕ) (degrees : (V →₀ ℕ) → Finset I) (vertex : (V →₀ ℕ) → I → A)
    (h : ∀ a ≤ d, coeff a W = ∑ i ∈ degrees a, vertex a i) :
    coeff d (referenceUV_multivariateSeriesMap E.toAddMonoidHom
      (referenceUV_formalSourceExp W)) =
      ∑ s ∈ Finset.range (d.degree+1), ((s.factorial : ℂ)⁻¹) •
        ∑ a ∈ Finset.finsuppAntidiag (Finset.range s) d,
          ∑ p ∈ (Finset.range s).pi (fun i => degrees (a i)),
            E (∏ i ∈ (Finset.range s).attach, vertex (a i.val) (p i.val i.property)) := by
  classical
  rw [referenceUV_formalShellPartition_coeff_finite E W hW]
  refine Finset.sum_congr rfl fun s _ => congrArg (_ • ·) ?_
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [show (∏ i ∈ Finset.range s, coeff (a i) W) =
    ∏ i ∈ Finset.range s, ∑ j ∈ degrees (a i), vertex (a i) j from
      Finset.prod_congr rfl fun i hi => h _ (le_of_mem_finsuppAntidiag ha hi)]
  rw [Finset.prod_sum, map_sum]

end TiltedIsing.Impl.RG
