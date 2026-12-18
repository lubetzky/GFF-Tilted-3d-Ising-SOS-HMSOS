-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedSeries
import all TiltedIsing.Impl.Reference.ReceivingSeries
import TiltedIsing.Impl.RG.FirstSourcesAnalyticResummation
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic

/-! # Resummation from the connected scalar vacuum -/

public section

open PowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem coeff_subst_exp_of_zero (f : PowerSeries ℂ) (hf : coeff 0 f = 0) (n : ℕ) :
    coeff n ((PowerSeries.exp ℂ).subst f) =
      ∑' r : ℕ, ((r.factorial : ℂ)⁻¹) • coeff n (f ^ r) := by
  have hf' : constantCoeff f = 0 := by rwa [← coeff_zero_eq_constantCoeff]
  have hSub := HasSubst.of_constantCoeff_zero' hf'
  have hzero (r : ℕ) (hr : r ∉ Finset.range (n+1)) : coeff n (f ^ r) = 0 := by
    have h := firstSource_normalized_high_power (f+1) (by simp [hf']) n r (by
      simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hr)
    simpa only [add_sub_cancel_right] using h
  rw [coeff_subst' hSub, finsum_eq_sum_of_support_subset (s := Finset.range (n+1)), tsum_eq_sum
    (s := Finset.range (n+1))]
  · apply Finset.sum_congr rfl
    intro r _
    congr 1
    simp [coeff_exp]
  · exact fun r hr => by rw [hzero r hr, smul_zero]
  · intro r hr
    by_contra hout
    apply hr
    change coeff r (PowerSeries.exp ℂ) • coeff n (f^r) = 0
    rw [hzero r hout, smul_zero]

private theorem summable_coeff_subst_exp_of_zero (f : PowerSeries ℂ) (hf : coeff 0 f = 0)
    (hs : Summable (fun n => ‖coeff n f‖)) :
    Summable (fun n => ‖coeff n ((PowerSeries.exp ℂ).subst f)‖) := by
  have h := firstSourceBanachSeries_exp_absolute f hs
  have hs' := (Equiv.prodComm ℕ ℕ).summable_iff.mpr h
  have h' := (summable_prod_of_nonneg (fun p : ℕ × ℕ => norm_nonneg
    (((p.2.factorial : ℂ)⁻¹) • coeff p.1 (f ^ p.2)))).mp
    hs'
  refine h'.2.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [coeff_subst_exp_of_zero f hf]
  exact norm_tsum_le_tsum_norm (h'.1 n)

private theorem inverse_scalar_series_of_summable_log (F : PowerSeries ℂ) (hF : coeff 0 F = 1)
    (hs : Summable (fun n => ‖firstSourceOrdinaryLogCoefficient F n‖)) :
    ∃ I : PowerSeries ℂ, F * I = 1 ∧ Summable (fun n => ‖coeff n I‖) := by
  let S := firstSourceOrdinaryLogSeries F
  have hS : coeff 0 S = 0 := firstSourceOrdinaryLogSeries_zero F
  have hS' : constantCoeff S = 0 := by rwa [← coeff_zero_eq_constantCoeff]
  have hSub := HasSubst.of_constantCoeff_zero' hS'
  have hSubNeg := HasSubst.of_constantCoeff_zero' (show constantCoeff (-S) = 0 by simp [hS'])
  have hExp : (PowerSeries.exp ℂ).subst S = F := by
    ext n
    rw [coeff_subst_exp_of_zero S hS, tsum_eq_sum (s := Finset.range (n+1))]
    · exact firstSourceOrdinary_exp_log_coefficient F hF n
    · intro r hr
      have h := firstSource_normalized_high_power (S+1) (by simp [hS']) n r (by
        simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hr)
      rw [show coeff n (S ^ r) = 0 by simpa only [add_sub_cancel_right] using h, smul_zero]
  refine ⟨(PowerSeries.exp ℂ).subst (-S), ?_, ?_⟩
  · have hneg : (evalNegHom (PowerSeries.exp ℂ)).subst S =
        (PowerSeries.exp ℂ).subst (-S) := by
      ext n
      rw [coeff_subst' hSub, coeff_subst' hSubNeg]
      apply finsum_congr
      intro r
      have hp : (-S)^r = (-1 : ℂ)^r • S^r := by
        rw [← neg_one_smul ℂ S, smul_pow]
      rw [evalNegHom, coeff_rescale, hp, coeff_smul]
      simp only [smul_eq_mul]
      ring
    rw [← hExp, ← hneg, ← subst_mul hSub, exp_mul_exp_neg_eq_one, ← coe_substAlgHom hSub, map_one]
  · apply summable_coeff_subst_exp_of_zero (-S) (by rw [map_neg, hS, neg_zero])
    simpa only [map_neg, norm_neg, S, firstSourceOrdinaryLogSeries, coeff_mk] using hs

noncomputable local instance resumFinite (m : ℕ) : FiniteDimensional ℂ (Alg m) :=
  Module.Finite.of_basis (basis m)

noncomputable local instance resumNormed (m : ℕ) : NormedRing (Alg m) :=
  firstSourceFiniteAlgebraNormedRing (Alg m)

noncomputable local instance resumAlgebra (m : ℕ) : NormedAlgebra ℂ (Alg m) :=
  firstSourceFiniteAlgebraNormedAlgebra (Alg m)

local instance resumComplete (m : ℕ) : CompleteSpace (Alg m) :=
  firstSourceFiniteAlgebra_complete (Alg m)

private theorem scalarFree_series_pow_eq_zero {m : ℕ} (F : PowerSeries (Alg m))
    (hF : ∀ n, scalarPart (coeff n F) = 0) : F ^ (4*m+1) = 0 := by
  have h (k n : ℕ) (l : List (Alg m)) (hL : ∀ x ∈ l, scalarPart x = 0)
      (hk : 4*m < l.length + k) : l.prod * coeff n (F^k) = 0 := by
    induction k generalizing n l with
    | zero =>
      rw [list_prod_eq_zero_of_scalarPart l hL (by simpa using hk), zero_mul]
    | succ k ih =>
      rw [pow_succ', coeff_mul, Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro p _
      rw [← mul_assoc, ← show (l ++ [coeff p.1 F]).prod = l.prod * coeff p.1 F by
        simp [List.prod_append]]
      exact ih p.2 (l ++ [coeff p.1 F]) (fun x hx => by
        rcases List.mem_append.mp hx with h | h
        · exact hL x h
        · simpa only [List.mem_singleton.mp h] using hF p.1)
        (by simp only [List.length_append, List.length_singleton]; omega)
  ext n
  simpa only [List.prod_nil, one_mul, map_zero] using
    h (4*m+1) n [] (by simp) (by simp)

private theorem summable_norm_coeff_mul {B : Type*} [NormedRing B] [CompleteSpace B]
    (F G : PowerSeries B) (hF : Summable (fun n => ‖coeff n F‖))
    (hG : Summable (fun n => ‖coeff n G‖)) :
    Summable (fun n => ‖coeff n (F*G)‖) := by
  simpa only [coeff_mul] using summable_norm_sum_mul_antidiagonal_of_summable_norm hF hG

/-- At a fixed period, absolute convergence of the connected scalar
vacuum suffices for the absolute convergence of the marked series in
the finite exterior algebra. The scalar inverse is the exponential of
the negative connected vacuum. The remaining inverse is a finite sum
because its coefficients have positive field degree. -/
theorem summable_norm_markedStepLogSeries_of_vacuumLog {m n : ℕ}
    (F : Alg m →ₗ[ℂ] Alg n) (hF : F 1 = 1) {X : Alg m}
    (hX : scalarPart X = 0) (J : Alg m)
    (hs : Summable (fun k => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ F) X) k‖)) :
    Summable (fun k => ‖coeff k (markedStepLogSeries F X J)‖) := by
  classical
  let M := firstSourceExternalMomentSeries F X
  let aug : Alg n →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  let S := PowerSeries.map aug.toRingHom M
  have hS : S = firstSourceExternalMomentSeries (scalarPart ∘ₗ F) X := by
    ext k
    simp only [S, M, coeff_map, firstSourceExternalMomentSeries, coeff_mk,
      AlgHom.toRingHom_eq_coe, LinearMap.comp_apply]
    change aug (_ • _) = _
    rw [show ∀ Y : Alg n, aug Y = scalarPart Y from fun Y => (scalarPart_apply Y).symm,
      map_smul]
  have hm : coeff 0 M = 1 := by simp [M, firstSourceExternalMomentSeries, hF]
  have hs₀ : coeff 0 S = 1 := by simp [S, coeff_map, hm]
  rw [← hS] at hs
  obtain ⟨I,hI,hIs⟩ := inverse_scalar_series_of_summable_log S hs₀ hs
  let C := PowerSeries.map (algebraMap ℂ (Alg n)) I
  let A := M*C-1
  have hCs : Summable (fun k => ‖coeff k C‖) := by
    have hnorm (z : ℂ) : ‖algebraMap ℂ (Alg n) z‖ ≤ ‖z‖ * ‖(1 : Alg n)‖ := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact norm_smul_le _ _
    refine (hIs.mul_right ‖(1 : Alg n)‖).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro k
    rw [show coeff k C = algebraMap ℂ (Alg n) (coeff k I) from coeff_map _ _ _]
    exact hnorm _
  have hsC : PowerSeries.map aug.toRingHom C = I := by
    ext k
    simp only [C, coeff_map]
    change aug (algebraMap ℂ (Alg n) (coeff k I)) = coeff k I
    dsimp only [aug]
    simpa only [scalarPart_apply] using (scalarPart_algebraMap (m := n) (coeff k I))
  have hsA : PowerSeries.map aug.toRingHom A = 0 := by
    rw [show A = M*C-1 by rfl, map_sub, map_mul, map_one, hsC, show
      PowerSeries.map aug.toRingHom M = S by rfl, hI, sub_self]
  have hn : (-A)^(4*n+1) = 0 := by
    apply scalarFree_series_pow_eq_zero
    intro k
    have h := congrArg (coeff k) hsA
    rw [coeff_map, map_zero] at h
    change aug (coeff k A) = 0 at h
    rw [scalarPart_apply]
    change aug (coeff k (-A)) = 0
    rw [map_neg, map_neg, h, neg_zero]
  let K := ∑ k ∈ Finset.range (4*n+1), (-A)^k
  have hAK : (1+A)*K = 1 := by
    have h := mul_geom_sum (-A) (4*n+1)
    rw [hn, zero_sub, show -A - 1 = -(1+A) by abel, neg_mul, neg_inj] at h
    exact h
  have hinv : M*(C*K) = 1 := by
    rw [← mul_assoc, show M*C = 1+A by dsimp only [A]; abel, hAK]
  let H := markedStepMomentSeries F X J
  have hEq : markedStepLogSeries F X J = (C*K)*H := by
    have hUnit : IsUnit (constantCoeff M) := by
      rw [← coeff_zero_eq_constantCoeff, hm]
      exact isUnit_one
    apply (isUnit_iff_constantCoeff.mpr hUnit).mul_left_cancel
    rw [momentSeries_mul_markedStepLogSeries F hF, ← mul_assoc, hinv, one_mul]
  have hM := momentSeries_summable F hX
  have hH : Summable (fun k => ‖coeff k H‖) :=
    momentSeries_summable (F.comp (LinearMap.mulRight ℂ J)) hX
  have hOne : Summable (fun k => ‖coeff k (1 : PowerSeries (Alg n))‖) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    simp only [Finset.mem_singleton] at hk
    simp only [coeff_one, if_neg hk]
    exact norm_zero
  have hA : Summable (fun k => ‖coeff k (-A)‖) := by
    refine ((summable_norm_coeff_mul M C hM hCs).add hOne).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun k => ?_
    rw [map_neg, show A = M*C-1 from rfl, map_sub]
    exact (norm_neg _).trans_le (norm_sub_le _ _)
  have hK : Summable (fun k => ‖coeff k K‖) := by
    simp only [K, map_sum]
    exact (summable_sum fun k (_ : k ∈ Finset.range (4*n+1)) =>
      (firstSourceBanachSeries_pow (-A) hA k).1).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun _ => norm_sum_le _ _)
  rw [hEq]
  exact summable_norm_coeff_mul _ _ (summable_norm_coeff_mul C K hCs hK) hH

end TiltedIsing.Impl.Reference.Packet7R1
