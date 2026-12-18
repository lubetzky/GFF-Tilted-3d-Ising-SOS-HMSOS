-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLabelledActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityCentered
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
import Mathlib.Tactic

/-! # Evaluate a formal activity in the two labelled source variables -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Continuous coefficientwise extension of a linear functional to the
two labelled square-zero source variables. -/
@[expose] noncomputable def vacuumPlanarSpatial_labelledContinuousMap
    {B D : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [NormedRing D] [NormedAlgebra ℂ D] (L : B →L[ℂ] D) :
    VacuumPlanarSpatialLabelledJet B →L[ℂ] VacuumPlanarSpatialLabelledJet D :=
  (vacuumPlanarSpatial_labelledMap L.toLinearMap).mkContinuous ‖L‖ (fun a => by
    simp only [TrivSqZeroExt.norm_def, vacuumPlanarSpatial_labelledMap, LinearMap.coe_mk,
      AddHom.coe_mk, ContinuousLinearMap.coe_coe, mul_add]
    exact add_le_add (add_le_add (L.le_opNorm _) (L.le_opNorm _))
      (add_le_add (L.le_opNorm _) (L.le_opNorm _)))

private theorem vacuumPlanarSpatial_exp_eq_sum_of_pow_eq_zero
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (b : B) (N : ℕ) (hb : b^N = 0) :
    NormedSpace.exp b = ∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ • b^n := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  apply tsum_eq_sum
  intro n hn
  rw [pow_eq_zero_of_le (Nat.le_of_not_gt (fun ht => hn (Finset.mem_range.mpr ht))) hb, smul_zero]

/-- For a uniformly nilpotent input polynomial, the labelled coefficients
of its exponential agree with the exponential of the two-source jet. -/
theorem vacuumPlanarSpatial_labelledJet_exp_of_pow_eq_zero
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (f : A → B) (x u v : A) (hf : AnalyticAt ℂ f x) (N : ℕ) (hN : ∀ t, f t ^ N = 0) :
    vacuumPlanarSpatial_labelledJet (fun t => NormedSpace.exp (f t)) x u v =
      NormedSpace.exp (vacuumPlanarSpatial_labelledJet f x u v) := by
  have hpow (n : ℕ) :
      vacuumPlanarSpatial_labelledJet (fun t => f t ^ n) x u v =
        vacuumPlanarSpatial_labelledJet f x u v ^ n := by
    induction n with
    | zero =>
      simp only [pow_zero]
      exact vacuumPlanarSpatial_labelledJet_const 1 x u v
    | succ n ih =>
      simp only [pow_succ]
      rw [vacuumPlanarSpatial_labelledJet_mul (fun t => f t ^ n) f x u v (hf.pow n) hf, ih]
  let M := vacuumPlanarSpatial_labelledJet f x u v
  let a (n : ℕ) := (n.factorial : ℂ)⁻¹
  have hCoeff (n : ℕ) :
      vacuumPlanarSpatial_labelledJet (fun t => a n • f t ^ n) x u v = a n • M ^ n :=
    (vacuumPlanarSpatial_labelledJet_smul (a n) (fun t => f t ^ n) x u v (hf.pow n)).trans
      (congrArg (fun z : VacuumPlanarSpatialLabelledJet B => a n • z) (hpow n))
  have hMN : M ^ N = 0 := by
    rw [← hpow N, show (fun t => f t ^ N) = (fun _ => 0) from funext hN]
    exact vacuumPlanarSpatial_labelledJet_const 0 x u v
  rw [show (fun t => NormedSpace.exp (f t)) = (fun t => ∑ n ∈ Finset.range N, a n • f t ^ n)
    from funext (fun t => vacuumPlanarSpatial_exp_eq_sum_of_pow_eq_zero (f t) N (hN t)),
    vacuumPlanarSpatial_exp_eq_sum_of_pow_eq_zero M N hMN]
  let term (n : ℕ) (t : A) := a n • f t ^ n
  have ha (n : ℕ) : AnalyticAt ℂ (term n) x := (hf.pow n).const_smul (c := a n)
  rw [vacuumPlanarSpatial_labelledJet_sum (Finset.range N) term x u v (fun n _ => ha n)]
  exact Finset.sum_congr rfl (fun n _ => hCoeff n)

end TiltedIsing.Impl.RG.Packet3

