-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLabelledOperations
public import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic

/-! # The two source variables inside a formal connected activity -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open PowerSeries

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

private theorem vacuumPlanarSpatial_labelledJet_const_coeff_one
    (n : ℕ) (x u v : A) :
    vacuumPlanarSpatial_labelledJet (fun _ : A => PowerSeries.coeff n (1 : PowerSeries B)) x u v =
      PowerSeries.coeff n (1 : PowerSeries (VacuumPlanarSpatialLabelledJet B)) := by
  rw [vacuumPlanarSpatial_labelledJet_const, PowerSeries.coeff_one, PowerSeries.coeff_one]
  split_ifs <;> rfl

private theorem vacuumPlanarSpatial_labelledJet_pow_coeff
    (f : A → PowerSeries B) (x u v : A)
    (hf : ∀ n, AnalyticAt ℂ (fun t => PowerSeries.coeff n (f t)) x)
    (k n : ℕ) :
    let J := PowerSeries.mk (fun n =>
      vacuumPlanarSpatial_labelledJet (fun t => PowerSeries.coeff n (f t)) x u v)
    AnalyticAt ℂ (fun t => PowerSeries.coeff n ((f t)^k)) x ∧
      vacuumPlanarSpatial_labelledJet (fun t => PowerSeries.coeff n ((f t)^k)) x u v =
        PowerSeries.coeff n (J^k) := by
  classical
  intro J
  induction k generalizing n with
  | zero =>
    simp only [pow_zero]
    exact ⟨analyticAt_const, vacuumPlanarSpatial_labelledJet_const_coeff_one n x u v⟩
  | succ k ih =>
    simp_rw [pow_succ', PowerSeries.coeff_mul]
    let R (p : ℕ × ℕ) (t : A) := PowerSeries.coeff p.1 (f t) * PowerSeries.coeff p.2 ((f t)^k)
    have hR (p : ℕ × ℕ) : AnalyticAt ℂ (R p) x := (hf p.1).mul (ih p.2).1
    refine ⟨Finset.analyticAt_fun_sum _ (fun p _ => hR p), ?_⟩
    rw [vacuumPlanarSpatial_labelledJet_sum _ R x u v (fun p _ => hR p)]
    apply Finset.sum_congr rfl
    intro p _
    rw [vacuumPlanarSpatial_labelledJet_mul _ _ _ _ _ (hf p.1) (ih p.2).1,
      (ih p.2).2]
    simp only [J, PowerSeries.coeff_mk]

private theorem vacuumPlanarSpatial_labelledJet_sub_const
    (f : A → B) (c : B) (x u v : A) (hf : AnalyticAt ℂ f x) :
    vacuumPlanarSpatial_labelledJet (fun t => f t - c) x u v =
      vacuumPlanarSpatial_labelledJet f x u v -
        vacuumPlanarSpatial_labelledJet (fun _ : A => c) x u v := by
  have he : (fun t => f t-c) = fun t => f t + ((-1 : ℂ) • c) := by
    funext t
    rw [neg_one_smul, sub_eq_add_neg]
  rw [he, vacuumPlanarSpatial_labelledJet_add _ _ _ _ _ hf analyticAt_const]
  have hc := vacuumPlanarSpatial_labelledJet_smul (-1 : ℂ) (fun _ : A => c) x u v analyticAt_const
  rw [hc, neg_one_smul, sub_eq_add_neg]

/-- The ordinary connected coefficient in one formal activity
commutes with taking the two labelled source coefficients. This
preserves the normalization of every activity and source slot. -/
theorem vacuumPlanarSpatial_labelledJet_connectedCoeff
    (f : A → PowerSeries B) (x u v : A)
    (hf : ∀ n, AnalyticAt ℂ (fun t => PowerSeries.coeff n (f t)) x) (n : ℕ) :
    let J := PowerSeries.mk (fun n =>
      vacuumPlanarSpatial_labelledJet (fun t => PowerSeries.coeff n (f t)) x u v)
    vacuumPlanarSpatial_labelledJet (fun t => firstSourceOrdinaryLogCoefficient (f t) n) x u v =
      firstSourceOrdinaryLogCoefficient J n := by
  classical
  intro J
  let R (t : A) := f t - 1
  have hR (k : ℕ) : AnalyticAt ℂ (fun t => PowerSeries.coeff k (R t)) x := by
    simp only [R, map_sub]
    exact (hf k).sub analyticAt_const
  let Q := PowerSeries.mk (fun n =>
    vacuumPlanarSpatial_labelledJet (fun t => PowerSeries.coeff n (R t)) x u v)
  have hQ : Q = J-1 := by
    apply PowerSeries.ext
    intro k
    simp only [Q, J, R, PowerSeries.coeff_mk, map_sub]
    rw [vacuumPlanarSpatial_labelledJet_sub_const _ _ _ _ _ (hf k),
      vacuumPlanarSpatial_labelledJet_const_coeff_one]
  let c (r : ℕ) := (((-1 : ℂ)^(r-1))/(r : ℂ))
  let term (r : ℕ) (t : A) := c r • PowerSeries.coeff n ((R t)^r)
  have ht (r : ℕ) : AnalyticAt ℂ (term r) x :=
    (vacuumPlanarSpatial_labelledJet_pow_coeff R x u v hR r n).1.const_smul (c := c r)
  change vacuumPlanarSpatial_labelledJet
    (fun t => ∑ r ∈ (Finset.range (n+1)).erase 0, term r t) x u v =
      ∑ r ∈ (Finset.range (n+1)).erase 0, c r • PowerSeries.coeff n ((J-1)^r)
  rw [vacuumPlanarSpatial_labelledJet_sum _ term x u v (fun r _ => ht r)]
  apply Finset.sum_congr rfl
  intro r _
  have hr := vacuumPlanarSpatial_labelledJet_pow_coeff R x u v hR r n
  rw [vacuumPlanarSpatial_labelledJet_smul _ _ _ _ _ hr.1, hr.2, ← hQ]

/-- A Gaussian moment coefficient lifts into the labelled source
algebra before any activity summation. -/
theorem vacuumPlanarSpatial_labelledJet_momentCoeff
    {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]
    (L : B →L[ℂ] D) (f : A → B) (x u v : A)
    (hf : AnalyticAt ℂ f x) (n : ℕ) :
    vacuumPlanarSpatial_labelledJet (fun t =>
      PowerSeries.coeff n (firstSourceExternalMomentSeries L.toLinearMap (f t))) x u v =
        PowerSeries.coeff n
          (firstSourceExternalMomentSeries (vacuumPlanarSpatial_labelledMap L.toLinearMap)
            (vacuumPlanarSpatial_labelledJet f x u v)) := by
  have hp : ∀ k, vacuumPlanarSpatial_labelledJet (fun t => f t ^ k) x u v =
      vacuumPlanarSpatial_labelledJet f x u v ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      exact vacuumPlanarSpatial_labelledJet_const 1 x u v
    | succ k ih =>
      simp only [pow_succ]
      have ha : AnalyticAt ℂ (fun t => f t^k) x := hf.pow k
      rw [vacuumPlanarSpatial_labelledJet_mul (fun t => f t^k) f x u v ha hf, ih]
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk]
  let g (t : A) := f t^n
  have hg : AnalyticAt ℂ g x := hf.pow n
  have hLg : AnalyticAt ℂ (L ∘ g) x := (L.analyticAt _).comp hg
  change vacuumPlanarSpatial_labelledJet (fun t => (n.factorial : ℂ)⁻¹ • (L ∘ g) t) x u v = _
  rw [vacuumPlanarSpatial_labelledJet_smul _ (L ∘ g) x u v hLg,
    vacuumPlanarSpatial_labelledJet_map L g x u v hg]
  exact congrArg (fun z => (n.factorial : ℂ)⁻¹ • vacuumPlanarSpatial_labelledMap L.toLinearMap z) (hp n)

end TiltedIsing.Impl.RG.Packet3

