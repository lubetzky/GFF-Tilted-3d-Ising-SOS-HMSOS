-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledMap
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLabelledActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLabelledExponential
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityCentered
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOrderReadout
import Mathlib.Tactic

/-! # Moment and connected activity coefficients in the all-word jet -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Topology

variable {X B : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

private theorem allWordLabelledJet_zero (x : X) (m : ℕ) (v : Fin m → X) :
    allWordLabelledJet x m v (fun _ : X => (0 : B)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    apply TrivSqZeroExt.ext
    · exact ih (Fin.init v)
    · change allWordLabelledJet x m (Fin.init v)
        (fun t => fderiv ℂ (fun _ => (0 : B)) t (v (Fin.last m))) = 0
      simpa only [fderiv_const_apply,ContinuousLinearMap.zero_apply] using ih (Fin.init v)

private theorem allWordLabelledJet_one (x : X) (m : ℕ) (v : Fin m → X) :
    allWordLabelledJet x m v (fun _ : X => (1 : B)) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    apply TrivSqZeroExt.ext
    · exact ih (Fin.init v)
    · change allWordLabelledJet x m (Fin.init v)
        (fun t => fderiv ℂ (fun _ => (1 : B)) t (v (Fin.last m))) = 0
      simpa only [fderiv_const_apply,ContinuousLinearMap.zero_apply] using allWordLabelledJet_zero (B := B) x m (Fin.init v)

private theorem allWordLabelledJet_scalarMap (c : ℂ) (m : ℕ) (z : AllWordLabelledJet B m) :
    allWordLabelledJetContinuousMap (c • ContinuousLinearMap.id ℂ B) m z = c • z := by
  induction m with
  | zero => rfl
  | succ m ih => exact TrivSqZeroExt.ext (ih z.fst) (ih z.snd)

private theorem allWordLabelledJet_smul (c : ℂ) (x : X) (m : ℕ) (v : Fin m → X)
    (f : X → B) (hf : AnalyticAt ℂ f x) :
    allWordLabelledJet x m v (fun t => c • f t) = c • allWordLabelledJet x m v f := by
  let L : B →L[ℂ] B := c • ContinuousLinearMap.id ℂ B
  exact (allWordLabelledJet_map L x m v f hf).trans (allWordLabelledJet_scalarMap c m _)

private theorem allWordLabelledJet_sum {I : Type*} (S : Finset I) (x : X) (m : ℕ)
    (v : Fin m → X) (f : I → X → B) (hf : ∀ i ∈ S, AnalyticAt ℂ (f i) x) :
    allWordLabelledJet x m v (fun t => ∑ i ∈ S, f i t) =
      ∑ i ∈ S, allWordLabelledJet x m v (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using allWordLabelledJet_zero (B := B) x m v
  | insert i S hi ih =>
    have hs j (hj : j ∈ S) := hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [allWordLabelledJet_add x m v (f i) (fun t => ∑ j ∈ S, f j t)
      (hf i (Finset.mem_insert_self i S)) (Finset.analyticAt_fun_sum S hs), ih hs]

private theorem allWordLabelledJet_pow (x : X) (m : ℕ) (v : Fin m → X)
    (f : X → B) (hf : AnalyticAt ℂ f x) (n : ℕ) :
    allWordLabelledJet x m v (fun t => f t ^ n) = allWordLabelledJet x m v f ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using allWordLabelledJet_one (B := B) x m v
  | succ n ih =>
    simp only [pow_succ]
    rw [allWordLabelledJet_mul x m v (fun t => f t ^ n) f (hf.pow n) hf,ih]

/-- Exponentiating a finite Grassmann polynomial commutes with the
labelled jet of any order. Its nilpotence makes both sums finite. -/
theorem allWordLabelledJet_exp_of_pow_eq_zero
    (x : X) (m : ℕ) (v : Fin m → X) (f : X → B) (hf : AnalyticAt ℂ f x)
    (N : ℕ) (hN : ∀ t, f t ^ N = 0) :
    allWordLabelledJet x m v (fun t => NormedSpace.exp (f t)) =
      NormedSpace.exp (allWordLabelledJet x m v f) := by
  let J := allWordLabelledJet x m v f
  have hJ : J^N = 0 := by
    rw [← allWordLabelledJet_pow x m v f hf N, show (fun t => f t ^ N) = (fun _ => 0) from funext hN]
    exact allWordLabelledJet_zero x m v
  let a (n : ℕ) := (n.factorial : ℂ)⁻¹
  have he : (fun t => NormedSpace.exp (f t)) = (fun t => ∑ n ∈ Finset.range N, a n • f t^n) :=
    funext (fun t => vacuumPlanarSpatial_exp_eq_sum_of_pow_eq_zero (f t) N (hN t))
  rw [he, vacuumPlanarSpatial_exp_eq_sum_of_pow_eq_zero J N hJ]
  rw [allWordLabelledJet_sum _ x m v (fun n t => a n • f t^n)
    (fun n _ => (hf.pow n).const_smul (c := a n))]
  apply Finset.sum_congr rfl
  intro n _
  rw [allWordLabelledJet_smul (a n) x m v (fun t => f t^n) (hf.pow n),
    allWordLabelledJet_pow x m v f hf]

private theorem allWordLabelledJet_pow_activityCoeff
    (x : X) (m : ℕ) (v : Fin m → X) (f : X → PowerSeries B)
    (hf : ∀ n, AnalyticAt ℂ (fun t => PowerSeries.coeff n (f t)) x)
    (k n : ℕ) :
    let J := PowerSeries.mk (fun n =>
      allWordLabelledJet x m v (fun t => PowerSeries.coeff n (f t)))
    AnalyticAt ℂ (fun t => PowerSeries.coeff n ((f t)^k)) x ∧
      allWordLabelledJet x m v (fun t => PowerSeries.coeff n ((f t)^k)) =
        PowerSeries.coeff n (J^k) := by
  classical
  intro J
  induction k generalizing n with
  | zero =>
    simp only [pow_zero,PowerSeries.coeff_one]
    refine ⟨analyticAt_const,?_⟩
    split_ifs
    · exact allWordLabelledJet_one x m v
    · exact allWordLabelledJet_zero x m v
  | succ k ih =>
    simp_rw [pow_succ', PowerSeries.coeff_mul]
    let R (p : ℕ × ℕ) (t : X) := PowerSeries.coeff p.1 (f t) * PowerSeries.coeff p.2 ((f t)^k)
    have hR (p : ℕ × ℕ) : AnalyticAt ℂ (R p) x := (hf p.1).mul (ih p.2).1
    refine ⟨Finset.analyticAt_fun_sum _ (fun p _ => hR p),?_⟩
    rw [allWordLabelledJet_sum _ x m v R (fun p _ => hR p)]
    apply Finset.sum_congr rfl
    intro p _
    rw [allWordLabelledJet_mul x m v
      (fun t => PowerSeries.coeff p.1 (f t)) (fun t => PowerSeries.coeff p.2 ((f t)^k))
      (hf p.1) (ih p.2).1,(ih p.2).2]
    simp only [J,PowerSeries.coeff_mk]

/-- The original formal connected coefficients commute with the labelled
jet, so their activity sum can be evaluated in the full source algebra. -/
theorem allWordLabelledJet_connectedCoeff
    (x : X) (m : ℕ) (v : Fin m → X) (f : X → PowerSeries B)
    (hf : ∀ n, AnalyticAt ℂ (fun t => PowerSeries.coeff n (f t)) x) (n : ℕ) :
    let J := PowerSeries.mk (fun n =>
      allWordLabelledJet x m v (fun t => PowerSeries.coeff n (f t)))
    allWordLabelledJet x m v (fun t => firstSourceOrdinaryLogCoefficient (f t) n) =
      firstSourceOrdinaryLogCoefficient J n := by
  classical
  intro J
  let R (t : X) := f t - 1
  have hR (k : ℕ) : AnalyticAt ℂ (fun t => PowerSeries.coeff k (R t)) x := by
    simp only [R,map_sub]
    exact (hf k).sub analyticAt_const
  let Q := PowerSeries.mk (fun n =>
    allWordLabelledJet x m v (fun t => PowerSeries.coeff n (R t)))
  have hQ : Q = J-1 := by
    apply PowerSeries.ext
    intro k
    simp only [Q,J,R,PowerSeries.coeff_mk,map_sub,PowerSeries.coeff_one]
    split_ifs
    · rw [show (fun t => PowerSeries.coeff k (f t) - 1) =
          (fun t => PowerSeries.coeff k (f t) + (-1 : ℂ) • (1 : B)) from by
          funext t
          rw [neg_one_smul,sub_eq_add_neg],
        allWordLabelledJet_add x m v (fun t => PowerSeries.coeff k (f t))
          (fun _ => (-1 : ℂ) • (1 : B)) (hf k) analyticAt_const,
        allWordLabelledJet_smul _ x m v (fun _ => 1) analyticAt_const,
        allWordLabelledJet_one,neg_one_smul,sub_eq_add_neg]
    · simp only [sub_zero]
  let c (r : ℕ) := (((-1 : ℂ)^(r-1))/(r : ℂ))
  let term (r : ℕ) (t : X) := c r • PowerSeries.coeff n ((R t)^r)
  have ht (r : ℕ) : AnalyticAt ℂ (term r) x :=
    (allWordLabelledJet_pow_activityCoeff x m v R hR r n).1.const_smul (c := c r)
  change allWordLabelledJet x m v
    (fun t => ∑ r ∈ (Finset.range (n+1)).erase 0, term r t) =
      ∑ r ∈ (Finset.range (n+1)).erase 0, c r • PowerSeries.coeff n ((J-1)^r)
  rw [allWordLabelledJet_sum _ x m v term (fun r _ => ht r)]
  apply Finset.sum_congr rfl
  intro r _
  have hr := allWordLabelledJet_pow_activityCoeff x m v R hR r n
  rw [allWordLabelledJet_smul _ x m v _ hr.1,hr.2,← hQ]

private theorem allWordLabelledJet_sub (x : X) (m : ℕ) (v : Fin m → X)
    (f g : X → B) (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    allWordLabelledJet x m v (fun t => f t - g t) =
      allWordLabelledJet x m v f - allWordLabelledJet x m v g := by
  have he : (fun t => f t - g t) = fun t => f t + (-1 : ℂ) • g t := by
    funext t
    rw [neg_one_smul,sub_eq_add_neg]
  rw [he,allWordLabelledJet_add x m v f (fun t => (-1 : ℂ) • g t) hf
    (hg.const_smul (c := (-1 : ℂ))),
    allWordLabelledJet_smul (-1) x m v g hg,neg_one_smul,sub_eq_add_neg]

/-- Gaussian moment evaluation commutes with every labelled activity
coefficient before summing over connected orders. -/
theorem allWordLabelledJet_momentCoeff
    {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]
    (L : B →L[ℂ] D) (x : X) (m : ℕ) (v : Fin m → X) (f : X → B)
    (hf : AnalyticAt ℂ f x) (n : ℕ) :
    allWordLabelledJet x m v (fun t =>
      PowerSeries.coeff n (firstSourceExternalMomentSeries L.toLinearMap (f t))) =
      PowerSeries.coeff n
        (firstSourceExternalMomentSeries (allWordLabelledJetContinuousMap L m).toLinearMap
          (allWordLabelledJet x m v f)) := by
  let g (t : X) := f t^n
  have hg : AnalyticAt ℂ g x := hf.pow n
  have hLg : AnalyticAt ℂ (L ∘ g) x := (L.analyticAt _).comp hg
  simp only [firstSourceExternalMomentSeries,PowerSeries.coeff_mk]
  change allWordLabelledJet x m v (fun t => (n.factorial : ℂ)⁻¹ • (L ∘ g) t) = _
  rw [allWordLabelledJet_smul _ x m v (L ∘ g) hLg,allWordLabelledJet_map L x m v g hg]
  rw [show g = (fun t => f t^n) from rfl, allWordLabelledJet_pow x m v f hf] <;> rfl

/-- Once the original connected coefficients have absolute activity mass
on the labelled subwords, the finite Gaussian moment factors into the
scalar augmentation and the exponential of the same signed connected
sum. The source order is arbitrary and the activity is evaluated at one. -/
theorem allWordLabelledActivity_moment_factor
    {D : Type*} [NormedRing D] [NormOneClass D] [NormedAlgebra ℂ D] [CompleteSpace D]
    (E : B →L[ℂ] D) (hE : E 1 = 1) (π : D →ₐ[ℂ] D) (hπ : Continuous π)
    (hcentral : ∀ a b, Commute (π a) b)
    (x : X) (m : ℕ) (v : Fin m → X) (f : X → B) (hf : AnalyticAt ℂ f x)
    (N : ℕ) (hN : ∀ t, f t^N = 0) (Z : AllWordLabelledJet D m) :
    let log (t : X) := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries E.toLinearMap (f t))
    let a (r : ℕ) := allWordLabelledJet x m v (fun t => log t (r+1) - π (log t (r+1)))
    let Y := allWordLabelledJet x m v (fun t => E (NormedSpace.exp (f t)))
    Summable (fun r => ‖a r‖) → HasSum a Z →
      Y = allWordLabelledJetAlgebraMap π m Y * NormedSpace.exp Z := by
  intro log a Y hAbs hSum
  let E' := allWordLabelledJetContinuousMap E m
  let X' := allWordLabelledJet x m v f
  let π' := allWordLabelledJetAlgebraMap π m
  let M (t : X) := firstSourceExternalMomentSeries E.toLinearMap (f t)
  let L := firstSourceOrdinaryLogSeries (firstSourceExternalMomentSeries E'.toLinearMap X')
  let P := L - PowerSeries.map π'.toRingHom L
  have hM (k : ℕ) : AnalyticAt ℂ (fun t => PowerSeries.coeff k (M t)) x := by
    simp only [M, firstSourceExternalMomentSeries,PowerSeries.coeff_mk,ContinuousLinearMap.coe_coe]
    exact ((E.analyticAt _).comp (hf.pow k)).const_smul (c := (k.factorial : ℂ)⁻¹)
  have hSeries : PowerSeries.mk (fun n => allWordLabelledJet x m v (fun t => PowerSeries.coeff n (M t))) =
      firstSourceExternalMomentSeries E'.toLinearMap X' := by
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_mk]
    exact allWordLabelledJet_momentCoeff E x m v f hf k
  have hLog (k : ℕ) : allWordLabelledJet x m v (fun t => log t k) = PowerSeries.coeff k L := by
    have h := allWordLabelledJet_connectedCoeff x m v M hM k
    dsimp only at h
    rw [hSeries] at h
    simpa only [L,firstSourceOrdinaryLogSeries,PowerSeries.coeff_mk] using h
  have hP (r : ℕ) : a r = PowerSeries.coeff (r+1) P := by
    let p (t : X) := log t (r+1)
    have hp : AnalyticAt ℂ p x := vacuumPlanarSpatial_logOrder_analyticAt E hf (r+1)
    have hπp : AnalyticAt ℂ (π ∘ p) x :=
      ((⟨π.toLinearMap,hπ⟩ : D →L[ℂ] D).analyticAt _).comp hp
    change allWordLabelledJet x m v (fun t => p t - (π ∘ p) t) = _
    rw [allWordLabelledJet_sub x m v p (π ∘ p) hp hπp,
      allWordLabelledJet_mapAlgebra π hπ x m v p hp]
    change allWordLabelledJet x m v (fun t => log t (r+1)) -
      π' (allWordLabelledJet x m v (fun t => log t (r+1))) = _
    simp only [hLog,P,map_sub,PowerSeries.coeff_map] <;> rfl
  have hzero : PowerSeries.coeff 0 P = 0 := by
    have h : PowerSeries.coeff 0 L = 0 := firstSourceOrdinaryLogSeries_zero _
    simp only [P,map_sub,PowerSeries.coeff_map,h,map_zero,sub_zero]
  have hS : HasSum (fun n => PowerSeries.coeff n P) Z := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one,Finset.sum_singleton,hzero,sub_zero]
    exact hSum.congr_fun (fun n => (hP n).symm)
  have hAbs' : Summable (fun n => ‖PowerSeries.coeff n P‖) :=
    (summable_nat_add_iff 1).mp (hAbs.congr fun n => congrArg norm (hP n))
  have hF := vacuumPlanarSpatial_functional_centered_eval_of_summable E'
    (allWordLabelledJetContinuousMap_one E hE m) X' π'
    (allWordLabelledJetAlgebraMap_central π hcentral m)
    (allWordLabelledJetAlgebraMap_continuous π hπ m) hAbs'
  change π' (E' (NormedSpace.exp X')) * NormedSpace.exp (∑' n, PowerSeries.coeff n P) =
    E' (NormedSpace.exp X') at hF
  have hY : Y = E' (NormedSpace.exp X') :=
    (allWordLabelledJet_map E x m v (fun t => NormedSpace.exp (f t))
      ((NormedSpace.exp_analytic (𝕂 := ℂ) (f x)).comp hf)).trans
        (congrArg E' (allWordLabelledJet_exp_of_pow_eq_zero x m v f hf N hN))
  rw [hY,← hS.tsum_eq]
  exact hF.symm

end TiltedIsing.Impl.RG.Packet3

