-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledPolynomial
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledLogCongr
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledActivity
import TiltedIsing.Impl.RG.FirstSourcesAnalyticResummation
public import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

/-! # Evaluation of the scalar activity on independent labelled amplitudes -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Topology RightActions

private theorem allWordLabelledScalar_mul_comm (m : ℕ) (a b : AllWordLabelledJet ℂ m) :
    a*b = b*a := by
  induction m with
  | zero =>
    let a' : ℂ := a
    let b' : ℂ := b
    change a'*b' = b'*a'
    exact mul_comm a' b'
  | succ m ih =>
    apply TrivSqZeroExt.ext
    · exact ih a.fst b.fst
    · change a.fst*b.snd + a.snd*b.fst = b.fst*a.snd + b.snd*a.fst
      rw [ih a.fst b.snd,ih a.snd b.fst,add_comm]

private theorem allWordLabelledScalar_exp_succ (m : ℕ)
    (z : AllWordLabelledJet ℂ (m+1)) :
    NormedSpace.exp z = (⟨NormedSpace.exp z.fst,
      NormedSpace.exp z.fst * z.snd⟩ : TrivSqZeroExt (AllWordLabelledJet ℂ m) (AllWordLabelledJet ℂ m)) := by
  letI allWordScalarRat : NormedAlgebra ℚ (AllWordLabelledJet ℂ m) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let z' : TrivSqZeroExt (AllWordLabelledJet ℂ m) (AllWordLabelledJet ℂ m) := z
  change NormedSpace.exp z' = _
  rw [TrivSqZeroExt.exp_def_of_smul_comm z' (allWordLabelledScalar_mul_comm m z'.snd z'.fst)]
  apply TrivSqZeroExt.ext <;> simp <;> rfl

private theorem allWordLabelledJet_cexp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : X) (m : ℕ) (v : Fin m → X) (f : X → ℂ) (hf : AnalyticAt ℂ f x) :
    allWordLabelledJet x m v (fun t => Complex.exp (f t)) =
      NormedSpace.exp (allWordLabelledJet x m v f) := by
  induction m generalizing f with
  | zero => exact congrFun Complex.exp_eq_exp_ℂ (f x)
  | succ m ih =>
    let u := v (Fin.last m)
    let D (t : X) := fderiv ℂ f t u
    let g (t : X) := Complex.exp (f t)
    have hD : AnalyticAt ℂ D x := ((ContinuousLinearMap.apply ℂ ℂ u).analyticAt _).comp hf.fderiv
    have he : (fun t => fderiv ℂ g t u) =ᶠ[𝓝 x] fun t => g t * D t := by
      filter_upwards [hf.eventually_analyticAt] with t ht
      exact DFunLike.congr_fun ht.differentiableAt.hasFDerivAt.cexp.fderiv u
    rw [allWordLabelledScalar_exp_succ m]
    apply TrivSqZeroExt.ext
    · exact ih (Fin.init v) f hf
    · change allWordLabelledJet x m (Fin.init v) (fun t => fderiv ℂ g t u) = _
      exact (allWordLabelledJet_congr x m (Fin.init v) _ _ he).trans
        ((allWordLabelledJet_mul x m (Fin.init v) g D hf.cexp' hD).trans
          (congrArg (fun a => a * allWordLabelledJet x m (Fin.init v) D)
            (ih (Fin.init v) f hf)))

private theorem allWordLabelledScalar_value_exp_ne_zero
    (m : ℕ) (z : AllWordLabelledJet ℂ m) :
    AllWordLabelledJet.coeff m (fun _ => false) (NormedSpace.exp z) ≠ 0 := by
  induction m with
  | zero =>
    let z' : ℂ := z
    change NormedSpace.exp z' ≠ 0
    rw [← Complex.exp_eq_exp_ℂ]
    exact Complex.exp_ne_zero z'
  | succ m ih =>
    rw [allWordLabelledScalar_exp_succ]
    exact ih z.fst

private noncomputable def allWordScalarTop :
    (k : ℕ) → AllWordLabelledJet ℂ k →L[ℂ] ℂ
  | 0 => ContinuousLinearMap.id ℂ ℂ
  | k+1 => (allWordScalarTop k).comp (ContinuousLinearMap.snd ℂ _ _)

private theorem allWordScalarTop_apply (k : ℕ) (z : AllWordLabelledJet ℂ k) :
    allWordScalarTop k z = AllWordLabelledJet.coeff k (fun _ => true) z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [allWordScalarTop]
    exact ih z.snd

/-- The scalar based logarithm is the signed sum of its actual
connected orders on every labelled coefficient. The evaluated moment
is nonzero at the origin. -/
theorem allWord_scalarActivity_basedLog_of_summable
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (F : B →L[ℂ] ℂ) (hF : F 1 = 1) (m : ℕ) (X : (Fin (m+1) → ℂ) → B)
    (hX : AnalyticAt ℂ X 0) (N : ℕ) (hN : ∀ t, X t^N = 0) :
    let v := allWordCoordinateDirection (m+1)
    let c t := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F.toLinearMap (X t))
    let J (n : ℕ) := allWordLabelledJet 0 (m+1) v (fun t => c t n)
    let Z (t : Fin (m+1) → ℂ) := F (NormedSpace.exp (X t))
    Summable (fun n : ℕ => ‖J (n+1)‖) →
    Z 0 ≠ 0 ∧ HasSum (fun n : ℕ => AllWordLabelledJet.coeff (m+1) (fun _ => true) (J (n+1)))
      (iteratedFDeriv ℂ (m+1) (fun t => Complex.log (Z t / Z 0)) 0 v) := by
  intro v c J Z hsum
  let E := allWordLabelledJetContinuousMap F (m+1)
  let P := allWordLabelledJet 0 (m+1) v X
  let M t := firstSourceExternalMomentSeries F.toLinearMap (X t)
  let C := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E.toLinearMap P)
  have hM (n : ℕ) : AnalyticAt ℂ (fun t => PowerSeries.coeff n (M t)) 0 := by
    simp only [M,firstSourceExternalMomentSeries,PowerSeries.coeff_mk,ContinuousLinearMap.coe_coe]
    exact ((F.analyticAt _).comp (hX.pow n)).const_smul (c := (n.factorial : ℂ)⁻¹)
  have hCoeff (n : ℕ) : J n = C n := by
    have h := allWordLabelledJet_connectedCoeff 0 (m+1) v M hM n
    have he : PowerSeries.mk (fun k => allWordLabelledJet 0 (m+1) v
        (fun t => PowerSeries.coeff k (M t))) = firstSourceExternalMomentSeries E.toLinearMap P := by
      apply PowerSeries.ext
      intro k
      rw [PowerSeries.coeff_mk]
      exact allWordLabelledJet_momentCoeff F 0 (m+1) v X hX k
    exact h.trans (congrArg (fun V => firstSourceOrdinaryLogCoefficient V n) he)
  have hzero : J 0 = 0 := by
    have h : (fun t => c t 0) = fun _ => 0 := by funext t; simp [c,firstSourceOrdinaryLogCoefficient]
    unfold J
    rw [h]
    exact allWordLabelledJet_zero 0 _ _
  have hJ : Summable (fun n => ‖J n‖) := (summable_nat_add_iff 1).mp hsum
  have hC := hJ.congr (fun n => congrArg norm (hCoeff n))
  have hE := allWordLabelledJetContinuousMap_one F hF (m+1)
  have hExp := firstSourceFunctional_exp_log_of_summable E hE P hC
  have hJet : allWordLabelledJet 0 (m+1) v Z = NormedSpace.exp (∑' n, J n) := by
    have he : AnalyticAt ℂ (fun t => NormedSpace.exp (X t)) 0 :=
      (NormedSpace.exp_analytic (𝕂 := ℂ) (X 0)).comp hX
    exact (allWordLabelledJet_map F 0 (m+1) v _ he).trans
      ((congrArg E (allWordLabelledJet_exp_of_pow_eq_zero 0 (m+1) v X hX N hN)).trans
        (hExp.symm.trans (congrArg NormedSpace.exp (tsum_congr fun n => (hCoeff n).symm))))
  have hZ0 : Z 0 ≠ 0 := by
    have h := congrArg (AllWordLabelledJet.coeff (m+1) (fun _ => false)) hJet
    have hval : ∀ k (v : Fin k → Fin (m+1) → ℂ),
        AllWordLabelledJet.coeff k (fun _ => false) (allWordLabelledJet 0 k v Z) = Z 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro v; exact ih (Fin.init v)
    rw [hval] at h
    exact h.trans_ne (allWordLabelledScalar_value_exp_ne_zero (m+1) _)
  let S := allWordLabelledPolynomial (m+1) (∑' n, J n)
  have hS : AnalyticAt ℂ S 0 := allWordLabelledPolynomial_analyticAt _ _ _
  let G (t : Fin (m+1) → ℂ) := Complex.exp (S t)
  have hG : AnalyticAt ℂ G 0 := hS.cexp'
  have hGJet : allWordLabelledJet 0 (m+1) v G = allWordLabelledJet 0 (m+1) v Z :=
    (allWordLabelledJet_cexp 0 (m+1) v S hS).trans
      ((congrArg NormedSpace.exp (allWordLabelledJet_polynomial (m+1) _)).trans hJet.symm)
  have hZ : AnalyticAt ℂ Z 0 := (F.analyticAt _).comp ((NormedSpace.exp_analytic (𝕂 := ℂ) (X 0)).comp hX)
  have hLog := allWord_basedLog_iteratedFDeriv_eq_of_labelledJet_eq 0 (m+1) v G Z hG hZ hZ0 hGJet
  have hCenter : (fun t => Complex.log (G t / G 0)) =ᶠ[𝓝 0] fun t => S t - S 0 := by
    have him : ContinuousAt (fun t => (S t - S 0).im) 0 :=
      Complex.continuous_im.continuousAt.comp (hS.continuousAt.sub continuousAt_const)
    have hlo : ∀ᶠ t in 𝓝 (0 : Fin (m+1) → ℂ), -Real.pi < (S t - S 0).im :=
      him.eventually (eventually_gt_nhds (by simpa using (neg_lt_zero.mpr Real.pi_pos)))
    have hhi : ∀ᶠ t in 𝓝 (0 : Fin (m+1) → ℂ), (S t - S 0).im < Real.pi :=
      him.eventually (eventually_lt_nhds (by simpa using Real.pi_pos))
    filter_upwards [hlo,hhi] with t ht ht'
    change Complex.log (Complex.exp (S t) / Complex.exp (S 0)) = S t - S 0
    rw [← Complex.exp_sub,Complex.log_exp ht ht'.le]
  have hDer :
      iteratedFDeriv ℂ (m+1) (fun t => Complex.log (G t / G 0)) 0 v =
        AllWordLabelledJet.coeff (m+1) (fun _ => true) (∑' n, J n) := by
    have he := DFunLike.congr_fun
      ((hCenter.iteratedFDeriv (𝕜 := ℂ) (m+1)).eq_of_nhds) v
    have hs := iteratedFDeriv_sub_apply (hS.contDiffAt : ContDiffAt ℂ (m+1 : ℕ) S 0)
      (analyticAt_const.contDiffAt : ContDiffAt ℂ (m+1 : ℕ) (fun _ : Fin (m+1) → ℂ => S 0) 0)
    rw [he]
    have hTop := allWordLabelledJet_top_eq_iteratedFDeriv 0 (m+1) v S hS
    rw [allWordLabelledJet_polynomial] at hTop
    exact (DFunLike.congr_fun hs v).trans (by
      simp only [ContinuousMultilinearMap.sub_apply,iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m),
        Pi.zero_apply,ContinuousMultilinearMap.zero_apply,sub_zero,← hTop])
  have hTail := hJ.of_norm.hasSum
  rw [← hasSum_nat_add_iff' 1] at hTail
  simp only [Finset.range_one,Finset.sum_singleton,hzero,sub_zero] at hTail
  have h := hTail.map (allWordScalarTop (m+1)) (allWordScalarTop (m+1)).continuous
  refine ⟨hZ0,?_⟩
  rw [← hLog,hDer]
  simpa only [Function.comp_def,allWordScalarTop_apply] using h

end TiltedIsing.Impl.RG.Packet3

