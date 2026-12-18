-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledSubword
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledActivity
import Mathlib.Tactic

/-! # Assemble source activity sums from every selected subword -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- A Taylor-normalized subword table determines the full jet after
restoring the factorial of each subword separately. -/
theorem allWordLabelledJet_eq_table_of_taylor
    {X B : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    (x : X) (m : ℕ) (v : Fin m → X) (f : X → B) (hf : AnalyticAt ℂ f x)
    (a : (Fin m → Bool) → B)
    (h : ∀ mask, (let k := allWordSubwordLength m mask
      (k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k f x (allWordSubword m mask v)) = a mask) :
    allWordLabelledJet x m v f = allWordLabelledTable m
      (fun mask => ((allWordSubwordLength m mask).factorial : ℂ) • a mask) := by
  apply allWordLabelledJet_ext m
  intro mask
  rw [allWordLabelledJet_coeff_eq_iteratedFDeriv x m v mask f hf,allWordLabelledTable_coeff,← h mask]
  rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero _),one_smul]

/-- Taylor-normalized subword sums assemble into a single signed sum
in the labelled coefficient algebra at every word length. -/
theorem allWordLabelledJet_hasSum_of_taylor_hasSum
    {I X B : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (x : X) (m : ℕ) (v : Fin m → X) (f : I → X → B) (hf : ∀ i, AnalyticAt ℂ (f i) x)
    (a : (Fin m → Bool) → B)
    (h : ∀ mask, let k := allWordSubwordLength m mask
      HasSum (fun i => (k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k (f i) x (allWordSubword m mask v))
        (a mask)) :
    HasSum (fun i => allWordLabelledJet x m v (f i)) (allWordLabelledTable m
      (fun mask => ((allWordSubwordLength m mask).factorial : ℂ) • a mask)) := by
  apply allWordLabelledJet_hasSum_of_coeff m
  intro mask
  simp only [allWordLabelledJet_coeff_eq_iteratedFDeriv x m v mask _ (hf _),allWordLabelledTable_coeff]
  let k := allWordSubwordLength m mask
  have h' := (h mask).const_smul ((allWordSubwordLength m mask).factorial : ℂ)
  have hk : (((allWordSubwordLength m mask).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simpa only [smul_smul,mul_inv_cancel₀ hk,one_smul] using h'

/-- One activity coefficient can carry the constant compensator. It is
present only in the empty subword at connected order zero. -/
theorem allWordLabelledJet_hasSum_sub_compensator_of_taylor_hasSum
    {X B : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (x : X) (m : ℕ) (v : Fin m → X) (f : ℕ → X → B)
    (hf : ∀ i, AnalyticAt ℂ (f i) x) (g : X → B) (hg : AnalyticAt ℂ g x) (J : B)
    (h : ∀ mask, let k := allWordSubwordLength m mask
      HasSum (fun i => (k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k (f i) x (allWordSubword m mask v) +
        if k = 0 ∧ i = 0 then J else 0)
          ((k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k g x (allWordSubword m mask v))) :
    HasSum (fun i => allWordLabelledJet x m v (f i))
      (allWordLabelledJet x m v g - allWordLabelledJet x m v (fun _ : X => J)) := by
  let f' (i : ℕ) (t : X) := f i t + if i = 0 then J else 0
  have ha (i : ℕ) : AnalyticAt ℂ (f' i) x := (hf i).add analyticAt_const
  let a (mask : Fin m → Bool) :=
    let k := allWordSubwordLength m mask
    (k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k g x (allWordSubword m mask v)
  have hs (mask : Fin m → Bool) :
      let k := allWordSubwordLength m mask
      HasSum (fun i => (k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k (f' i) x (allWordSubword m mask v))
        (a mask) := by
    let k := allWordSubwordLength m mask
    have he (i : ℕ) :
        (k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k (f' i) x (allWordSubword m mask v) =
          (k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k (f i) x (allWordSubword m mask v) +
          if k = 0 ∧ i = 0 then J else 0 := by
      rw [show f' i = f i + (fun _ => if i = 0 then J else 0) from rfl,
        iteratedFDeriv_add_apply (hf i).contDiffAt (analyticAt_const.contDiffAt),
        ContinuousMultilinearMap.add_apply,smul_add]
      congr 1
      have hc (j : ℕ) (u : Fin j → X) (C : B) :
          (j.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ j (fun _ : X => C) x u =
            if j = 0 then C else 0 := by
        cases j with
        | zero => simp
        | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
      rw [hc]
      by_cases hk : k = 0
      · simp only [hk,true_and,ite_true]
      · simp only [hk,false_and,ite_false]
    exact (h mask).congr_fun he
  have h' := allWordLabelledJet_hasSum_of_taylor_hasSum x m v f' ha a hs
  rw [← allWordLabelledJet_eq_table_of_taylor x m v g hg a (fun _ => rfl)] at h'
  let j := allWordLabelledJet x m v (fun _ : X => J)
  have hJ : HasSum (fun i : ℕ => if i = 0 then j else 0) j := hasSum_ite_eq 0 j
  refine (h'.sub hJ).congr_fun (fun i => ?_)
  rw [show f' i = (fun t => f i t + if i = 0 then J else 0) from rfl,
    allWordLabelledJet_add x m v _ _ (hf i) analyticAt_const]
  by_cases hi : i = 0
  · simp only [hi,ite_true,j,add_sub_cancel_right]
  · simp only [hi,ite_false,allWordLabelledJet_zero,add_zero,sub_zero]

end TiltedIsing.Impl.RG.Packet3

