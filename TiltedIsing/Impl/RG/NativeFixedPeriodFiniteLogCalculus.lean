-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
public import TiltedIsing.Impl.RG.ReferenceUVLabeledLog
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusTerminalMoments
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

/-! # Finite calculus for centered mixed logarithms -/

@[expose] public section

open Classical PowerSeries MvPowerSeries
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

/-- The directional derivative of a centered complex logarithm is the
logarithmic derivative on the slit-plane neighborhood. -/
theorem packet9_logOnePlus_fderiv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (h : X → ℂ) {x : X} (hh : DifferentiableAt ℂ h x)
    (hx : 1 + h x ∈ Complex.slitPlane) (v : X) :
    fderiv ℂ (fun y => Complex.log (1 + h y)) x v =
      (1 + h x)⁻¹ * fderiv ℂ h x v := by
  have hsum : HasFDerivAt (fun y => 1 + h y) (fderiv ℂ h x) x := by
    simpa using hh.hasFDerivAt.const_add 1
  have hlog := hsum.clog hx
  rw [hlog.fderiv]
  simp [smul_eq_mul]

private theorem packet9_allocatedDirections_nil_of_ne
    {X : Type*} {ι : Type*} [DecidableEq ι]
    {n : ℕ} (owner : Fin n → ι) (v : Fin n → X) (i : ι)
    (hi : ∀ k, owner k ≠ i) :
    sourceAllocatedDirections owner v i = [] := by
  unfold sourceAllocatedDirections
  rw [List.filterMap_eq_nil_iff]
  intro p hp
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
  simp [hi k]

/-- Fewer than `m` directions cannot make every factor of a centered
`m`-fold product contribute to its value at the origin. -/
theorem packet9_centeredPower_product_iteratedFDeriv_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (n : ℕ) (h : X → ℂ) (g : X → ℂ)
    (hh : AnalyticAt ℂ h 0) (hg : AnalyticAt ℂ g 0)
    (h0 : h 0 = 0) (v : Fin n → X) :
    iteratedFDeriv ℂ n (fun x => g x * h x ^ (n + 1)) 0 v = 0 := by
  classical
  let f : Fin (n + 2) → X → ℂ := Fin.cases g (fun _ => h)
  have hf (i : Fin (n + 2)) : AnalyticAt ℂ (f i) 0 := by
    cases i using Fin.cases with
    | zero => exact hg
    | succ i => exact hh
  have hprod : (fun x => g x * h x ^ (n + 1)) = fun x => ∏ i, f i x := by
    funext x
    simp [f, Fin.prod_univ_succ]
  rw [hprod, iteratedFDeriv_prod_eq_sourceAllocations f (x := 0) hf n v]
  apply Finset.sum_eq_zero
  intro owner _
  have hnotHit : ¬ ∀ j : Fin (n + 1), ∃ k : Fin n, owner k = Fin.succ j := by
    intro hHit
    let pick : Fin (n + 1) → Fin n := fun j => Classical.choose (hHit j)
    have hpick (j : Fin (n + 1)) : owner (pick j) = Fin.succ j :=
      Classical.choose_spec (hHit j)
    have hinj : Function.Injective pick := by
      intro i j hij
      have heq := congrArg owner hij
      rw [hpick i, hpick j] at heq
      apply Fin.ext
      simpa using congrArg Fin.val heq
    have hcard := Fintype.card_le_of_injective pick hinj
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨j, hj⟩ := not_forall.mp hnotHit
  have hj' : ∀ k : Fin n, owner k ≠ Fin.succ j := by
    intro k hk
    exact hj ⟨k, hk⟩
  have hnil : sourceAllocatedDirections owner v (Fin.succ j) = [] :=
    packet9_allocatedDirections_nil_of_ne owner v (Fin.succ j) hj'
  have hz : sourceDirectionalDerivative
      (sourceAllocatedDirections owner v (Fin.succ j)) (f (Fin.succ j)) 0 = 0 := by
    rw [hnil]
    simp [sourceDirectionalDerivative, f, h0]
  exact Finset.prod_eq_zero (Finset.mem_univ (Fin.succ j)) hz

/-- A centered power contributes only when every factor receives a source
label. The surviving terms are exactly the surjective allocations. -/
theorem packet9_centeredPower_iteratedFDeriv_eq_surjectiveAllocations
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (n r : ℕ) (h : X → ℂ) (hh : AnalyticAt ℂ h 0)
    (h0 : h 0 = 0) (hr : 0 < r) (v : Fin n → X) :
    iteratedFDeriv ℂ n (fun x => h x ^ r) 0 v =
      ∑ owner : Fin n → Fin r,
        if Function.Surjective owner then
          ∏ i, sourceDirectionalDerivative (sourceAllocatedDirections owner v i) h 0
        else 0 := by
  classical
  let f : Fin r → X → ℂ := fun _ => h
  have hprod : (fun x => h x ^ r) = fun x => ∏ i, f i x := by
    funext x
    simp [f, Fin.prod_univ_succ]
  rw [hprod, iteratedFDeriv_prod_eq_sourceAllocations f (x := 0)
    (fun _ => hh) n v]
  have hfiltered := sourceAllocation_product_sum_eq_filtered
    (X := X) (marked := (Finset.univ : Finset (Fin r))) f
    (hMarked := by intro i hi; simpa [f] using h0)
    (hUnmarked := by intro i hi; simp at hi) v
  rw [hfiltered]
  simp only [Finset.sum_filter, Finset.mem_univ, true_and]
  apply Finset.sum_congr rfl
  intro owner _
  congr 1
  simp [Function.Surjective]

/-- The mixed logarithmic derivative is unchanged when its local logarithm
is replaced by the degree-`n` Taylor polynomial: the analytic remainder has
an `n + 1`-fold centered factor and hence vanishes by label allocation. -/
theorem packet9_logTaylorRemainder_iteratedFDeriv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (n : ℕ) (h : X → ℂ) (q : X → ℂ) (c : ℕ → ℂ)
    (hh : AnalyticAt ℂ h 0) (hq : AnalyticAt ℂ q 0)
    (h0 : h 0 = 0) (hn : 0 < n)
    (hTaylor : (fun x => Complex.log (1 + h x)) =ᶠ[𝓝 0]
      fun x => (∑ r ∈ (Finset.range (n + 1)).erase 0, c r * h x ^ r) +
        q x * h x ^ (n + 1))
    (v : Fin n → X) :
    iteratedFDeriv ℂ n (fun x => Complex.log (1 + h x)) 0 v =
      ∑ r ∈ (Finset.range (n + 1)).erase 0,
        c r * iteratedFDeriv ℂ n (fun x => h x ^ r) 0 v := by
  classical
  let T : X → ℂ := fun x =>
    ∑ r ∈ (Finset.range (n + 1)).erase 0, c r * h x ^ r
  let R : X → ℂ := fun x => q x * h x ^ (n + 1)
  have hEq : (fun x => Complex.log (1 + h x)) =ᶠ[𝓝 0] T + R := by
    filter_upwards [hTaylor] with x hx
    simpa [T, R] using hx
  have hT : ContDiffAt ℂ n T 0 := by
    apply ContDiffAt.sum
    intro r hr
    exact (analyticAt_const.mul (hh.pow r)).contDiffAt
  have hR : ContDiffAt ℂ n R 0 := by
    exact (hq.mul (hh.pow (n + 1))).contDiffAt
  have hSum : iteratedFDeriv ℂ n T 0 =
      ∑ r ∈ (Finset.range (n + 1)).erase 0,
        iteratedFDeriv ℂ n (fun x => c r * h x ^ r) 0 := by
    dsimp [T]
    exact iteratedFDeriv_fun_sum_apply (fun r hr =>
      (analyticAt_const.mul (hh.pow r)).contDiffAt)
  have hRzero : iteratedFDeriv ℂ n R 0 v = 0 := by
    change iteratedFDeriv ℂ n (fun x => q x * h x ^ (n + 1)) 0 v = 0
    exact packet9_centeredPower_product_iteratedFDeriv_zero n h q hh hq h0 v
  have hIter := hEq.iteratedFDeriv ℂ n
  have hIterAt : iteratedFDeriv ℂ n (fun x => Complex.log (1 + h x)) 0 =
      iteratedFDeriv ℂ n (T + R) 0 := hIter.eq_of_nhds
  have hlog := congrArg (fun f => f v) hIterAt
  rw [hlog, iteratedFDeriv_add_apply hT hR, hSum]
  simp only [add_apply, hRzero, add_zero]
  rw [ContinuousMultilinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro r hr
  have hpow : ContDiffAt ℂ n (fun x : X => h x ^ r) 0 :=
    (hh.pow r).contDiffAt
  rw [show (fun x : X => c r * h x ^ r) =
      c r • (fun x => h x ^ r) by
        funext x
        simp [smul_eq_mul], iteratedFDeriv_const_smul_apply hpow]
  simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul]

/-- The degree-`n` mixed logarithmic derivative is a sum over surjective
allocations of its labeled directions to the logarithm's factors. -/
theorem packet9_logTaylorRemainder_surjectiveAllocations
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (n : ℕ) (h : X → ℂ) (q : X → ℂ) (c : ℕ → ℂ)
    (hh : AnalyticAt ℂ h 0) (hq : AnalyticAt ℂ q 0)
    (h0 : h 0 = 0) (hn : 0 < n)
    (hTaylor : (fun x => Complex.log (1 + h x)) =ᶠ[𝓝 0]
      fun x => (∑ r ∈ (Finset.range (n + 1)).erase 0, c r * h x ^ r) +
        q x * h x ^ (n + 1))
    (v : Fin n → X) :
    iteratedFDeriv ℂ n (fun x => Complex.log (1 + h x)) 0 v =
      ∑ r ∈ (Finset.range (n + 1)).erase 0, c r *
        ∑ owner : Fin n → Fin r, if Function.Surjective owner then
          ∏ i, sourceDirectionalDerivative (sourceAllocatedDirections owner v i) h 0
        else 0 := by
  rw [packet9_logTaylorRemainder_iteratedFDeriv n h q c hh hq h0 hn hTaylor v]
  apply Finset.sum_congr rfl
  intro r hr
  have hrpos : 0 < r := Nat.pos_of_ne_zero (Finset.mem_erase.mp hr).1
  rw [packet9_centeredPower_iteratedFDeriv_eq_surjectiveAllocations
    n r h hh h0 hrpos v]

/-- The finite mixed logarithm is the terminal labeled cumulant when each
block derivative of the centered partition increment is its normalized
finite source moment. The block-readout premise is the only model-specific
input; the logarithm and allocation bookkeeping are proved here. -/
theorem packet9_finiteMixedLog_eq_terminalCoefficient_of_blockReadout
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (m : ℕ) (hm : 0 < m) (h : X → ℂ) (q : X → ℂ)
    (M : Finset (Fin m) → ℂ) (Z : ℂ) (hZ : Z ≠ 0)
    (hh : AnalyticAt ℂ h 0) (hq : AnalyticAt ℂ q 0)
    (h0 : h 0 = 0)
    (hTaylor : (fun x => Complex.log (1 + h x)) =ᶠ[𝓝 0]
      fun x => (∑ r ∈ (Finset.range (m + 1)).erase 0,
          (((-1 : ℂ) ^ (r - 1)) / (r : ℂ)) * h x ^ r) + q x * h x ^ (m + 1))
    (v : Fin m → X)
    (hBlockRaw : ∀ r : ℕ, r ≤ m → ∀ owner : Fin m → Fin r,
      Function.Surjective owner →
        Z ^ r * ∏ j, sourceDirectionalDerivative
              (sourceAllocatedDirections owner v j) h 0 =
          ∏ j, M ((Finset.univ : Finset (Fin m)).filter fun i => owner i = j)) :
    iteratedFDeriv ℂ m (fun x => Complex.log (1 + h x)) 0 v =
      referenceTorus_terminalCoefficient M Z := by
  classical
  let c : ℕ → ℂ := fun r => (((-1 : ℂ) ^ (r - 1)) / (r : ℂ))
  have hTaylor' : (fun x => Complex.log (1 + h x)) =ᶠ[𝓝 0]
      fun x => (∑ r ∈ (Finset.range (m + 1)).erase 0, c r * h x ^ r) +
        q x * h x ^ (m + 1) := by
    simpa only [c] using hTaylor
  have hAlloc := packet9_logTaylorRemainder_surjectiveAllocations
    m h q c hh hq h0 hm hTaylor' v
  unfold referenceTorus_terminalCoefficient
  rw [referenceUV_labeledLog_coeff]
  rw [Fintype.card_fin]
  apply hAlloc.trans
  apply Finset.sum_congr rfl
  intro r hr
  have hrle : r ≤ m := by
    have := Finset.mem_range.mp (Finset.mem_erase.mp hr).2
    omega
  congr 1
  refine Finset.sum_bij (fun owner _ => owner) ?_ ?_ ?_ ?_
  · intro owner ho
    simp
  · intro owner ho owner' ho' he
    exact he
  · intro owner ho
    exact ⟨owner, by simp, rfl⟩
  · intro owner ho
    by_cases hsurj : Function.Surjective owner
    · have hRaw := hBlockRaw r hrle owner hsurj
      have hQuot : ∏ j, sourceDirectionalDerivative
            (sourceAllocatedDirections owner v j) h 0 =
          (∏ j, M ((Finset.univ : Finset (Fin m)).filter fun i => owner i = j)) / Z ^ r := by
        apply (eq_div_iff (pow_ne_zero r hZ)).2
        calc
          (∏ j, sourceDirectionalDerivative
              (sourceAllocatedDirections owner v j) h 0) * Z ^ r =
            Z ^ r * ∏ j, sourceDirectionalDerivative
              (sourceAllocatedDirections owner v j) h 0 := by ring
          _ = ∏ j, M ((Finset.univ : Finset (Fin m)).filter fun i => owner i = j) := hRaw
      have hProd :
          (∏ j, M ((Finset.univ : Finset (Fin m)).filter fun i => owner i = j)) / Z ^ r =
            ∏ j, M ((Finset.univ : Finset (Fin m)).filter fun i => owner i = j) / Z := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      simp [hsurj, hQuot.trans hProd]
    · simp [hsurj]

end TiltedIsing.Impl.RG.Weak51
