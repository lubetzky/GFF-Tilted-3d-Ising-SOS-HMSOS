-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.FiniteWindowRowwiseReadout
import Mathlib.Tactic

@[expose] public section

open scoped SchwartzMap
open TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private noncomputable def modeAmplitudeAllLinearMap {m : ℕ} {ι : Type*}
    (a : Fin m → ι → ℂ) : (Fin m → ℂ) →L[ℂ] (Fin m → ι → ℂ) :=
  { toLinearMap :=
      { toFun := fun t i e => t i * a i e
        map_add' := by
          intro x y
          ext i e
          simp [add_mul]
        map_smul' := by
          intro c x
          ext i e
          simp [smul_eq_mul, mul_assoc] }
    cont := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro e
      fun_prop }

private noncomputable def modeAmplitudeOneLinearMap {m : ℕ} {ι : Type*}
    [DecidableEq ι] (a : Fin m → ι → ℂ) (r : Fin m → ι) :
    (Fin m → ℂ) →L[ℂ] (Fin m → ι → ℂ) :=
  { toLinearMap :=
      { toFun := fun t i e => if e = r i then t i * a i e else 0
        map_add' := by
          intro x y
          ext i e
          by_cases h : e = r i <;> simp [h, add_mul]
        map_smul' := by
          intro c x
          ext i e
          by_cases h : e = r i <;> simp [h, smul_eq_mul, mul_assoc] }
    cont := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro e
      by_cases h : e = r i
      · have hcont : Continuous (fun t : Fin m → ℂ => t i * a i e) :=
          (continuous_apply i).mul continuous_const
        simpa only [if_pos h] using hcont
      · have hcont : Continuous (fun _ : Fin m → ℂ => (0 : ℂ)) := continuous_const
        simpa only [if_neg h] using hcont }

/-- At an analytic finite mode source, the full mixed derivative expands as the finite sum of the
labelled one-mode choices. Analyticity at the zero source is the local joint regularity needed for
the logarithmic finite-window readout; the sum is the multilinear expansion of its derivative. -/
theorem gmt20MixedDerivative_modeAmplitude_sum
    {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (Fin m → ι → ℂ) → ℂ) (a : Fin m → ι → ℂ)
    (hf : AnalyticAt ℂ f 0) :
    gmt20MixedDerivative (fun t => f (fun i e => t i * a i e)) =
      ∑ r : Fin m → ι, gmt20MixedDerivative (fun t =>
        f (fun i e => if e = r i then t i * a i e else 0)) := by
  classical
  obtain ⟨R, hR, hAnalytic⟩ := hf.exists_ball_analyticOnNhd
  let U : Set (Fin m → ι → ℂ) := Metric.ball 0 R
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hUdiff : UniqueDiffOn ℂ U := hUopen.uniqueDiffOn
  have hfU : ContDiffOn ℂ m f U := by
    exact hAnalytic.contDiffOn hUdiff
  let A := modeAmplitudeAllLinearMap a
  let B (r : Fin m → ι) := modeAmplitudeOneLinearMap a r
  let T := iteratedFDeriv ℂ m f 0
  let v (i : Fin m) : Fin m → ι → ℂ := fun k e => if k = i then a i e else 0
  let vOne (i : Fin m) (e : ι) : Fin m → ι → ℂ :=
    fun k e' => if k = i ∧ e' = e then a i e else 0
  have hvsum (i : Fin m) : v i = ∑ e, vOne i e := by
    ext k e'
    by_cases hki : k = i
    · subst k
      simp [v, vOne]
    · simp [v, vOne, hki]
  have hderiv (L : (Fin m → ℂ) →L[ℂ] (Fin m → ι → ℂ)) (hL0 : L 0 = 0) :
      gmt20MixedDerivative (fun t => f (L t)) = T (fun i => L (Pi.single i (1 : ℂ))) := by
    let V : Set (Fin m → ℂ) := L ⁻¹' U
    have hVopen : IsOpen V := hUopen.preimage L.continuous
    have hVdiff : UniqueDiffOn ℂ V := hVopen.uniqueDiffOn
    have hVzero : (0 : Fin m → ℂ) ∈ V := by
      simp [V, U, hL0, hR]
    have hfL : ContDiffAt ℂ m (fun t => f (L t)) 0 := by
      have hf' : ContDiffAt ℂ m f (L 0) := by rw [hL0]; exact hf.contDiffAt
      change ContDiffAt ℂ m (f ∘ (L : (Fin m → ℂ) → (Fin m → ι → ℂ))) 0
      exact hf'.comp 0 L.contDiff.contDiffAt
    rw [gmt20MixedDerivative, ← iteratedFDerivWithin_eq_iteratedFDeriv hVdiff hfL hVzero]
    change (iteratedFDerivWithin ℂ m (f ∘ (L : (Fin m → ℂ) → (Fin m → ι → ℂ))) V 0)
        (fun i => Pi.single i (1 : ℂ)) = _
    rw [ContinuousLinearMap.iteratedFDerivWithin_comp_right L hfU hUdiff hVdiff
      (by simp [U, hL0, hR]) le_rfl]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rw [hL0]
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hUdiff hf.contDiffAt (by simp [U, hR])]
  have hA0 : A 0 = 0 := by
    ext i e
    simp [A, modeAmplitudeAllLinearMap]
  have hB0 (r : Fin m → ι) : B r 0 = 0 := by
    ext i e
    simp [B, modeAmplitudeOneLinearMap]
  have hAderiv : gmt20MixedDerivative (fun t => f (A t)) = T (fun i => v i) := by
    rw [hderiv A hA0]
    congr 1
    funext i
    ext k e
    by_cases h : k = i <;> simp [A, v, modeAmplitudeAllLinearMap, h]
  have hBderiv (r : Fin m → ι) :
      gmt20MixedDerivative (fun t => f (B r t)) = T (fun i => vOne i (r i)) := by
    rw [hderiv (B r) (hB0 r)]
    congr 1
    funext i
    ext k e
    by_cases hki : k = i
    · subst k
      by_cases he : e = r i <;>
        simp [B, vOne, modeAmplitudeOneLinearMap, he, eq_comm]
    · simp [B, vOne, modeAmplitudeOneLinearMap, hki]
  have hExpand : T (fun i => v i) = ∑ r : Fin m → ι, T (fun i => vOne i (r i)) := by
    rw [show (fun i => v i) = fun i => ∑ e, vOne i e by funext i; exact hvsum i]
    exact T.map_sum (fun i e => vOne i e)
  calc
    gmt20MixedDerivative (fun t => f (fun i e => t i * a i e)) = T (fun i => v i) := by
      simpa [A, modeAmplitudeAllLinearMap] using hAderiv
    _ = ∑ r : Fin m → ι, T (fun i => vOne i (r i)) := hExpand
    _ = ∑ r : Fin m → ι, gmt20MixedDerivative (fun t => f (B r t)) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [hBderiv r]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

end
