-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowShellReadout
import all TiltedIsing.Impl.RG.FiniteWindowModeSum
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open Set Metric TiltedIsing.Impl.Reference
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem markedMixedDerivative_comp_linear
    {m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : (Fin m → ℂ) →L[ℂ] X) (f : X → ℂ) (hf : AnalyticAt ℂ f 0) :
    gmt20MixedDerivative (fun t => f (L t)) =
      iteratedFDeriv ℂ m f 0 (fun i => L (Pi.single i 1)) := by
  obtain ⟨R, hR, hF⟩ := hf.exists_ball_analyticOnNhd
  let U : Set X := ball 0 R
  have hU : IsOpen U := isOpen_ball
  let V := L ⁻¹' U
  have hVo : IsOpen V := hU.preimage L.continuous
  have hV₀ : (0 : Fin m → ℂ) ∈ V := by simp [V, U, hR]
  have hc : ContDiffAt ℂ m (f ∘ L) 0 :=
    ((map_zero L).symm ▸ hf.contDiffAt).comp 0 L.contDiff.contDiffAt
  change iteratedFDeriv ℂ m (f ∘ L) 0 (fun i => Pi.single i 1) = _
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hVo.uniqueDiffOn hc hV₀]
  change iteratedFDerivWithin ℂ m (f ∘ L) V 0 (fun i => Pi.single i 1) = _
  rw [ContinuousLinearMap.iteratedFDerivWithin_comp_right L (hF.contDiffOn hU.uniqueDiffOn)
    hU.uniqueDiffOn hVo.uniqueDiffOn (by simp [U,hR]) le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hf.contDiffAt (by simp [U,hR])]

/-- The mixed derivative can be grouped by any finite family of labels at each source
slot. Taking the labels to be transfer and chirality combines all entries of one
transfer before taking the signed Fourier read. -/
theorem packet9MixedDerivative_amplitudeBlocks_sum
    {m : ℕ} {E Q : Type*} [Fintype E] [DecidableEq Q]
    (f : (Fin m → E → ℂ) → ℂ) (a : Fin m → E → ℂ)
    (label : Fin m → E → Q) (S : Fin m → Finset Q)
    (hS : ∀ i e, label i e ∉ S i → a i e = 0)
    (hf : AnalyticAt ℂ f 0) :
    gmt20MixedDerivative (fun t => f (fun i e => t i * a i e)) =
      ∑ q ∈ Fintype.piFinset S, gmt20MixedDerivative (fun t => f (fun i e =>
        t i * if label i e = q i then a i e else 0)) := by
  classical
  let D := iteratedFDeriv ℂ m f 0
  have hDeriv (L : (Fin m → ℂ) →L[ℂ] (Fin m → E → ℂ)) :
      gmt20MixedDerivative (fun t => f (L t)) = D (fun i => L (Pi.single i 1)) :=
    markedMixedDerivative_comp_linear L f hf
  let block (q : Fin m → Q) (i : Fin m) (e : E) :=
    if label i e = q i then a i e else 0
  let dir (i : Fin m) (q : Q) (j : Fin m) (e : E) :=
    if j = i then (if label i e = q then a i e else 0) else 0
  have hL (b : Fin m → E → ℂ) (i : Fin m) (j : Fin m) (e : E) :
      modeAmplitudeAllLinearMap b (Pi.single i 1) j e = if j = i then b i e else 0 := by
    by_cases h : j = i <;> simp [modeAmplitudeAllLinearMap, h]
  have hVec (i : Fin m) : modeAmplitudeAllLinearMap a (Pi.single i 1) =
      ∑ q ∈ S i, dir i q := by
    ext j e
    rw [hL]
    by_cases h : j = i
    · subst j
      simp only [dir, ite_true, Finset.sum_apply]
      rw [Finset.sum_ite_eq]
      split
      · rfl
      · exact hS _ _ ‹_›
    · simp [dir, h]
  have hBlock (q : Fin m → Q) (i : Fin m) :
      modeAmplitudeAllLinearMap (block q) (Pi.single i 1) = dir i (q i) := by
    ext j e
    rw [hL]
  change gmt20MixedDerivative (fun t => f (modeAmplitudeAllLinearMap a t)) =
    ∑ q ∈ Fintype.piFinset S, gmt20MixedDerivative (fun t => f (modeAmplitudeAllLinearMap (block q) t))
  simp_rw [hDeriv, hVec, hBlock]
  exact D.map_sum_finset dir S

/-- At a regular finite window, the actual scalar shell splits by the chirality and
transfer of each original source label. Each block retains the amplitude only on entries
with the prescribed chirality and transfer. -/
theorem packet9WindowShell_mixedDerivative_eq_transferChirality_sum
    (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (hj : j < jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    let label (e : PilotEntry w) := (decide (e.2.2 = 1), e.2.1.val - e.1.val)
    let S : Finset (Bool × (ℤ × ℤ)) := Finset.univ.image label
    gmt20MixedDerivative (shell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j) =
      ∑ q ∈ Fintype.piFinset (fun _ : Fin m => S),
        gmt20MixedDerivative (fun t => packet9PilotAmplitudeShell w g J j
          (fun i e => if label e = q i then t i else 0)) := by
  classical
  intro label S
  rw [show shell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j =
    fun t => packet9PilotAmplitudeShell w g J j (fun i _ => t i) from funext fun t => by
      rw [packet9PilotAmplitudeShell_allModes_eq_piecewise w g J j t, ite_eq_left hj]]
  have hS (i : Fin m) (e : PilotEntry w) : label e ∉ S → (1 : ℂ) = 0 :=
    fun h => (h (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩)).elim
  simpa only [mul_ite, mul_one, mul_zero] using
    packet9MixedDerivative_amplitudeBlocks_sum (packet9PilotAmplitudeShell w g J j)
      (fun _ _ => 1) (fun _ => label) (fun _ => S) hS
      (packet9PilotAmplitudeShell_analyticAt_of_regular w g J hreg j)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
