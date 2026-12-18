-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowWeightedExterior
public import TiltedIsing.Impl.RG.SelectedFiniteWindowExteriorConservation
public import TiltedIsing.Impl.RG.FourierActualContraction
import TiltedIsing.Impl.RG.FiniteWindowShellReadout

/-! # Coupled profiles and the finite signed exterior sum -/

public section

open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT20Parameters

/-- A modewise Fourier factor acts as an amplitude factor throughout the
calibrated history, including the scalar subtractions in the later shells. -/
theorem packet9PilotAmplitudeHistory_eq_of_profileSamples
    (w : Window) (g : ℝ) {m : ℕ}
    (J K : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a b : Fin m → PilotEntry w → ℂ)
    (h : ∀ i (e : PilotEntry w),
      packet9AdaptedSpatialFourierAt w.D w.L J i e.2.2 e.1.val e.2.1.val =
        a i e * packet9AdaptedSpatialFourierAt w.D w.L K i e.2.2 e.1.val e.2.1.val)
    (j : ℕ) :
    packet9PilotAmplitudeHistory w g J b j =
      packet9PilotAmplitudeHistory w g K (fun i e => b i e * a i e) j := by
  classical
  induction j with
  | zero =>
    have hTerm (i : Fin m) (e : PilotEntry w) :
        packet9Actual21ModeTerm w.D w.L w.M J i e.1 e.2.1 e.2.2 =
          a i e • packet9Actual21ModeTerm w.D w.L w.M K i e.1 e.2.1 e.2.2 := by
      unfold packet9Actual21ModeTerm packet9Actual21ModeCoefficient
      rw [h i e, smul_smul]
      congr 1
      ring
    let ρ (e : PilotEntry w) := (packet9InitialDensity w.D g e.2.2)⁻¹
    let M (P : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (i : Fin m) (e : PilotEntry w) :=
      packet9Actual21ModeTerm w.D w.L w.M P i e.1 e.2.1 e.2.2
    have hSum : (∑ i, ∑ e, (b i e * ρ e) • M J i e) =
        ∑ i, ∑ e, ((b i e * a i e) * ρ e) • M K i e := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro e _
      have he : M J i e = a i e • M K i e := hTerm i e
      rw [he, smul_smul]
      congr 1
      ring
    rw [packet9PilotAmplitudeHistory, packet9PilotAmplitudeHistory]
    unfold packet9PilotUVModeWeight
    simp only [ρ, M] at hSum
    simp only [id_eq, hSum]
  | succ j ih =>
    simp only [packet9PilotAmplitudeHistory, ih]

/-- At a regular finite shell the scalar tested on the coupled profiles
is the signed exterior sum of the probe, weighted at opposite transfers.
The probe-to-profile matching is made on the actual density mode
coefficients before the initial-density calibration. -/
theorem packet8_finiteWindowTwoSource_shell_eq_weightedExterior_of_profileSamples
    (w : Window) (g : ℝ) (J K : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (j : ℕ) (hj : j < jointStop w)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier K (packet9InitialDensity w.D g)) (jointStop w))
    (S : Finset (ℤ × ℤ)) (u : Fin 2 → ℤ × ℤ → ℂ)
    (hS : ∀ q ∉ S, u 0 q * u 1 (-q) = 0) :
    let tr (e : PilotEntry w) : ℤ × ℤ := e.2.1.val - e.1.val
    (∀ i (e : PilotEntry w),
      packet9AdaptedSpatialFourierAt w.D w.L J i e.2.2 e.1.val e.2.1.val =
        u i (tr e) * packet9AdaptedSpatialFourierAt w.D w.L K i e.2.2 e.1.val e.2.1.val) →
    gmt20MixedDerivative (shell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j) =
      ∑ q ∈ S, (u 0 q * u 1 (-q)) *
        ∑ r ∈ Finset.univ.filter (fun r : Fin 2 → PilotEntry w => tr (r 1) = -q),
          ∑ e, finiteExteriorTerm w g K r j e := by
  classical
  intro tr hSamples
  let a (i : Fin 2) (e : PilotEntry w) := u i (tr e)
  let F (r : Fin 2 → PilotEntry w) := ∑ e, finiteExteriorTerm w g K r j e
  have hHist (b : Fin 2 → PilotEntry w → ℂ) (k : ℕ) :=
    packet9PilotAmplitudeHistory_eq_of_profileSamples w g J K a b hSamples k
  have hShell :
      shell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j =
        fun t => packet9PilotAmplitudeShell w g K j (fun i e => t i * a i e) := by
    funext t
    have hAll := packet9PilotAmplitudeShell_allModes_eq_piecewise w g J j t
    simp only [hj, if_true] at hAll
    rw [← hAll]
    unfold packet9PilotAmplitudeShell
    simp only [hj, if_true, hHist]
    have hz : (fun i (e : PilotEntry w) => (0 : Fin 2 → PilotEntry w → ℂ) i e * a i e) = 0 := by
      funext i e
      simp
    rw [hz]
  rw [hShell, packet8_finiteWindowTwoSource_weightedExterior_of_regular w g K j hj hreg a]
  have hProduct : ∀ r : Fin 2 → PilotEntry w, (a 0 (r 0) * a 1 (r 1)) * F r =
      (∑ q ∈ S, if tr (r 1) = -q then u 0 q * u 1 (-q) else 0) * F r := by
    intro r
    by_cases h : tr (r 0) + tr (r 1) = 0
    · have ht : tr (r 0) = -tr (r 1) := eq_neg_of_add_eq_zero_left h
      have hk (q : ℤ × ℤ) : tr (r 1) = -q ↔ tr (r 0) = q := by
        rw [ht]
        constructor <;> intro hq <;> simpa only [neg_neg] using congrArg Neg.neg hq
      simp_rw [hk]
      rw [Finset.sum_ite_eq]
      have hOpp : tr (r 1) = -tr (r 0) := by rw [ht, neg_neg]
      by_cases hs : tr (r 0) ∈ S
      · simp only [hs, ite_true, a, hOpp]
      · simp [a, hs, hOpp, hS _ hs]
    · have hz : F r = 0 :=
        finiteWindow_exteriorEntry_eq_zero_of_transfer_neutrality_failure w g K r j hj hModes hreg h
      simp [hz]
  change ∑ r : Fin 2 → PilotEntry w, (a 0 (r 0) * a 1 (r 1)) * F r =
    ∑ q ∈ S, (u 0 q * u 1 (-q)) *
      ∑ r ∈ Finset.univ.filter (fun r => tr (r 1) = -q), F r
  simp_rw [hProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  split <;> simp_all

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
