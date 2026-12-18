-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W1ReceivingRows
public import TiltedIsing.Impl.Reference.NativeTwoSource
public import TiltedIsing.Impl.RG.DensityWardClosure
import TiltedIsing.Impl.Reference.SelectedComplexDisc

/-! # The signed finite-volume reference density on both chiralities -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter Metric TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock
open scoped Topology

/-- The calibrated finite density has its all-depth limit for each first
source chirality on one disc of the selected C.3 chart. -/
theorem selectedNativeFiniteDensity_tendsto_allChiralities_of_proposition10
    (support : ℝ) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ}
      {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
        g ∈ ball (0 : ℂ) d → ∀ (w : ℤˣ) j,
          Tendsto (fun L : ℝ => nativeFiniteDensity (packet7C3SelectedChart P i) g w L j)
            atTop (𝓝 (packet7C3ComplexDensity (packet7C3SelectedChart P i) g j w)) := by
  obtain ⟨S, hS, hSelected⟩ :=
    selectedNativeSignedRows_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs
  obtain ⟨dS, A, hdS, hA, hComparison, k, u, hk, hu, _⟩ := hSelected P hs
  obtain ⟨dG, hdG, hGuards⟩ := selectedNativeUVRestart_initialColumn_guards P
  obtain ⟨dZ, hdZ, hZero⟩ := selectedNativeFiniteDensity_zero_tendsto P
  let d := min dS (min dG (min dZ ((1/2)/A)))
  have hd : 0 < d := lt_min hdS (lt_min hdG (lt_min hdZ (by positivity)))
  refine ⟨d, hd, ?_⟩
  intro i g hg w j
  let D := packet7C3SelectedChart P i
  have hgS : g ∈ ball (0 : ℂ) dS := ball_subset_ball (by dsimp [d]; simp) hg
  have hgG : g ∈ ball (0 : ℂ) dG := ball_subset_ball (by dsimp [d]; simp) hg
  have hgZ : g ∈ ball (0 : ℂ) dZ := ball_subset_ball (by dsimp [d]; simp) hg
  obtain ⟨hdiv0, hcal, _⟩ := hGuards i w g hgG
  have hdiv (n : ℕ) : nativeDivisor D g n ≠ 0 := by
    cases n with
    | zero => exact hdiv0
    | succ n =>
      intro hz
      have hnorm : ‖g‖ < (1/2)/A := (mem_ball_zero_iff.mp hg).trans_le (by dsimp [d]; simp)
      have hsmall : A * ‖g‖ < 1/2 := by
        rw [mul_comm]
        exact (lt_div_iff₀ hA).mp hnorm
      have hNear := (hComparison i).2.2 n g hgS |>.1
      change ‖(nativeDivisor D g (n+1))⁻¹ - 1‖ ≤ A * ‖g‖ at hNear
      rw [hz, inv_zero, zero_sub, norm_neg, norm_one] at hNear
      linarith only [hNear, hsmall]
  have hzero : Tendsto (fun L : ℝ => nativeFiniteDensity D g w L 0) atTop
      (𝓝 (packet7C3ComplexDensity D g 0 w)) := by
    have h := hZero i w g hgZ
    have hq : packet7C3ComplexDensity D g 0 w = 1 := div_self hcal
    rw [hq]
    exact h
  have hAll := nativeFiniteDensity_tendsto_of_nativeColumnLimits D g w hcal hdiv hzero
      (k i w · · g) (u i w · g) (fun n t ht => hk i w g hgS n t ht)
      (fun n => hu i w g hgS n)
  simpa only [D] using hAll j

/-- The native one-source estimate and the finite first-label density
limits use one radius on the selected chart for both chiralities. -/
theorem selectedNativeOneSourceComplexDisc_with_finiteDensityLimits_of_proposition10
    (support : ℝ) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ}
      {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ r rho, Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P) r rho ∧
        ∀ i w g, g ∈ ball (0 : ℂ) r → ∀ j,
          Tendsto (fun L : ℝ => nativeFiniteDensity (packet7C3SelectedChart P i) g w L j)
            atTop (𝓝 (packet7C3ComplexDensity (packet7C3SelectedChart P i) g j w)) := by
  obtain ⟨S₁, hS₁, hDisc⟩ :=
    packet7C3NativeOneSourceComplexDisc_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂, hS₂, hLimit⟩ :=
    selectedNativeFiniteDensity_tendsto_allChiralities_of_proposition10 support hsupport hPrinted
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, fun P hP => ?_⟩
  obtain ⟨r₁, rho, hRun⟩ := hDisc P (hP.trans (min_le_left ..))
  obtain ⟨r₂, hr₂, hVolume⟩ := hLimit P (hP.trans (min_le_right ..))
  have hr₁ : 0 < r₁ := hRun.1
  refine ⟨min r₁ r₂, rho, packet7C3NativeOneSourceComplexDisc_restrict hRun
    (lt_min hr₁ hr₂) (min_le_left ..), ?_⟩
  intro i w g hg j
  exact hVolume i g (ball_subset_ball (min_le_right r₁ r₂) hg) w j

/-- The scalar coefficient used to split the first label of the mixed
history is exactly the calibrated finite density, including in the presence
of an incoming joint endpoint. -/
theorem nativeReceivingPairHistory_probe_eq_nativeFiniteDensity
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (Y : ℕ → Alg (irDim (packet7InitialRadius D) L))
    (H₀ : Alg (irDim (packet7InitialRadius D) L)) (j : ℕ) :
    nativeOutgoingProbe D g w L j
      (nativeReceivingPairHistory D g L Y (nativeCalibratedInsertion D g w L 0) H₀ j).1 =
      nativeFiniteDensity D g w L j := by
  have hFirst (k : ℕ) :
      (nativeReceivingPairHistory D g L Y (nativeCalibratedInsertion D g w L 0) H₀ k).1 =
        nativeCalibratedInsertion D g w L k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change nativeReceivingTransfer D g L k
        (nativeReceivingPairHistory D g L Y (nativeCalibratedInsertion D g w L 0) H₀ k).1 =
          nativeCalibratedInsertion D g w L (k + 1)
      rw [ih]
      dsimp only [nativeCalibratedInsertion, nativeReceivingTransfer]
      rw [nativeSourcePotential_succ_eq_transfer, map_smul]
  rw [hFirst j]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
