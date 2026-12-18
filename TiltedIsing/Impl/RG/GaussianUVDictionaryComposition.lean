-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVMomentPlanePairing
public import TiltedIsing.Impl.RG.GaussianUVFinitePeriodDictionary
import Mathlib.Tactic
import TiltedIsing.Impl.RG.GaussianUVFiniteTaylor
import TiltedIsing.Impl.RG.ShellUVFourierReadout

/-! # Composition interface for the fixed-period UV dictionary -/

@[expose] public section

open TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft

open TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Reference.GMT20Parameters
  TiltedIsing.Impl.RG

theorem packet8UVWardGaussian_transfer_eq_fourier
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (n : ℤ × ℤ) :
    (packet8WardGaussian (packet7C3Parameters D) (packet8UVTransfer D L n) : ℂ) =
      packet7Gaussian.fourier
        (2 * Real.pi / L * (n.1 : ℝ), 2 * Real.pi / L * (n.2 : ℝ)) := by
  let q : ℝ × ℝ :=
    (2 * Real.pi / L * (n.1 : ℝ), 2 * Real.pi / L * (n.2 : ℝ))
  have hq : (2 * Real.pi / L : ℝ) • ((n.1 : ℝ), (n.2 : ℝ)) = q := by
    ext <;> simp [q, smul_eq_mul]
  have hq1 : q.1 = 2 * Real.pi / L * (n.1 : ℝ) := by simp [q]
  have hq2 : q.2 = 2 * Real.pi / L * (n.2 : ℝ) := by simp [q]
  letI : Fact (0 < 1 * L) := ⟨by simpa using hL⟩
  have hFourier : packet7Gaussian.fourier q =
      gaussianWeight L n := by
    have hTransfer :
        gmt20NativeUVTransfer packet7Gaussian L n = gaussianWeight L n := by
      have h := gmt20NativeUVWidthGaussian_transfer_eq_torus
        (packet7C3Parameters D) 1 L one_pos hL n
      rw [referencePlanar_widthTorusPotential_fourier L 1 hL one_pos] at h
      simpa [packet7Gaussian, one_mul] using h
    have hP : packet7Gaussian.fourier q =
        gmt20NativeUVTransfer packet7Gaussian L n := by
      change packet7Gaussian.fourier q =
        packet7Gaussian.fourier
          ((2 * Real.pi / L : ℝ) • ((n.1 : ℝ), (n.2 : ℝ)))
      rw [← hq]
    exact hP.trans hTransfer
  have hExp := gaussianWeight_eq_exp L n
  have hChart :
      (packet7C3Parameters D).chartInv (packet8UVTransfer D L n) = q := by
    simp [packet8UVTransfer, q, GMT20Parameters.chartInv_chart]
  rw [packet8WardGaussian, hChart]
  change (↑(Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 4) : ℝ) : ℂ) =
    packet7Gaussian.fourier q
  rw [hFourier, hExp, hq1, hq2]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]

/-- Resolve the selected labelled source insertion into its finite plane-wave modes. -/
theorem packet8UVLabelledProfileInsertion_eq_planeWaveSum
    {D : AdaptedInfraredCutoffData} {g L : ℝ}
    (hL : 0 < L) (N : ℤ) (a b : Bool)
    (J₁ J₂ : Profile) :
    gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N
        (packet9BareProfileFourier (labels a b J₁ J₂) (packet9InitialDensity D g) 0) =
      ∑ n ∈ packet8UVBox L N,
        (((packet9InitialDensity D g (packet8ChiralitySign a))⁻¹ *
          packet8ProfileFourier J₁ (packet8UVTransfer D L n)) / (L : ℂ)^2) •
          gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N
            (packet8UVPlaneWave L (packet8ChiralitySign a) (packet8UVTransfer D L n)) := by
  classical
  let J := labels a b J₁ J₂
  have hData (w : ℤˣ) (k : ℝ × ℝ) :
      packet9BareProfileFourier J (packet9InitialDensity D g) 0 w k =
        if w = packet8ChiralitySign a then
          (packet9InitialDensity D g (packet8ChiralitySign a))⁻¹ *
            packet8ProfileFourier J₁ k else 0 := by
    rcases Int.units_eq_one_or w with hw | hw
    · subst w
      cases a <;> simp [J, labels, packet8ChiralitySign,
        packet9BareProfileFourier_coupled_zero, packet8ProfileBase,
        packet8ProfileFourier]
    · subst w
      cases a <;> simp [J, labels, packet8ChiralitySign,
        packet9BareProfileFourier_coupled_zero, packet8ProfileBase,
        packet8ProfileFourier]
  have hExpand := packet8UVProfileInsertion_eq_sum_planeWaves D hL N
    (packet9BareProfileFourier J (packet9InitialDensity D g) 0)
  have hsum :
      (∑ n ∈ packet8UVBox L N, ∑ w : ℤˣ,
        (packet9BareProfileFourier J (packet9InitialDensity D g) 0
          w (packet8UVTransfer D L n) / (L : ℂ)^2) •
          gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N
            (packet8UVPlaneWave L w (packet8UVTransfer D L n))) =
      ∑ n ∈ packet8UVBox L N,
        (((packet9InitialDensity D g (packet8ChiralitySign a))⁻¹ *
          packet8ProfileFourier J₁ (packet8UVTransfer D L n)) / (L : ℂ)^2) •
          gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N
            (packet8UVPlaneWave L (packet8ChiralitySign a) (packet8UVTransfer D L n)) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.sum_eq_single (packet8ChiralitySign a)]
    · rw [hData]
      simp
    · intro w hw hne
      rw [hData]
      simp [hne]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  rw [hExpand]
  exact hsum

/-- Resolve the second selected labelled source insertion into its finite plane-wave modes. -/
theorem packet8UVLabelledProfileInsertionOne_eq_planeWaveSum
    {D : AdaptedInfraredCutoffData} {g L : ℝ}
    (hL : 0 < L) (N : ℤ) (a b : Bool)
    (J₁ J₂ : Profile) :
    gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N
        (packet9BareProfileFourier (labels a b J₁ J₂) (packet9InitialDensity D g) 1) =
      ∑ n ∈ packet8UVBox L N,
        (((packet9InitialDensity D g (packet8ChiralitySign b))⁻¹ *
          packet8ProfileFourier J₂ (packet8UVTransfer D L n)) / (L : ℂ)^2) •
          gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N
            (packet8UVPlaneWave L (packet8ChiralitySign b) (packet8UVTransfer D L n)) := by
  classical
  let J := labels a b J₁ J₂
  have hData (w : ℤˣ) (k : ℝ × ℝ) :
      packet9BareProfileFourier J (packet9InitialDensity D g) 1 w k =
        if w = packet8ChiralitySign b then
          (packet9InitialDensity D g (packet8ChiralitySign b))⁻¹ *
            packet8ProfileFourier J₂ k else 0 := by
    rcases Int.units_eq_one_or w with hw | hw
    · subst w
      cases b <;> simp [J, labels, packet8ChiralitySign,
        packet9BareProfileFourier_coupled_one, packet8ProfileBase,
        packet8ProfileFourier]
    · subst w
      cases b <;> simp [J, labels, packet8ChiralitySign,
        packet9BareProfileFourier_coupled_one, packet8ProfileBase,
        packet8ProfileFourier]
  have hExpand := packet8UVProfileInsertion_eq_sum_planeWaves D hL N
    (packet9BareProfileFourier J (packet9InitialDensity D g) 1)
  have hsum :
      (∑ n ∈ packet8UVBox L N, ∑ w : ℤˣ,
        (packet9BareProfileFourier J (packet9InitialDensity D g) 1
          w (packet8UVTransfer D L n) / (L : ℂ)^2) •
          gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N
            (packet8UVPlaneWave L w (packet8UVTransfer D L n))) =
      ∑ n ∈ packet8UVBox L N,
        (((packet9InitialDensity D g (packet8ChiralitySign b))⁻¹ *
          packet8ProfileFourier J₂ (packet8UVTransfer D L n)) / (L : ℂ)^2) •
          gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N
            (packet8UVPlaneWave L (packet8ChiralitySign b) (packet8UVTransfer D L n)) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.sum_eq_single (packet8ChiralitySign b)]
    · rw [hData]
      simp
    · intro w hw hne
      rw [hData]
      simp [hne]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  rw [hExpand]
  exact hsum

/-- The finite-profile readout and the coupling Taylor sum imply the fixed-period
dictionary used by the UV pairing. -/
theorem dictionary_of_finiteReadout_and_Taylor
    {D : AdaptedInfraredCutoffData} {g r : ℝ}
    (hFinite : Test r fun a b ψ J₁ J₂ =>
      ∀ L, 8 ≤ packet8UVTorusSize D L → ∀ N,
        packet7InitialRadius D ≤ gmt20NativeUVRadius N →
        finite D g (labels a b J₁ J₂) L N =
          calibration D g a b / (L : ℂ)^2 *
            ∑ n ∈ packet8UVBox L N,
              (ψ (packet8UVTransfer D L n) : ℂ) *
                packet8UVTwoDensity D (g : ℂ) L N
                  (packet8ChiralitySign a) (packet8ChiralitySign b) n)
    (hTaylor : ∀ L, 8 ≤ packet8UVTorusSize D L → ∀ N,
      packet7InitialRadius D ≤ gmt20NativeUVRadius N →
      ∀ a b : Bool, ∀ n ∈ packet8UVBox L N,
        HasSum (fun j : ℕ => (g : ℂ)^j *
          (((j.factorial : ℂ)⁻¹) * iteratedDeriv j
            (fun u : ℂ => packet8UVTwoDensity D u L N
              (packet8ChiralitySign a) (packet8ChiralitySign b) n) 0))
          (packet8UVTwoDensity D (g : ℂ) L N
            (packet8ChiralitySign a) (packet8ChiralitySign b) n)) :
    Dictionary D g r := by
  intro a b ψ J₁ J₂ ht L hL N hN
  have hReadout := hFinite a b ψ J₁ J₂ ht L hL N hN
  have hUnit : 0 < packet8UVLengthUnit D := div_pos D.shell.dStar.property
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hLpos : 0 < L := by
    by_contra hnot
    have hLn : L ≤ 0 := le_of_not_gt hnot
    have hsize : packet8UVTorusSize D L ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hUnit.le hLn
    linarith
  have hSeries (n : ℤ × ℤ) (hn : n ∈ packet8UVBox L N) :
      HasSum (fun j : ℕ => (g : ℂ)^j *
        (packet8UVYcoeff D j L N (packet8ChiralitySign a)
          (packet8ChiralitySign b) n /
          (packet8WardGaussian (packet7C3Parameters D)
            (packet8UVTransfer D L n) : ℂ)))
        (packet8UVTwoDensity D (g : ℂ) L N
          (packet8ChiralitySign a) (packet8ChiralitySign b) n) := by
    have h := hTaylor L hL N hN a b n hn
    have hcoeff (j : ℕ) :
        (((j.factorial : ℂ)⁻¹) * iteratedDeriv j
          (fun u : ℂ => packet8UVTwoDensity D u L N
            (packet8ChiralitySign a) (packet8ChiralitySign b) n) 0) =
          packet8UVYcoeff D j L N (packet8ChiralitySign a)
            (packet8ChiralitySign b) n /
            (packet8WardGaussian (packet7C3Parameters D)
              (packet8UVTransfer D L n) : ℂ) := by
      rw [packet8UVWardGaussian_transfer_eq_fourier D hLpos n]
      exact packet8UVFinitePeriodPlaneScalar_eq_YCoefficient_divGaussian
        D j L hLpos N (packet8ChiralitySign a)
        (packet8ChiralitySign b) n
    exact h.congr_fun fun j => by rw [hcoeff j]
  have hProfileSeries := hasSum_sum (s := packet8UVBox L N)
    fun n hn => (hSeries n hn).mul_left
      (ψ (packet8UVTransfer D L n) : ℂ)
  have hProfileSeries' := hProfileSeries.mul_left (calibration D g a b / (L : ℂ)^2)
  have hrow : (fun j : ℕ => row D g a b ψ L N j) = fun j =>
      calibration D g a b / (L : ℂ)^2 *
        ∑ n ∈ packet8UVBox L N,
          ((ψ (packet8UVTransfer D L n) : ℂ) *
            ((g : ℂ)^j *
              (packet8UVYcoeff D j L N (packet8ChiralitySign a)
                (packet8ChiralitySign b) n /
                (packet8WardGaussian (packet7C3Parameters D)
                  (packet8UVTransfer D L n) : ℂ)))) := by
    funext j
    simp [row, div_eq_mul_inv, Finset.mul_sum]
    ring_nf
  have hval : calibration D g a b / (L : ℂ)^2 *
      ∑ n ∈ packet8UVBox L N,
        ((ψ (packet8UVTransfer D L n) : ℂ) *
          packet8UVTwoDensity D (g : ℂ) L N
            (packet8ChiralitySign a) (packet8ChiralitySign b) n) =
      finite D g (labels a b J₁ J₂) L N := by
    rw [hReadout]
  simpa only [hrow, hval] using hProfileSeries'

/-- Supply the finite-mode coupling Taylor sums from a vacuum-free disc while keeping the
finite Fourier readout as the named dictionary input. -/
theorem dictionary_of_finiteReadout_and_vacuumDisc
    {D : AdaptedInfraredCutoffData} {g r δ : ℝ}
    (hVacuum : Packet8UVVacuumZeroFree D δ) (hg : |g| < δ)
    (hFinite : Test r fun a b ψ J₁ J₂ =>
      ∀ L, 8 ≤ packet8UVTorusSize D L → ∀ N,
        packet7InitialRadius D ≤ gmt20NativeUVRadius N →
        finite D g (labels a b J₁ J₂) L N =
          calibration D g a b / (L : ℂ)^2 *
            ∑ n ∈ packet8UVBox L N,
              (ψ (packet8UVTransfer D L n) : ℂ) *
                packet8UVTwoDensity D (g : ℂ) L N
                  (packet8ChiralitySign a) (packet8ChiralitySign b) n) :
    Dictionary D g r := by
  apply dictionary_of_finiteReadout_and_Taylor hFinite
  intro L hSize N hCut a b n hn
  exact packet8UVTwoDensity_taylor_hasSum_of_disc hVacuum hg L N
    (packet8ChiralitySign a) (packet8ChiralitySign b) n hSize hCut

end TiltedIsing.Impl.RG.Weak51.UVPairDraft

end
