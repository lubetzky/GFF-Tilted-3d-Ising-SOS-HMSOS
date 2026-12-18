-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowShellReadout
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
public import TiltedIsing.Impl.RG.GaussianUVInput
import TiltedIsing.Impl.RG.ReferenceTerminalTailAdapted

/-! # Calibrated Fourier multipliers in the finite-window amplitude history -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.Grassmann
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

variable (w : Window) (g : ℝ) {m : ℕ}
  (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))

private theorem packet8PilotUVModeWeight_eq_W_of_transferMultiplier
    (M : Fin m → ℤˣ → (ℝ × ℝ) → ℂ) (t : Fin m → ℂ) :
    packet9PilotUVModeWeight w g J (fun e => e) (fun i e => t i * M i e.2.2
      ((packet7C3Parameters w.D).modeMomentum w.L e.2.1.val -
        (packet7C3Parameters w.D).modeMomentum w.L e.1.val)) =
      W w g (fun i χ k => M i χ k * packet9BareProfileFourier J (packet9InitialDensity w.D g) i χ k) 0 t := by
  classical
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let b := gmt20NativeUVRadius w.M
  let F := fun i χ k => M i χ k * packet9BareProfileFourier J (packet9InitialDensity w.D g) i χ k
  let p (a d : ℤ × ℤ) := P.modeMomentum w.L d - P.modeMomentum w.L a
  have hsource :
      (∑ i : Fin m, ∑ e : PilotEntry w,
        (t i * M i e.2.2 (p e.1.val e.2.1.val) * (packet9InitialDensity w.D g e.2.2)⁻¹) •
          packet9Actual21ModeTerm w.D w.L w.M J i e.1 e.2.1 e.2.2) =
        gmt20SignedUVSourceTerm P packet7C3UVProfile w.L (w.M : ℤ) F t := by
    classical
    unfold gmt20SignedUVSourceTerm gmt20NativeProfileInsertion
    simp only [Finset.smul_sum]
    have hentry (i : Fin m) :
        (∑ e : PilotEntry w,
          (t i * M i e.2.2 (p e.1.val e.2.1.val) * (packet9InitialDensity w.D g e.2.2)⁻¹) •
            packet9Actual21ModeTerm w.D w.L w.M J i e.1 e.2.1 e.2.2) =
        ∑ a ∈ packet9Actual21ModeIndices w.L w.M,
          ∑ d ∈ packet9Actual21ModeIndices w.L w.M,
            ∑ χ : ℤˣ,
              (t i * M i χ (p a d) * (packet9InitialDensity w.D g χ)⁻¹) •
                packet9Actual21ModeTerm w.D w.L w.M J i a d χ := by
      exact sum_pilotEntry_eq_sum_modes (w := w) (fun a d χ =>
        (t i * M i χ (p a d) * (packet9InitialDensity w.D g χ)⁻¹) •
          packet9Actual21ModeTerm w.D w.L w.M J i a d χ)
    simp_rw [hentry]
    simp only [packet9Actual21ModeTerm, packet9Actual21ModeCoefficient,
      packet9AdaptedSpatialFourierAt_eq_bare w.D w.pos J]
    simp only [F, p, packet9BareProfileFourier]
    dsimp only [packet9Actual21ModeIndices]
    simp only [P]
    simp only [smul_smul]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro d hd
    apply Fintype.sum_congr
    intro χ
    congr 1
    ring
  unfold packet9PilotUVModeWeight W gmt20SignedUVWeight
  exact congrArg (fun X => gmt20NativeRestrictModes b c w.L
    (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c w.L w.M)
      (expTrunc (substitute
        (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (g : ℂ) w.L w.M + X))))) hsource

/-- A source-momentum and chirality multiplier on the calibrated
amplitudes acts on the Fourier profile of the same sourced history.
This equality keeps each slot's inverse initial density at its own
chirality through every shell. -/
theorem packet8PilotAmplitudeHistory_eq_W_of_transferMultiplier
    (M : Fin m → ℤˣ → (ℝ × ℝ) → ℂ) (t : Fin m → ℂ) (j : ℕ) :
    let P := packet7C3Parameters w.D
    packet9PilotAmplitudeHistory w g J (fun i e => t i * M i e.2.2
      (P.modeMomentum w.L e.2.1.val - P.modeMomentum w.L e.1.val)) j =
      W w g (fun i χ k => M i χ k * packet9BareProfileFourier J
        (packet9InitialDensity w.D g) i χ k) j t := by
  intro P
  induction j with
  | zero =>
      exact packet8PilotUVModeWeight_eq_W_of_transferMultiplier w g J M t
  | succ j ih =>
      simp only [packet9PilotAmplitudeHistory, W, ih]

/-- Before the joint stop, transferring the calibrated profile
multiplier commutes with the logarithmic shell and its scalar
subtraction at the same finite window. -/
theorem packet8PilotAmplitudeShell_eq_shell_of_transferMultiplier
    (M : Fin m → ℤˣ → (ℝ × ℝ) → ℂ) (t : Fin m → ℂ) (j : ℕ) (hj : j < jointStop w) :
    let P := packet7C3Parameters w.D
    packet9PilotAmplitudeShell w g J j (fun i e => t i * M i e.2.2
      (P.modeMomentum w.L e.2.1.val - P.modeMomentum w.L e.1.val)) =
      shell w g (fun i χ k => M i χ k * packet9BareProfileFourier J
        (packet9InitialDensity w.D g) i χ k) j t := by
  intro P
  have hVac := packet8PilotAmplitudeHistory_eq_W_of_transferMultiplier w g J M 0 (j+1)
  simp only [Pi.zero_apply, zero_mul] at hVac
  change packet9PilotAmplitudeHistory w g J 0 (j+1) = _ at hVac
  dsimp only [P]
  simp only [packet9PilotAmplitudeShell, hj, ite_true, shell, logRatio]
  rw [packet8PilotAmplitudeHistory_eq_W_of_transferMultiplier w g J M t (j+1),
    packet8PilotAmplitudeHistory_eq_W_of_transferMultiplier w g J M t j, hVac]

/-- The integer transfer cut on the second amplitude slot acts on its
calibrated Fourier profile at the corresponding physical momentum.
Evaluating at `-q` gives the second-slot cut used by the ordered spatial fibre. -/
theorem packet8PilotAmplitudeShell_eq_shell_of_secondTransfer
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (q : ℤ × ℤ) (t : Fin 2 → ℂ) (j : ℕ) (hj : j < jointStop w) :
    packet9PilotAmplitudeShell w g J j
        (fun i e => t i * if i = 0 ∨ e.2.1.val - e.1.val = q then 1 else 0) =
      shell w g (fun i χ k => (if i = 0 ∨ k = packet8UVTransfer w.D w.L q then 1 else 0) *
        packet9BareProfileFourier J (packet9InitialDensity w.D g) i χ k) j t := by
  classical
  let M (i : Fin 2) (_ : ℤˣ) (k : ℝ × ℝ) : ℂ :=
    if i = 0 ∨ k = packet8UVTransfer w.D w.L q then 1 else 0
  let P := packet7C3Parameters w.D
  have hInjective : Function.Injective (packet8UVTransfer w.D w.L) := by
    intro a d h
    have hscale : 2 * Real.pi / w.L ≠ 0 :=
      (div_pos (mul_pos (by norm_num) Real.pi_pos) w.pos).ne'
    have hpair := congrArg P.chartInv h
    unfold packet8UVTransfer at hpair
    change P.chartInv (P.chart _) = P.chartInv (P.chart _) at hpair
    rw [P.chartInv_chart, P.chartInv_chart] at hpair
    exact Prod.ext (by exact_mod_cast mul_left_cancel₀ hscale (congrArg Prod.fst hpair))
      (by exact_mod_cast mul_left_cancel₀ hscale (congrArg Prod.snd hpair))
  have hFilter (i : Fin 2) (e : PilotEntry w) :
      M i e.2.2 (P.modeMomentum w.L e.2.1.val - P.modeMomentum w.L e.1.val) =
        if i = 0 ∨ e.2.1.val - e.1.val = q then 1 else 0 := by
    unfold M
    rw [packet9_modeMomentum_sub P]
    change (if i = 0 ∨ packet8UVTransfer w.D w.L (e.2.1.val - e.1.val) =
      packet8UVTransfer w.D w.L q then 1 else 0) = _
    simp only [hInjective.eq_iff]
  have h := packet8PilotAmplitudeShell_eq_shell_of_transferMultiplier w g J M t j hj
  dsimp only at h
  simp only [show packet7C3Parameters w.D = P from rfl, hFilter] at h
  exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
