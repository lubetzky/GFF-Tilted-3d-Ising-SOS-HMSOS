-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowHistoryModeBridge
public import TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import all TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge

/-! # Translation of the calibrated finite-window prepared history -/

public section

open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The position translation character of a density insertion whose
white mode index minus black mode index is `q`. -/
@[expose] noncomputable def finiteWindowTransferCharacter
    (T : ℝ) (x : ℝ × ℝ) (q : ℤ × ℤ) : ℂ :=
  Complex.exp (referenceDensityTorusRawFourierPhase T 0 (-x) -
    referenceDensityTorusRawFourierPhase T q (-x))

private theorem transferCharacter_eq_phase (T : ℝ) (x : ℝ × ℝ) (a d : ℤ × ℤ) :
    finiteWindowTransferCharacter T x (d - a) =
      Packet7R1.translationPhase T x a * (Packet7R1.translationPhase T x d)⁻¹ := by
  simp only [finiteWindowTransferCharacter, Packet7R1.translationPhase, sub_eq_add_neg, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  simp only [referenceDensityTorusRawFourierPhase, referenceDensityShellMomentum,
    referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add,
    Prod.fst_zero, Prod.snd_zero]
  push_cast
  ring

/-- Translation of a density term gives the character of the
difference of its two antiperiodic mode indices. -/
private theorem translate_actualModeTerm (w : Window) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (i : Fin m) (e : PilotEntry w) (T : ℝ) (x : ℝ × ℝ) :
    nativeOrdinaryTranslate (gmt20NativeUVRadius w.M) w.L T x
        (packet9Actual21ModeTerm w.D w.L w.M J i e.1 e.2.1 e.2.2) =
      (Packet7R1.translationPhase T x e.1 * (Packet7R1.translationPhase T x e.2.1)⁻¹) •
        packet9Actual21ModeTerm w.D w.L w.M J i e.1 e.2.1 e.2.2 := by
  unfold packet9Actual21ModeTerm
  dsimp only
  split_ifs <;>
    simp only [mul_zero, zero_mul, smul_zero, map_zero, map_smul, map_mul,
      Packet7R1.nativeOrdinaryTranslate_phiMode, ite_true, Bool.false_eq_true, ite_false,
      smul_mul_smul_comm]
  rw [smul_comm]

private theorem translate_logShellInput (P : GMT20Parameters) (c L T : ℝ)
    (x : ℝ × ℝ) (z : ℂ) (V : Alg (irDim c L)) :
    nativeOrdinaryTranslate c L T x (gmt20NativeShellInput P c L z (logNormalized V)) =
      gmt20NativeShellInput P c L z (logNormalized (nativeOrdinaryTranslate c L T x V)) := by
  have hRescale (Y : Alg (irDim c L)) :
      nativeOrdinaryTranslate c L T x (rescaleEven (1 + z)⁻¹ Y) =
        rescaleEven (1 + z)⁻¹ (nativeOrdinaryTranslate c L T x Y) := charge_rescale _ _ _
  unfold gmt20NativeShellInput
  dsimp only
  rw [hRescale, map_sub, Packet7R1.nativeOrdinaryTranslate_quadratic,
    Packet7R1.nativeOrdinaryTranslate_log]

/-- Translating the actual amplitude history multiplies each labelled
density amplitude by its own transfer character at every depth. -/
theorem finiteWindow_amplitudeHistory_translate (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (A : Fin m → PilotEntry w → ℂ) (j : ℕ) (T : ℝ) (x : ℝ × ℝ)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L) :
    nativeOrdinaryTranslate (packet7InitialRadius w.D) w.L T x
        (packet9PilotAmplitudeHistory w g J A j) =
      packet9PilotAmplitudeHistory w g J (fun i e =>
        finiteWindowTransferCharacter T x (e.2.1.val - e.1.val) * A i e) j := by
  induction j with
  | zero =>
      let b := gmt20NativeUVRadius w.M
      let H (A : Fin m → PilotEntry w → ℂ) : Alg (irDim b w.L) :=
        ∑ i : Fin m, ∑ e : PilotEntry w,
          (A i e * (packet9InitialDensity w.D g e.2.2)⁻¹) •
            packet9Actual21ModeTerm w.D w.L w.M J i e.1 e.2.1 e.2.2
      let A' (i : Fin m) (e : PilotEntry w) :=
        finiteWindowTransferCharacter T x (e.2.1.val - e.1.val) * A i e
      have hH : nativeOrdinaryTranslate b w.L T x (H A) = H A' := by
        unfold H
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro e _
        rw [map_smul, translate_actualModeTerm, smul_smul]
        unfold A'
        rw [transferCharacter_eq_phase]
        congr 1
        ring
      simp only [packet9PilotAmplitudeHistory, packet9PilotUVModeWeight]
      rw [Packet7R1.nativeOrdinaryTranslate_restrict _ _ _ _ _ hModes,
        Packet7R1.nativeOrdinaryTranslate_integral, map_add,
        Packet7R1.nativeOrdinaryTranslate_vertex]
      exact congrArg (fun Y => gmt20NativeRestrictModes b (packet7InitialRadius w.D) w.L
        (partialWick _ (expTrunc (substitute (_ + Y))))) hH
  | succ j ih =>
      simp only [packet9PilotAmplitudeHistory, step, integrate]
      rw [Packet7R1.nativeOrdinaryTranslate_integral]
      rw [translate_logShellInput, ih]

/-- At the incoming mask, the actual prepared amplitude history
transforms by the same rephasing. The scalar ratio and the
kinetic subtraction are those of the original window. -/
theorem finiteWindow_preparedAmplitude_translate (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (A : Fin m → PilotEntry w → ℂ) (j : ℕ) (T : ℝ) (x : ℝ × ℝ)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L) :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L j
    let U (a : Fin m → PilotEntry w → ℂ) :=
      gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
        (logNormalized (packet9PilotAmplitudeHistory w g J a j))
    nativeOrdinaryTranslate c w.L T x (Q (U A)) =
      Q (U (fun i e => finiteWindowTransferCharacter T x (e.2.1.val - e.1.val) * A i e)) := by
  intro c Q U
  have hQ (V : Alg (irDim c w.L)) :
      nativeOrdinaryTranslate c w.L T x (Q V) =
        Q (nativeOrdinaryTranslate c w.L T x V) := by
    apply (basis _).repr.injective
    ext u
    simp only [Q, Packet7R1.nativeReceivingLowModeProjection_eq, nativeOrdinaryTranslate, repr_torus]
    ring
  rw [hQ]
  dsimp only [U]
  rw [translate_logShellInput, finiteWindow_amplitudeHistory_translate w g J A j T x hModes]

/-- A separate fixed transfer in every source slot rephases only the
slot amplitude. This holds for the actual prepared, receiving-masked
input at all depths and allows either ordering of the two transfers. -/
theorem finiteWindow_preparedAmplitude_translate_of_fixedTransfers
    (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (A : Fin m → PilotEntry w → ℂ) (q : Fin m → ℤ × ℤ)
    (t : Fin m → ℂ) (j : ℕ) (T : ℝ) (x : ℝ × ℝ)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L) :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L j
    let U (t : Fin m → ℂ) :=
      Q (gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
        (logNormalized (packet9PilotAmplitudeHistory w g J (fun i e =>
          t i * if e.2.1.val - e.1.val = q i then A i e else 0) j)))
    nativeOrdinaryTranslate c w.L T x (U t) =
      U (fun i => finiteWindowTransferCharacter T x (q i) * t i) := by
  intro c Q U
  let amp (u : Fin m → ℂ) (i : Fin m) (e : PilotEntry w) :=
    u i * if e.2.1.val - e.1.val = q i then A i e else 0
  have ha : (fun i e => finiteWindowTransferCharacter T x (e.2.1.val - e.1.val) * amp t i e) =
      amp (fun i => finiteWindowTransferCharacter T x (q i) * t i) := by
    funext i e
    by_cases h : e.2.1.val - e.1.val = q i
    · simp only [amp, h, ite_true, mul_assoc]
    · simp only [amp, h, ite_false, mul_zero]
  have hc := finiteWindow_preparedAmplitude_translate w g J (amp t) j T x hModes
  dsimp only at hc
  rw [ha] at hc
  exact hc

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
