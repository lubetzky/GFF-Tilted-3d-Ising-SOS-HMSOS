-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionContactLimit
public import TiltedIsing.Impl.Reference.PositionShellContacts
import TiltedIsing.Impl.Reference.LabelledContacts

/-! # From convergence of local amplitudes to contact-label convergence -/

public section

open Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- Convergence on each of the finitely many local probe amplitudes gives
convergence of the entire contact block in the position comparison mass.
The common spatial pin has weight one at every positive period. -/
theorem nativePositionContactLimit_of_amplitude_tendsto
    {C : Fin 2 → Type*} (labels : NativePositionWordLabels C) (m : Fin 2) [Finite (C m)]
    (T : ℝ → ℝ) (κ ρ R : ℝ) (hT : ∀ᶠ L in atTop, 0 < R*T L)
    (a : ℝ → C m → ℂ) (b : C m → ℂ)
    (h : ∀ l, Tendsto (fun L => a L l) atTop (𝓝 (b l))) :
    Tendsto (fun L => nativeJetFamilyRealNorm m.val (labels.degree m) (T L) κ ρ R R
      (labels.directions m) (nativePositionContactFamily labels m (a L) (T L) κ ρ R -
        nativePositionContactFamily labels m b (T L) κ ρ R)) atTop (𝓝 0) := by
  classical
  let := Fintype.ofFinite (C m)
  let weight (l : C m) : ℝ≥0∞ := ENNReal.ofReal
    (ρ^(labels.degree m l) * (Real.sqrt R)^(labels.degree m l) *
       R^(ordinaryJetOrder (labels.directions m l)+m.val) / R^2)
  have hLimit : Tendsto (fun L => ∑ l, (weight l).toReal * ‖a L l - b l‖) atTop (𝓝 0) := by
    have hRow (l : C m) : Tendsto (fun L => (weight l).toReal * ‖a L l - b l‖)
        atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero, mul_zero] using
        ((h l).sub_const (b l)).norm.const_mul (weight l).toReal
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun l _ => hRow l))
  apply hLimit.congr'
  filter_upwards [hT] with L hL
  letI : Fact (0 < R*T L) := ⟨hL⟩
  symm
  unfold nativeJetFamilyRealNorm
  rw [nativeJetFamilyMassAt, dite_eq_left hL, nativeJetFamilyMass, tsum_fintype]
  have hDirac (l : C m) :
      ((nativePositionContactFamily labels m (a L) (T L) κ ρ R -
        nativePositionContactFamily labels m b (T L) κ ρ R).val l) =
          VectorMeasure.dirac 0 (a L l - b l) := by
    simp only [AddSubgroup.coe_sub, nativePositionContactFamily, Pi.sub_apply]
    ext E hE
    by_cases h0 : 0 ∈ E <;> simp [hE, h0]
  have hMass (l : C m) :
      nativeJetMass (T L) κ ρ R R (labels.directions m l)
        ((nativePositionContactFamily labels m (a L) (T L) κ ρ R -
          nativePositionContactFamily labels m b (T L) κ ρ R).val l) =
          weight l * ‖a L l - b l‖ₑ := by
    rw [hDirac, nativeJetMass_dirac_contact ⟨.inl ⟨0, labels.positive m l⟩⟩]
  simp_rw [hMass]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top)]
  simp only [ENNReal.toReal_mul, toReal_enorm, weight]

/-- Each raw Taylor coefficient is normalized using the field degree
of its local label. Other degrees contribute zero on that label. -/
theorem nativePositionContactAmplitude_eq_rescale
    {f : ℕ} {m : Fin 2} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m.val dirs) (geometry : NativePositionTrimGeometry)
    (β : Fin f → Bool × Bool) (ζ : ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    (l : NativePositionLocalLabel m) :
    nativePositionContactAmplitude trim geometry β ζ U l =
      ζ⁻¹ ^ (nativePositionLocalWordLabels.degree m l / 2) *
        nativePositionContactAmplitude trim geometry β 1 U l := by
  classical
  unfold nativePositionContactAmplitude
  by_cases h : f = nativePositionLocalWordLabels.degree m l
  · simp only [dite_eq_left h, inv_one, one_pow, one_mul]
    rw [congrArg (fun n : ℕ => ζ⁻¹ ^ (n/2)) h]
  · simp only [dite_eq_right h, mul_zero]

/-- The local sum can be read at outgoing divisor one and then
normalized once, after the signed histories have been added. -/
theorem nativePositionShellTaylorContacts_eq_rescale
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (geometry : NativePositionShellGeometry) (trimGeometry : NativePositionTrimGeometry)
    (inputDivisor outputDivisor : ℂ) (U : NativePositionWords labels)
    (m : Fin 2) (l : NativePositionLocalLabel m) :
    nativePositionShellTaylorContacts labels geometry trimGeometry inputDivisor outputDivisor U m l =
      (if m = 0 then outputDivisor else 1)⁻¹ ^ (nativePositionLocalWordLabels.degree m l / 2) *
        nativePositionShellTaylorContacts labels geometry trimGeometry inputDivisor 1 U m l := by
  unfold nativePositionShellTaylorContacts
  simp only [ite_self]
  simp_rw [nativePositionContactAmplitude_eq_rescale (ζ := if m = 0 then outputDivisor else 1),
    tsum_mul_left, mul_add]

/-- Raw shell probes can be compared before the outgoing division.
Their limits pass to the contact mass after the common receiving
normalization and kinetic subtraction. -/
theorem nativePositionShellContactLimit_of_raw_amplitudes
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (geometry : ℝ → NativePositionShellGeometry) (trimGeometry : ℝ → NativePositionTrimGeometry)
    (inputDivisor outputDivisor : ℂ) (U : ℝ → NativePositionWords labels)
    (m : Fin 2) [Finite (NativePositionLocalLabel m)]
    (T : ℝ → ℝ) (κ ρ R : ℝ) (hT : ∀ᶠ L in atTop, 0 < R*T L)
    (raw kinetic : NativePositionLocalLabel m → ℂ)
    (hRaw : ∀ l, Tendsto (fun L => nativePositionShellTaylorContacts labels (geometry L)
      (trimGeometry L) inputDivisor 1 (U L) m l) atTop (𝓝 (raw l))) :
    let a (L : ℝ) (l : NativePositionLocalLabel m) :=
      nativePositionShellTaylorContacts labels (geometry L) (trimGeometry L)
        inputDivisor outputDivisor (U L) m l - kinetic l
    let b (l : NativePositionLocalLabel m) :=
      (if m = 0 then outputDivisor else 1)⁻¹ ^ (nativePositionLocalWordLabels.degree m l / 2) *
        raw l - kinetic l
    let localLabels := nativePositionLocalWordLabels
    Tendsto (fun L => nativeJetFamilyRealNorm m.val (localLabels.degree m) (T L) κ ρ R R
      (localLabels.directions m) (nativePositionContactFamily localLabels m (a L) (T L) κ ρ R -
        nativePositionContactFamily localLabels m b (T L) κ ρ R)) atTop (𝓝 0) := by
  intro a b localLabels
  apply nativePositionContactLimit_of_amplitude_tendsto localLabels m T κ ρ R hT
  intro l
  simpa only [a, b, nativePositionShellTaylorContacts_eq_rescale
    (outputDivisor := outputDivisor)] using
    ((hRaw l).const_mul ((if m = 0 then outputDivisor else 1)⁻¹ ^
      (localLabels.degree m l / 2))).sub_const (kinetic l)

end TiltedIsing.Impl.Reference.Packet7R1
