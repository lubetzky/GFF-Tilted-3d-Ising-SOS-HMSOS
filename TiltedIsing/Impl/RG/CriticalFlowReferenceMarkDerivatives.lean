-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! # Scalar marks of the pure reference flow

See the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. The scalar coordinate marks both the cutoff absorption
and the field factor of its shell. At the beta root one differentiates
the output normalization and the subtraction of the propagated quartic.
-/

public section
namespace TiltedIsing.Impl.RG

/-- A pure reference shell depends on the scalar coordinate of that shell
and its radial cutoff. The cumulative normalization cancels. -/
theorem criticalComplexShells_reference_eq
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (k : ℕ) (w : Fin 2) (q : ℝ × ℝ) :
    criticalComplexShells D z true k w q =
      (1 + z k) * ((adaptedInfraredShellCutoff D k q : ℂ) /
        ((1 + z k * (adaptedInfraredCutoff D k q : ℂ)) * linearDispersion D.shell w q)) := rfl

/-- The exact Fourier multiplier of a scalar mark on the relativistic
shell. On the annulus the two marked parts combine into the factor
(1-\chi_k); off the annulus both the shell and its mark vanish. -/
theorem criticalComplexShells_reference_hasDerivAt_mark
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (k : ℕ) (w : Fin 2) (q : ℝ × ℝ)
    (ha : 1 + z k * (adaptedInfraredCutoff D k q : ℂ) ≠ 0) :
    let χ := (adaptedInfraredCutoff D k q : ℂ)
    let Δ := (adaptedInfraredShellCutoff D k q : ℂ)
    let L := linearDispersion D.shell w q
    HasDerivAt (fun x : ℂ => criticalComplexShells D (Function.update z k x) true k w q)
      ((Δ / L) * (1 - χ) / (1 + z k * χ) ^ 2) (z k) := by
  intro χ Δ L
  have he : (fun x : ℂ => criticalComplexShells D (Function.update z k x) true k w q) =
      fun x => (Δ / L) * ((1 + x) / (1 + x * χ)) := by
    funext x
    rw [criticalComplexShells_reference_eq, Function.update_self]
    change (1 + x) * (Δ / ((1 + x * χ) * L)) = _
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he]
  have hn : HasDerivAt (fun x : ℂ => 1 + x) 1 (z k) :=
    (hasDerivAt_id (z k)).const_add 1
  have hd : HasDerivAt (fun x : ℂ => 1 + x * χ) χ (z k) := by
    simpa only [one_mul] using ((hasDerivAt_id' (z k)).mul_const χ).const_add 1
  convert (hn.div hd ha).const_mul (Δ / L) using 1
  ring

/-- The mark retains the size and support of the linear shell on the
complex scalar disc. This is a pointwise multiplier estimate. -/
theorem criticalComplexShells_reference_deriv_norm_le
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (k : ℕ) (w : Fin 2) (q : ℝ × ℝ)
    (hz : ‖z k‖ ≤ 1 / 2) :
    ‖deriv (fun x : ℂ => criticalComplexShells D (Function.update z k x) true k w q) (z k)‖ ≤
      4 * ‖(adaptedInfraredShellCutoff D k q : ℂ) / linearDispersion D.shell w q‖ := by
  let χ := adaptedInfraredCutoff D k q
  let Δ := (adaptedInfraredShellCutoff D k q : ℂ)
  let L := linearDispersion D.shell w q
  let a := 1 + z k * (χ : ℂ)
  have hχ : 0 ≤ χ ∧ χ ≤ 1 := infraredCutoff_value_bounds D.shell _
  have hχ₁ : ‖(χ : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hχ.1]
    exact hχ.2
  have ha : (1 / 2 : ℝ) ≤ ‖a‖ := by
    have h := norm_sub_le a (z k * (χ : ℂ))
    have h' : ‖z k * (χ : ℂ)‖ ≤ 1 / 2 :=
      (norm_mul _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) hχ₁).trans hz)
    rw [show a - z k * (χ : ℂ) = 1 by simp [a], norm_one] at h
    linarith
  have hanz : a ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) ha)
  have hderiv := (criticalComplexShells_reference_hasDerivAt_mark D z k w q hanz).deriv
  change deriv _ _ = (Δ / L) * (1 - (χ : ℂ)) / a ^ 2 at hderiv
  rw [hderiv, norm_div, norm_mul, norm_pow]
  have ht : ‖(1 : ℂ) - (χ : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hχ.2)]
    linarith [hχ.1]
  apply (div_le_iff₀ (pow_pos (lt_of_lt_of_le (by norm_num) ha) 2)).mpr
  have hsq : (1 / 4 : ℝ) ≤ ‖a‖ ^ 2 := by nlinarith
  calc
    _ ≤ ‖Δ / L‖ := mul_le_of_le_one_right (norm_nonneg _) ht
    _ = 4 * ‖Δ / L‖ * (1 / 4 : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Complexifying a real scalar history preserves its accumulated
normalization at each finite prefix. -/
theorem criticalComplexCumulativeNormalization_ofReal
    (z : ℕ → ℝ) (k : ℕ) :
    criticalComplexCumulativeNormalization (fun i => (z i : ℂ)) k =
      (criticalCumulativeNormalization z k : ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [criticalComplexCumulativeNormalization, criticalCumulativeNormalization,
      ih, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]

/-- On real histories, the complex unrescaled output is precisely
the existing pure reference canonical output. The outer chart includes
the matching shell when the initial scalar is zero. -/
theorem criticalComplexCanonicalUnrescaled_reference_ofReal
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) (hz : z 0 = 0) (j : ℕ) :
    criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory (fun k => (l k : ℂ)))
      (JetKernel.zero D.shell.p) (fun k => (z k : ℂ)) true j =
    criticalCanonicalReferenceUnrescaled D l z j := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let g := fun k => sourceRGShellPairing D (criticalComplexShells D (fun i => (z i : ℂ)) true k)
  let h := criticalCanonicalReferencePairing D z
  have hg : g = h := by
    funext k
    have he := criticalCausalShells_eq_outer D z (criticalCumulativeNormalization z)
      hz rfl true k
    change sourceRGShellPairing D (criticalComplexShells D (fun i => (z i : ℂ)) true k) =
      sourceRGShellPairing D (criticalCausalShells (criticalHalfCutoff D)
        (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) true)
        z (criticalCumulativeNormalization z) true k)
    rw [he]
    apply congrArg (sourceRGShellPairing D)
    funext w q
    rfl
  let P : JetKernelPrescribedHistory :=
    ⟨fun k => ⟨fun _ => 0 / (2 : ℂ), fun _ _ => 0, l k⟩,
      fun k => if k < j then 1 + (z (k + 1) : ℂ) else 1⟩
  have hP : P = criticalCanonicalReadoutHistory l z j := by
    simp only [P, criticalCanonicalReadoutHistory, criticalPureReferenceHistory, zero_div] <;> rfl
  change (jetKernelCanonicalIntegration g).integration j
    ((jetKernelCanonicalIntegration g).flowInput D.shell P (JetKernel.zero D.shell.p) j) =
    (jetKernelCanonicalIntegration h).integration j
    ((jetKernelCanonicalIntegration h).flowInput D.shell
      (criticalCanonicalReadoutHistory l z j) (JetKernel.zero D.shell.p) j)
  rw [hg, hP]

/-- The prescribed scalar map before causal substitution, using the
class-invariant slope of the actual unrescaled reference output. -/
@[expose] noncomputable def criticalComplexPrescribedScalar
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ) : ℂ :=
  let U : SourceRGAction D (j + 1) := Quotient.mk (sourceRGActionSetoid D (j + 1))
    (criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
      (JetKernel.zero D.shell.p) z true j)
  U.localPart.slope 0 0 / linearDispersion D.shell 0 (jetMomentumBasis 0)

/-- The unrescaled quartic readout in the complex reference history. -/
@[expose] noncomputable def criticalComplexPrescribedQuartic
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ) : ℂ :=
  let U : SourceRGAction D (j + 1) := Quotient.mk (sourceRGActionSetoid D (j + 1))
    (criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
      (JetKernel.zero D.shell.p) z true j)
  U.localPart.quartic

/-- The normalized reference increment before elimination of the scalar
history. The output normalization is given by the current scalar map. -/
@[expose] noncomputable def criticalComplexPrescribedReferenceBeta
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ) : ℂ :=
  criticalComplexPrescribedQuartic D l z j /
    (1 + criticalComplexPrescribedScalar D l z j) ^ 2 - l j

/-- The scalar functional above generates precisely the complex
normalization already used by the causal recursion. -/
theorem criticalComplexScalarHistory_eq_prescribedScalar
    (D : AdaptedInfraredCutoffData) (l : ℕ → ℂ) (j : ℕ) :
    let z := criticalComplexScalarHistory D l
    z (j + 1) = criticalComplexPrescribedScalar D l z j :=
  criticalComplexScalarHistory_step D l j

/-- Along any marked complex history, the derivative of the normalized
beta uses the marked pre-absorption quartic, the marked scalar and the
derivative of the carried quartic. -/
theorem criticalComplexPrescribedReferenceBeta_hasDerivAt_of_readouts
    (D : AdaptedInfraredCutoffData) (l z : ℂ → ℕ → ℂ) (j : ℕ)
    (x Q' J' l' : ℂ)
    (hQ : HasDerivAt (fun y => criticalComplexPrescribedQuartic D (l y) (z y) j) Q' x)
    (hJ : HasDerivAt (fun y => criticalComplexPrescribedScalar D (l y) (z y) j) J' x)
    (hl : HasDerivAt (fun y => l y j) l' x)
    (hζ : 1 + criticalComplexPrescribedScalar D (l x) (z x) j ≠ 0) :
    let Q := criticalComplexPrescribedQuartic D (l x) (z x) j
    let ζ := 1 + criticalComplexPrescribedScalar D (l x) (z x) j
    HasDerivAt (fun y => criticalComplexPrescribedReferenceBeta D (l y) (z y) j)
      (Q' / ζ ^ 2 - 2 * Q * J' / ζ ^ 3 - l') x := by
  intro Q ζ
  have hden := (hJ.const_add 1).pow 2
  have h := (hQ.div hden (pow_ne_zero 2 hζ)).sub hl
  convert h using 1
  · funext y
    rfl
  · change Q' / ζ ^ 2 - 2 * Q * J' / ζ ^ 3 - l' =
      (Q' * ζ ^ 2 - Q * (2 * ζ ^ (2 - 1) * J')) / (ζ ^ 2) ^ 2 - l'
    have hζ' : ζ ≠ 0 := hζ
    field_simp <;> ring

/-- A crossing of a scalar ratio on a branch of retained degree
(2m) marks its actual field normalization factor. -/
theorem criticalNormalizationCrossing_hasDerivAt
    (m : ℕ) {x : ℂ} (hx : 1 + x ≠ 0) :
    HasDerivAt (fun y : ℂ => (1 + y)⁻¹ ^ m)
      (-(m : ℂ) * (1 + x)⁻¹ ^ (m + 1)) x := by
  cases m with
  | zero => simpa using (hasDerivAt_const x (1 : ℂ))
  | succ m =>
    have h := (((hasDerivAt_id' x).const_add 1).inv hx).pow (m + 1)
    convert h using 1
    change -((m + 1 : ℕ) : ℂ) * (1 + x)⁻¹ ^ (m + 1 + 1) =
      ((m + 1 : ℕ) : ℂ) * (1 + x)⁻¹ ^ (m + 1 - 1) * (-1 / (1 + x) ^ 2)
    rw [Nat.add_sub_cancel, div_eq_mul_inv, ← inv_pow, pow_succ, pow_succ]
    ring

/-- Subtracting the propagated quartic exposes a differentiated
generated contribution and a coefficient proportional to the scalar
jet on the remaining derivative of the propagated endpoint. -/
theorem criticalComplexPrescribedReferenceBeta_hasDerivAt_of_generated
    (D : AdaptedInfraredCutoffData) (l z : ℂ → ℕ → ℂ) (j : ℕ)
    (x B' J' l' : ℂ)
    (hB : HasDerivAt (fun y => criticalComplexPrescribedQuartic D (l y) (z y) j - l y j) B' x)
    (hJ : HasDerivAt (fun y => criticalComplexPrescribedScalar D (l y) (z y) j) J' x)
    (hl : HasDerivAt (fun y => l y j) l' x)
    (hζ : 1 + criticalComplexPrescribedScalar D (l x) (z x) j ≠ 0) :
    let Q := criticalComplexPrescribedQuartic D (l x) (z x) j
    let J := criticalComplexPrescribedScalar D (l x) (z x) j
    let ζ := 1 + J
    HasDerivAt (fun y => criticalComplexPrescribedReferenceBeta D (l y) (z y) j)
      (B' / ζ ^ 2 - (J * (2 + J) / ζ ^ 2) * l' - 2 * Q * J' / ζ ^ 3) x := by
  intro Q J ζ
  have hQ : HasDerivAt (fun y => criticalComplexPrescribedQuartic D (l y) (z y) j) (B' + l') x := by
    convert hB.add hl using 1
    funext y
    exact (sub_add_cancel _ _).symm
  have h := criticalComplexPrescribedReferenceBeta_hasDerivAt_of_readouts D l z j
    x (B' + l') J' l' hQ hJ hl hζ
  convert h using 1
  change B' / ζ ^ 2 - (J * (2 + J) / ζ ^ 2) * l' - 2 * Q * J' / ζ ^ 3 =
    (B' + l') / ζ ^ 2 - 2 * Q * J' / ζ ^ 3 - l'
  have hζ' : ζ ≠ 0 := hζ
  field_simp <;> dsimp [ζ] <;> ring

end TiltedIsing.Impl.RG
