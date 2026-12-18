-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceCausalMarks
public import TiltedIsing.Impl.RG.CoefficientRgComplexReferencePrefix
import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrefixRestriction
import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2Symmetry
import Mathlib.Tactic

/-! # Real prefixes and admissibility of the causal reference

The prescribed input ratios start at zero. The common kinetic slope and
physical reflection identify the complex scalar with the real readout
before any terminal division. The two-quartic bound then keeps every
recomputed ratio in the same admissible domain (Lemma 5.22 [`lem:reference-history-derivatives`]; the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]).
-/

public section

namespace TiltedIsing.Impl.RG

private theorem criticalExtendComplexPrefix_ofReal {J : ℕ} (q : Fin (J + 1) → ℝ) :
    criticalExtendComplexPrefix (fun i => (q i : ℂ)) =
      fun k => (criticalExtendPrefix q k : ℂ) := by
  funext k
  by_cases hk : k < J + 1
  · simp only [criticalExtendComplexPrefix, criticalExtendPrefix, dite_eq_left hk]
  · simp only [criticalExtendComplexPrefix, criticalExtendPrefix, dite_eq_right hk,
      Complex.ofReal_zero]

/-- On a bounded real prefix initialized at zero, the complex reference
functional returns the actual canonical scalar, embedded in ℂ. -/
theorem criticalComplexPrefixScalar_eq_canonical_on_real_prefix
    {κ c₁ cΓ : ℝ} (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ r > 0, ∀ (D : AdaptedInfraredCutoffData) (l : CriticalQuarticHistory)
      (J : ℕ) (q z : Fin (J + 1) → ℝ) (e : ℝ),
      0 ≤ e → e ≤ r → z 0 = 0 →
      (∀ k, |q k| ≤ e) → (∀ k, |z k| ≤ 1 / 96) →
      (∀ k ≤ J, SourceRGShellBounds D k κ c₁ cΓ
        (criticalComplexShells D
          (fun n => (criticalExtendPrefix z n : ℂ)) true k)) →
      criticalComplexPrefixScalar D J (fun k => (q k : ℂ), fun k => (z k : ℂ)) =
        ((criticalCanonicalNormalizationJet D l).scalarJet J q z : ℂ) := by
  obtain ⟨κ', ρ, r, hκ', hρ, hr, hphase⟩ :=
    criticalComplexCanonicalUnrescaled_referenceSymbolPhases hκ hc₁ hcΓ
  refine ⟨r, hr, ?_⟩
  intro D l J q z e he her hz₀ hq hz hshell
  let P := criticalExtendPrefix q
  let Z := criticalExtendPrefix z
  have hZ₀ : Z 0 = 0 := by
    simpa only [Z, criticalExtendPrefix, dite_eq_left (Nat.zero_lt_succ J), Fin.zero_eta]
      using hz₀
  have hq' (k : ℕ) (hk : k ≤ J) : ‖(P k : ℂ)‖ ≤ e := by
    simpa only [P, criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk),
      Complex.norm_real, Real.norm_eq_abs] using hq ⟨k, Nat.lt_succ_of_le hk⟩
  have hz' (k : ℕ) (hk : k ≤ J) : ‖(Z k : ℂ)‖ ≤ 1 / 96 := by
    simpa only [Z, criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk),
      Complex.norm_real, Real.norm_eq_abs] using hz ⟨k, Nat.lt_succ_of_le hk⟩
  let U := criticalCanonicalReferenceUnrescaled D P Z J
  have hU := criticalCanonicalReferenceUnrescaled_eq_complex D P Z hZ₀ J
  obtain ⟨hfinite, hturn, hreflect⟩ :=
    hphase D (fun k => (P k : ℂ)) (fun k => (Z k : ℂ)) J e he her hq' hz' hshell
  rw [← hU] at hfinite hturn hreflect
  obtain ⟨c, hc⟩ := hfinite.referenceCommonSlope_of_symbolPhases hκ' hρ hturn hreflect
  have him := coefficientRgReferenceScalar_im_eq_zero_of_commonSlope D P Z J
    ⟨c, fun w => hc w 0⟩
  unfold criticalComplexPrefixScalar
  simp only [criticalExtendComplexPrefix_ofReal]
  change criticalComplexPrescribedScalar D (fun k => (P k : ℂ)) (fun k => (Z k : ℂ)) J =
    (criticalReferenceScalarReadout D J U : ℂ)
  change (((criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory (fun k => (P k : ℂ)))
      (JetKernel.zero D.shell.p) (fun k => (Z k : ℂ)) true J).localReadout
      (infraredScale D.shell (J + 1))).slope 0 0 / linearDispersion D.shell 0 (jetMomentumBasis 0)) =
    (criticalReferenceScalarReadout D J U : ℂ)
  rw [← hU]
  exact Complex.ext rfl (him.trans (Complex.ofReal_im _).symm)

/-- A single smallness threshold makes the two-quartic estimate close
the complex and real causal scalar recursions at every depth. -/
theorem criticalReference_admissible_of_shellBounds
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData) {κ c₁ cΓ m : ℝ}
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hm : 0 < m)
    (hden : ∀ i, m ≤ ‖linearDispersion (D i).shell 0 (jetMomentumBasis 0)‖)
    (hshell : ∀ i (z : ℕ → ℂ) k, ‖z k‖ ≤ 1 / 96 →
      SourceRGShellBounds (D i) k κ c₁ cΓ (criticalComplexShells (D i) z true k)) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (i : ι) (l : CriticalQuarticHistory) (ε M : ℝ),
        0 < ε → ε ≤ r → 0 ≤ M → M ≤ ε → (∀ k, |l k| ≤ M) →
        let z := criticalComplexScalarHistory (D i) (fun k => (l k : ℂ))
        let R := criticalCausalNormalization (criticalCanonicalNormalizationJet (D i) l)
        (∀ k, z k = (R.z k : ℂ) ∧ ‖z k‖ ≤ C * M ^ 2 ∧
          ‖z k‖ < ε ∧ ‖z k‖ < 1 / 96 ∧ 1 + z k ≠ 0) ∧
        (∀ k, 0 < R.Z k) ∧ ∀ k, |R.Z (k + 1) / R.Z k - 1| ≤ C * M ^ 2 := by
  obtain ⟨rA, hrA, hagree⟩ := criticalComplexPrefixScalar_eq_canonical_on_real_prefix hκ hc₁ hcΓ
  obtain ⟨rS, C, hrS, hC, hsmall⟩ :=
    coefficientRgComplexScalarHistory_small_of_referenceShells D
      (show (0 : ℝ) < 1 / 96 by norm_num) hκ hc₁ hcΓ hm hden
      (fun i z hz k => hshell i z k (hz k))
  let r := min (min rA rS) (min (1 / 96) (1 / (2 * C)))
  have hr : 0 < r := lt_min (lt_min hrA hrS) (lt_min (by norm_num) (by positivity))
  refine ⟨r, C, hr, hC, ?_⟩
  intro i l ε M hε hεr hM hMε hl z R
  have hMA : M ≤ rA := hMε.trans (hεr.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hMS : M ≤ rS := hMε.trans (hεr.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hε96 : ε ≤ 1 / 96 := hεr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCε : C * ε ≤ 1 / 2 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hC)).mp
      (hεr.trans ((min_le_right _ _).trans (min_le_right _ _)) : ε ≤ 1 / (2 * C))
    linarith
  have hbound (k : ℕ) : ‖z k‖ ≤ C * M ^ 2 :=
    hsmall i (fun j => (l j : ℂ)) M hM hMS
      (fun j => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hl j) k
  have hstrict : C * M ^ 2 < ε := by
    calc
      C * M ^ 2 ≤ C * ε ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM hMε 2) hC.le
      _ = (C * ε) * ε := by ring
      _ ≤ (1 / 2) * ε := mul_le_mul_of_nonneg_right hCε hε.le
      _ < ε := by linarith
  have h96 (k : ℕ) : ‖z k‖ < 1 / 96 := ((hbound k).trans_lt hstrict).trans_le hε96
  have hzEq (k : ℕ) : z k = (R.z k : ℂ) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero =>
        change criticalComplexScalarHistory (D i) (fun j => (l j : ℂ)) 0 = (R.z 0 : ℂ)
        rw [criticalComplexScalarHistory, R.z_zero, Complex.ofReal_zero]
      | succ J =>
        let q (k : Fin (J + 1)) := l k.val
        let w (k : Fin (J + 1)) := R.z k.val
        have hp (k : Fin (J + 1)) : z k.val = (w k : ℂ) := ih k.val k.isLt
        have hw (k : Fin (J + 1)) : |w k| ≤ 1 / 96 := by
          have h := (h96 k.val).le
          rw [hp, Complex.norm_real, Real.norm_eq_abs] at h
          exact h
        have hshell' (k : ℕ) (hk : k ≤ J) :
            SourceRGShellBounds (D i) k κ c₁ cΓ
              (criticalComplexShells (D i)
                (fun a => (criticalExtendPrefix w a : ℂ)) true k) := by
          apply hshell
          simpa only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk),
            Complex.norm_real, Real.norm_eq_abs] using hw ⟨k, Nat.lt_succ_of_le hk⟩
        have hstep := criticalComplexScalarHistory_succ_eq_prefix (D i) (fun j => (l j : ℂ)) J
        change z (J + 1) = criticalComplexPrefixScalar (D i) J
          (fun k => (q k : ℂ), fun k => z k.val) at hstep
        rw [hstep, funext hp, hagree (D i) l J q w M hM hMA R.z_zero
          (fun k => hl k.val) hw hshell', (R.step J).1]
        rfl
  have hR (k : ℕ) : |R.z (k + 1)| ≤ C * M ^ 2 := by
    have h := hbound (k + 1)
    rwa [hzEq, Complex.norm_real, Real.norm_eq_abs] at h
  have hb : C * M ^ 2 < 1 := hstrict.trans_le (hε96.trans (by norm_num))
  obtain ⟨hZ, _, hratio⟩ := criticalReferenceNormalization_ratio_of_jet_bound R hb hR
  refine ⟨fun k => ⟨hzEq k, hbound k, (hbound k).trans_lt hstrict, h96 k, ?_⟩, hZ, hratio⟩
  have hζ := criticalAbsorption_denominator_lower ((h96 k).le.trans (by norm_num))
  exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hζ)

end TiltedIsing.Impl.RG
