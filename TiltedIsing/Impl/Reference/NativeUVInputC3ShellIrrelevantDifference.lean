-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellDifferenceIncrementNorm
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellIrrelevant
public import TiltedIsing.Impl.RG.ReferenceUVTorusCanonicalDegrees
import all TiltedIsing.Impl.RG.ReferenceUVTorusCanonicalDegrees
import all TiltedIsing.Impl.RG.ReferenceUVTorusCarryNorm

/-! # The irrelevant one-step cutoff difference for the C.3 restart -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The norm of the canonical irrelevant exterior representatives preserves
the signed difference of the two actual C.3 coefficient families. -/
theorem nativeUVC3TopCanonicalIrrelevantDifferenceMass_eq
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (M M' h : ℕ) (δ A : ℝ) (r q : ℕ) :
    referenceUV_torusSelectedSteinerMass L δ A (referenceUV_canonicalIrrelevantExteriors r q)
      (fun u χ α => nativeUVC3TopCoefficient L width hL hw top' h M' r χ α
        (referenceUV_canonicalIrrelevantPin r q u) -
      nativeUVC3TopCoefficient L width hL hw top h M r χ α
        (referenceUV_canonicalIrrelevantPin r q u)) =
    ∑' f, if referenceUV_uvIrrelevantPair q f then
      nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h δ A r q f else 0 := by
  classical
  refine (canonical_steinerMass L δ A r q
    (fun _ χ α j => nativeUVC3TopCoefficient L width hL hw top' h M' r χ α j -
      nativeUVC3TopCoefficient L width hL hw top h M r χ α j)
    (fun _ hf χ α j => by
      rw [nativeUVC3TopCoefficient_eq_zero_of_bareDegree_lt hf L width hL hw top' h M' χ α j,
        nativeUVC3TopCoefficient_eq_zero_of_bareDegree_lt hf L width hL hw top h M χ α j, sub_self])).trans ?_
  apply tsum_congr
  intro f
  by_cases hi : referenceUV_uvIrrelevantPair q f
  · by_cases hf : 2 ≤ f ∧ Even f
    · simp [hi, hf, nativeUVC3TopSteinerInputDifferenceMass]
    · simp [hi, hf, nativeUVC3TopSteinerInputDifferenceMass]
  · simp [hi]

private theorem c3_irrelevantDifferenceCarry_le
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (M M' h : ℕ) (δ A : ℝ) (hA : 0 < A) (γ ζ : ℝ≥0∞) :
    4 * (∑' r, ∑' q, γ^r * (ζ/2)^q *
      ∑' f, if referenceUV_uvIrrelevantPair q f then
        nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h δ (A/Real.sqrt 2) r q f else 0) ≤
      (1/2 : ℝ≥0∞) * ∑' r, ∑' q, γ^r * ζ^q *
        ∑' f, if referenceUV_uvIrrelevantPair q f then
          nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h δ A r q f else 0 := by
  classical
  simp_rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q =>
    ENNReal.tsum_le_tsum fun f => ?_
  by_cases hi : referenceUV_uvIrrelevantPair q f
  swap
  · simp [hi]
  by_cases hf : 2 ≤ f ∧ Even f
  swap
  · simp [hi, nativeUVC3TopSteinerInputDifferenceMass, hf]
  simp only [ite_eq_left hi, nativeUVC3TopSteinerInputDifferenceMass, dite_eq_left hf]
  let N := ∑ χ : Fin q → Bool, ∑ β : Fin f → Bool × Bool,
    ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
      (nativeUVC3TopCoefficient L width hL hw top' h M' r χ β
          (finSumFinEquiv.symm ⟨0, by have hh := hf.1; omega⟩) -
        nativeUVC3TopCoefficient L width hL hw top h M r χ β
          (finSumFinEquiv.symm ⟨0, by have hh := hf.1; omega⟩)).variation
  change 4 * (γ^r * (ζ/2)^q * (ENNReal.ofReal ((A/Real.sqrt 2)^f) * N)) ≤
    (1/2 : ℝ≥0∞) * (γ^r * ζ^q * (ENNReal.ofReal (A^f) * N))
  have hw₀ := irrelevantCarry_weights_le A hA ζ f q hf.1 hf.2 hi.1 hi.2.1 hi.2.2
  calc
    _ = (γ^r * N) * (4 * (ζ/2)^q * ENNReal.ofReal ((A/Real.sqrt 2)^f)) := by ac_rfl
    _ ≤ (γ^r * N) * ((1/2 : ℝ≥0∞) * ζ^q * ENNReal.ofReal (A^f)) := mul_le_mul' le_rfl hw₀
    _ = _ := by ac_rfl

/-- The irrelevant cutoff comparison of the proof of Lemma 5.49 [`lem:gaussian-uv-input`]. Carry and
unary contraction give the factor `5/8` on the irrelevant difference.
The nonlinear term is linear in the full incoming difference. -/
theorem nativeUVC3TopCanonicalIrrelevantShell_difference_summedNorm_le
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (M M' h : ℕ) (hh : 1 ≤ h) (hM : h ≤ M) (hcut : M ≤ M')
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (δ μ A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (hA : 0 < A)
    (hreserve : A/Real.sqrt 2 + 4*Real.sqrt (1000*(2 : ℝ)^h) ≤ A)
    (hsmall : (A/Real.sqrt 2)/A + Real.sqrt (1000 * (2 : ℝ)^h)/A ≤ 4/5)
    (hlinear : ENNReal.ofReal (25*(Real.sqrt (1000*(2 : ℝ)^h)/A)^2) ≤ 1/32)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M'+1) h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (γ ζ B : ℝ≥0∞) :
    let a := A/Real.sqrt 2
    let eta := ENNReal.ofReal (μ/(1000*(2 : ℝ)^h))
    let N (t : NativeUVC3TopDilation) (m : ℕ) := ∑' r, ∑' q, ∑' f,
      γ^r * ζ^q * nativeUVC3TopSteinerInputMass L width hL hw t m h δ A r q f
    let D := ∑' r, ∑' q, ∑' f, γ^r * ζ^q *
      nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h δ A r q f
    let NI := ∑' r, ∑' q, γ^r * ζ^q * ∑' f, if referenceUV_uvIrrelevantPair q f then
      nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h δ A r q f else 0
    eta*B ≤ 1 → N top' M' ≤ B → N top M ≤ B →
    4 * (∑' r, ∑' q, γ^r * (ζ/2)^q * ∑' f, if referenceUV_uvIrrelevantPair q f then
      nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' (h-1) δ a r q f else 0) ≤
      (5/8 : ℝ≥0∞)*NI + 4*eta*B*D := by
  classical
  intro a eta N D NI hB hN' hN
  let C := ENNReal.ofReal (25*(Real.sqrt (1000*(2 : ℝ)^h)/A)^2)
  have ha : 0 ≤ a := by unfold a; positivity
  let U := referenceUV_canonicalIrrelevantExteriors
  let j := referenceUV_canonicalIrrelevantPin
  have hReach (r q f : ℕ) (hf : ¬referenceUV_uvIrrelevantPair q f) (u : U r q) :
      f-u.val.card < 2 := by
    obtain ⟨hm,he,hi⟩ := referenceUV_canonicalIrrelevantExteriors_mem r q u
    unfold referenceUV_uvIrrelevantPair at hf hi
    have hmarginal : (f,q) = (2,0) ∨ (f,q) = (4,0) ∨ (f,q) = (2,1) := by
      by_cases h20 : (f,q) = (2,0)
      · exact Or.inl h20
      by_cases h40 : (f,q) = (4,0)
      · exact Or.inr (Or.inl h40)
      by_cases h21 : (f,q) = (2,1)
      · exact Or.inr (Or.inr h21)
      exact (hf ⟨h20,h40,h21⟩).elim
    rcases hmarginal with h | h | h
    · have h' := congrArg Prod.fst h
      omega
    · have hf' := congrArg Prod.fst h
      have hq' := congrArg Prod.snd h
      have hne : u.val.card ≠ 2 := fun heq => hi.1 (Prod.ext heq hq')
      omega
    · have h' := congrArg Prod.fst h
      omega
  let F (k r q : ℕ) (u : U r q) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
    nativeUVC3TopCoefficient L width hL hw top' k M' r χ α (j r q u) -
      nativeUVC3TopCoefficient L width hL hw top k M r χ α (j r q u)
  let O (r q : ℕ) := referenceUV_torusSelectedSteinerMass L δ a (U r q) (F (h-1) r q)
  let K (r q : ℕ) := referenceUV_torusSelectedSteinerMass L δ a (U r q) (F h r q)
  let I (r q : ℕ) := referenceUV_torusSelectedSteinerMass L δ a (U r q)
    (fun u χ α => F (h-1) r q u χ α - F h r q u χ α)
  let W (F : ℕ → ℕ → ℝ≥0∞) := ∑' r, ∑' q, γ^r * (ζ/2)^q * F r q
  have hO (r q : ℕ) : O r q ≤ K r q + I r q := by
    unfold O K I
    have he : F (h-1) r q =
        fun u χ α => F h r q u χ α + (F (h-1) r q u χ α - F h r q u χ α) := by
      funext u χ α
      abel
    conv_lhs => rw [he]
    exact referenceUV_torusSelectedSteinerMass_add_le L δ a (U r q) _ _
  have hK : 4*W K ≤ (1/2 : ℝ≥0∞)*NI := by
    simpa only [W, K, F, U, j, nativeUVC3TopCanonicalIrrelevantDifferenceMass_eq, NI, a] using
      c3_irrelevantDifferenceCarry_le L width hL hw top top' M M' h δ A hA γ ζ
  have hI : W I ≤ C*NI + eta*B*D := by
    calc
      W I ≤ ∑' r, ∑' q, γ^r * ζ^q * I r q := by
        refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q => ?_
        have hz : ζ/2 ≤ ζ := by rw [div_eq_mul_inv]; exact mul_le_of_le_one_right' (by norm_num)
        exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hz q)) le_rfl
      _ ≤ _ := by
        have H := nativeUVC3TopShellIncrement_difference_summedNorm_le L width hL hw hL₁
          top top' M M' h hh hM hcut hv δ μ a A hδ hμ ha hA hreserve hsmall hη γ ζ B
          (fun r q => 2*r+q) U referenceUV_canonicalIrrelevantExteriors_card_inj j
          referenceUV_uvIrrelevantPair hReach hB hN' hN
        have he (r q : ℕ) (u : U r q) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :
            F (h-1) r q u χ α - F h r q u χ α =
              (nativeUVC3TopCoefficient L width hL hw top' (h-1) M' r χ α (j r q u) -
                nativeUVC3TopCoefficient L width hL hw top' h M' r χ α (j r q u)) -
              (nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (j r q u) -
                nativeUVC3TopCoefficient L width hL hw top h M r χ α (j r q u)) := by
          dsimp only [F]
          abel
        simp_rw [I, he]
        simpa only [C, NI, N, D, eta, ENNReal.tsum_mul_left] using H
  have hsum : W O ≤ W K + W I := by
    calc
      W O ≤ ∑' r, ∑' q, γ^r * (ζ/2)^q * (K r q + I r q) :=
        ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q => mul_le_mul' le_rfl (hO r q)
      _ = W K + W I := by simp only [W, mul_add, ENNReal.tsum_add]
  have h4 : (4 : ℝ≥0∞) * (1/32) = 1/8 := by
    have hx := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) (show (4 : ℝ≥0) * (1/32) = 1/8 by norm_num)
    simpa only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_div',
      ENNReal.coe_div (by positivity : (32 : ℝ≥0) ≠ 0),
      ENNReal.coe_div (by positivity : (8 : ℝ≥0) ≠ 0),
      ENNReal.coe_ofNat, ENNReal.coe_one] using hx
  have h58 : (1/2 : ℝ≥0∞) + 1/8 = 5/8 := by
    have hx := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) (show (1/2 : ℝ≥0) + 1/8 = 5/8 by norm_num)
    simpa only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_div',
      ENNReal.coe_div (by positivity : (2 : ℝ≥0) ≠ 0),
      ENNReal.coe_div (by positivity : (8 : ℝ≥0) ≠ 0),
      ENNReal.coe_ofNat, ENNReal.coe_one] using hx
  have houtput : 4 * W O ≤ (5/8 : ℝ≥0∞)*NI + 4*eta*B*D := by
    calc
      _ ≤ 4*W K + 4*W I := by rw [← mul_add]; exact mul_le_mul' le_rfl hsum
      _ ≤ (1/2 : ℝ≥0∞)*NI + 4*((1/32 : ℝ≥0∞)*NI + eta*B*D) :=
        add_le_add hK (mul_le_mul' le_rfl (hI.trans (add_le_add_left (mul_le_mul' hlinear le_rfl) _)))
      _ = _ := by
        rw [mul_add, ← mul_assoc (4 : ℝ≥0∞), h4, ← add_assoc, ← add_mul, h58]
        ac_rfl
  simpa only [W, O, F, U, j, nativeUVC3TopCanonicalIrrelevantDifferenceMass_eq] using houtput

end TiltedIsing.Impl.Reference
