-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledWickDegreeCutoff
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksOneStepIdentification
import TiltedIsing.Impl.RG.JetKernelConcreteMultilinear
import TiltedIsing.Impl.RG.JetKernelTruncation
import Mathlib.Tactic

/-! # A strict field-degree reserve for sampled contraction tails -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal BigOperators

private def sampledWickDegreeAmplify {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (a : ℝ) :
    JetKernel p where
  value n l z := (a : ℂ) ^ n * V.value n l z
  antisymmetric n l z π := by rw [V.antisymmetric]; ring
  support n l h z := by rw [V.support n l h z, mul_zero]
  translate n l z y := by rw [V.translate]; ring

private theorem sampledWickDegreeAmplify_normAt
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) {a κ ρ s : ℝ} (ha : 0 ≤ a)
    :
    (sampledWickDegreeAmplify V a).normAt κ ρ s = V.normAt κ (a * ρ) s := by
  rw [JetKernel.normAt_eq_coefficientMass, JetKernel.normAt_eq_coefficientMass]
  apply tsum_congr
  intro i
  simp only [JetKernel.coefficientNormMass, sampledWickDegreeAmplify, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha, mul_pow]
  rw [mul_assoc (a ^ _) (ρ ^ _),
    ENNReal.ofReal_mul (pow_nonneg ha _), mul_assoc (a ^ _) ‖V.value _ _ _‖,
    ENNReal.ofReal_mul (pow_nonneg ha _)]
  ring

private theorem sampledWickDegreeAmplify_contraction
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (V : JetKernel p) (a : ℝ) :
    JetKernel.oneStepColorContraction g r d (fun _ => sampledWickDegreeAmplify V a) =
      (JetKernel.oneStepColorContraction g r d (fun _ => V)).smul
        ((a : ℂ) ^ (∑ i, (d.degree i + 2))) := by
  let c (i : Fin r) : ℂ := (a : ℂ) ^ (d.degree i + 2)
  have hm :
      jetKernelOneStepMaskedInput d.family d.mask (fun _ => sampledWickDegreeAmplify V a) =
        jetKernelOneStepMaskedInput d.family d.mask (fun i => V.smul (c i)) := by
    funext i l z
    simp only [jetKernelOneStepMaskedInput, sampledWickDegreeAmplify, JetKernel.smul, c, d.length]
  calc
    _ = JetKernel.oneStepColorContraction g r d (fun i => V.smul (c i)) := by
      apply JetKernel.ext_value
      funext n l z
      by_cases hn : n = d.external
      · subst n
        rw [JetKernel.oneStepColorContraction_value, JetKernel.oneStepColorContraction_value, hm]
      · dsimp only [JetKernelOneStepColorDatum.external] at hn
        simp only [JetKernel.oneStepColorContraction, JetKernel.oneStepMaskedContraction,
          JetKernel.oneStepSector, dite_eq_right hn]
    _ = _ := by
      rw [JetKernel.oneStepColorContraction_smul_inputs]
      congr 1
      exact Finset.prod_pow_eq_pow_sum _ _ _

private theorem sampledWickDegreeAmplify_datum_value
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : JetKernel p) (a : ℝ) (ζ : ℂ) (i : JetPropagatorMarkOneStepIndex)
    (n : ℕ) (l : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) :
    (jetPropagatorMarkOneStepDatum g g (sampledWickDegreeAmplify V a) ζ 0 i).value n l z =
      (a : ℂ) ^ coefficientRgSampledWickInputDegree i *
        (jetPropagatorMarkOneStepDatum g g V ζ 0 i).value n l z := by
  cases i with
  | inl i =>
    simp only [jetPropagatorMarkOneStepDatum, jetPropagatorMarkNormalizedDatum,
      coefficientRgSampledWickInputDegree, sampledWickDegreeAmplify_contraction,
      JetKernel.normalize, JetKernel.smul, Fin.sum_univ_one, JetKernelOneStepCanonicalSelfIndex.datum,
      jetKernelOneStepDatumOfFiber]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.zero_add, one_nsmul]
    ring
  | inr i =>
    simp only [jetPropagatorMarkOneStepDatum, jetPropagatorMarkNormalizedDatum,
      coefficientRgSampledWickInputDegree, sampledWickDegreeAmplify_contraction,
      JetKernel.normalize, JetKernel.smul]
    ring

private theorem sampledWick_anchoredCoeff_le_of_normAt
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) {κ ρ s u : ℝ}
    (hs : 0 < s) (hρ : 0 < ρ) (hu : 0 ≤ u) (hn : V.normAt κ ρ s ≤ ENNReal.ofReal u)
    (n : ℕ) (l : Fin (n + 2) → JetLeg) (z : RGAnchoredPositionTuple (n + 1)) :
    let b := ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) * ((n + 2).factorial : ℝ)⁻¹ *
      (s ^ jetWordOrder l * jetPositionWeight κ s z.val)
    ‖V.value (n + 2) l z.val‖ ≤ b⁻¹ * u := by
  intro b
  have hb : 0 < b := by dsimp [b, jetPositionWeight]; positivity
  apply (le_inv_mul_iff₀ hb).mpr
  apply (ENNReal.ofReal_le_ofReal_iff hu).mp
  rw [JetKernel.normAt_eq_coefficientMass] at hn
  refine (le_of_eq ?_).trans ((ENNReal.le_tsum (f := V.coefficientNormMass κ ρ s) ⟨n, l, z⟩).trans hn)
  let d := ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)
  let w := s ^ jetWordOrder l * jetPositionWeight κ s z.val
  let f := ((n + 2).factorial : ℝ)⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  have hf : (0 : ℝ) < ((n + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 2)
  change ENNReal.ofReal ((d * f * w) * ‖V.value (n + 2) l z.val‖) =
    ENNReal.ofReal d * (↑(n + 2).factorial : ENNReal)⁻¹ *
      ENNReal.ofReal (‖V.value (n + 2) l z.val‖ * w)
  have he : (d * f * w) * ‖V.value (n + 2) l z.val‖ =
      d * (f * (‖V.value (n + 2) l z.val‖ * w)) := by ring
  rw [he, ENNReal.ofReal_mul hd.le, ENNReal.ofReal_mul (inv_nonneg.mpr hf.le)]
  simp only [f, ENNReal.ofReal_inv_of_pos hf, ENNReal.ofReal_natCast, mul_assoc]

/-- A uniform norm bound at the larger input degree weight gives a
uniform exponential moment for the selected contraction series.
The amplification spends only the extra degree weight and keeps the
shell, absolute line estimates and normalization fixed. -/
theorem coefficientRgSampledWick_degreeMoment_of_normReserve
    {X : Type*} (p : X → Fin 2 → ℝ × ℝ) (g : ∀ x, JetKernelOneStepPairingData (p x))
    (V : ∀ x, JetKernel (p x)) (ζ : X → ℂ)
    {κ ρ s c₁ cΓ a ε B : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (ha : 1 < a) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hB : 0 ≤ B)
    (hε : ε ≤ 1 / 96)
    (hζ : ∀ x, ‖ζ x - 1‖ ≤ ε)
    (hζnz : ∀ x, ζ x ≠ 0)
    (hreserve : ∀ x, 1 / Real.sqrt (2 * ‖ζ x‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hsmall : (c₁ / cΓ) * B ≤ 1)
    (hV : ∀ x, (V x).normAt κ (a * ρ) s ≤ ENNReal.ofReal B)
    (S : ∀ x, JetKernelTreeShellControl (g x) κ s c₁ cΓ)
    (n : ℕ) (l : Fin (n + 2) → JetLeg) (z : RGAnchoredPositionTuple (n + 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x,
      let f i := (jetPropagatorMarkOneStepDatum (g x) (g x) (V x) (ζ x) 0 i).value (n + 2) l z.val
      Summable (fun i => a ^ coefficientRgSampledWickInputDegree i * ‖f i‖) ∧
      (∑' i, a ^ coefficientRgSampledWickInputDegree i * ‖f i‖) ≤ M := by
  let b := ρ ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2) *
    ((n + 2).factorial : ℝ)⁻¹ * ((s / 2) ^ jetWordOrder l * jetPositionWeight κ (s / 2) z.val)
  have hb : 0 < b := by dsimp [b, jetPositionWeight]; positivity
  let T := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 * B + 2 * (c₁ / cΓ) * B ^ 2
  refine ⟨b⁻¹ * max T 0, by positivity, fun x => ?_⟩
  intro f
  let A := sampledWickDegreeAmplify (V x) a
  have ha₀ : 0 ≤ a := zero_le_one.trans ha.le
  have hA : A.normAt κ ρ s ≤ ENNReal.ofReal B := by
    change (sampledWickDegreeAmplify (V x) a).normAt κ ρ s ≤ _
    rw [sampledWickDegreeAmplify_normAt (V x) ha₀]
    exact hV x
  have hFin : A.FiniteAt κ ρ s := hA.trans_lt ENNReal.ofReal_lt_top
  let u := jetPropagatorMarkOneStepEnvelope A κ ρ s c₁ cΓ (ζ x)
  obtain ⟨hu, hsum⟩ := jetPropagatorMarkOneStepEnvelope_summable A κ ρ s c₁ cΓ ε B (ζ x)
    hρ hs hc₁ hcΓ hB hε (hζ x) (hreserve x) hA hsmall
  have hu₀ (i) : 0 ≤ u i := by
    cases i with
    | inl z =>
      exact jetPropagatorMarkCanonicalEnvelope_nonneg z.datum (fun _ => A)
        κ ρ s c₁ cΓ (ζ x) hρ hs hc₁ hcΓ.le
    | inr t =>
      exact jetPropagatorMarkCanonicalEnvelope_nonneg t.2 (fun _ => A)
        κ ρ s c₁ cΓ (ζ x) hρ hs hc₁ hcΓ.le
  have hPair : (g x).perturb (g x) 0 = g x := by
    cases g x
    simp [JetKernelOneStepPairingData.perturb]
  have hPre (i) : (jetPropagatorMarkOneStepDatum (g x) (g x) A (ζ x) 0 i).pretrimNorm κ ρ s ≤
      ENNReal.ofReal (u i) := by
    cases i with
    | inl z =>
      simp only [jetPropagatorMarkOneStepDatum, jetPropagatorMarkNormalizedDatum, hPair]
      exact jetPropagatorMarkCanonicalEnvelope_pretrim_bound z.datum (g x) κ ρ s c₁ cΓ (ζ x)
        (S x) hρ (hζnz x) (fun _ => A) (fun _ => hFin)
    | inr t =>
      simp only [jetPropagatorMarkOneStepDatum, jetPropagatorMarkNormalizedDatum, hPair]
      exact jetPropagatorMarkCanonicalEnvelope_pretrim_bound t.2 (g x) κ ρ s c₁ cΓ (ζ x)
        (S x) hρ (hζnz x) (fun _ => A) (fun _ => hFin)
  have hPoint (i) : a ^ coefficientRgSampledWickInputDegree i * ‖f i‖ ≤ b⁻¹ * u i := by
    let K := jetPropagatorMarkOneStepDatum (g x) (g x) A (ζ x) 0 i
    have hn := (K.normAt_half_le_pretrimNorm κ ρ s hκ hs.le).trans (hPre i)
    have hh := sampledWick_anchoredCoeff_le_of_normAt K (half_pos hs) hρ (hu₀ i) hn n l z
    dsimp only at hh
    rw [sampledWickDegreeAmplify_datum_value] at hh
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha₀] using hh
  have hDom := hu.mul_left b⁻¹
  have hf := hDom.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg ha₀ _) (norm_nonneg _)) hPoint
  refine ⟨hf, (hf.tsum_le_tsum hPoint hDom).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hsum.trans (le_max_left _ _)) (inv_nonneg.mpr hb.le)

end TiltedIsing.Impl.RG
