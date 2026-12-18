-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLocalizedContraction
import TiltedIsing.Impl.RG.JetKernelSymbolJets
import Mathlib.Tactic

/-! # Zero-momentum readout of the selected marked contraction -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators Classical

/-- A unit spectral atom at zero momentum for each selected retained label. -/
@[expose] noncomputable def sourceRGZeroMomentumTest {n : ℕ}
    (label : Fin n → Fin 4) : JetLowFamily 0 n := fun i a =>
  if a = label i then JetLowFunction.planeWave 0 a 0 (by simp) else jetShellZeroLow 0 a

/-- The zero-momentum probe selects the given field label and kills all
strictly positive jet orders. -/
theorem sourceRGZeroMomentumTest_jetValue {n : ℕ} (label : Fin n → Fin 4)
    (i : Fin n) (a : JetLeg) (x : ℤ × ℤ) :
    (sourceRGZeroMomentumTest label).jetValue i a x =
      if a = (label i, JetMultiIndex.zero) then 1 else 0 := by
  rcases a with ⟨v, m⟩
  unfold sourceRGZeroMomentumTest JetLowFamily.jetValue
  by_cases hv : v = label i
  · simp only [hv, ite_true, Prod.mk.injEq, true_and]
    rw [JetLowFunction.jet_value_eq_integral_phase]
    simp only [JetLowFunction.planeWave, integral_dirac, inner_zero_left, mul_zero,
      Complex.ofReal_zero, Complex.exp_zero, one_mul, mul_one, Complex.zero_re, Complex.zero_im]
    exact jetLegMultiplier_at_zero v m
  · simp [hv]

/-- Only the selected label carries spectral mass, and that mass is one. -/
theorem sourceRGZeroMomentumTest_mass {n : ℕ} (label : Fin n → Fin 4) (i : Fin n) :
    (∑ v : Fin 4, ∫ q, ‖(sourceRGZeroMomentumTest label i v).density q‖
      ∂(sourceRGZeroMomentumTest label i v).spectralMeasure) = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (label i))]
  have hz (v : Fin 4) (hv : v ∈ Finset.univ.erase (label i)) :
      (∫ q, ‖(sourceRGZeroMomentumTest label i v).density q‖
        ∂(sourceRGZeroMomentumTest label i v).spectralMeasure) = 0 := by
    simp [sourceRGZeroMomentumTest, Finset.ne_of_mem_erase hv, jetShellZeroLow,
      jetKernelOneStepDensityLow]
  rw [Finset.sum_eq_zero hz, add_zero]
  simp [sourceRGZeroMomentumTest, JetLowFunction.planeWave]

/-- All positive jet orders disappear from the complete retained test. -/
theorem sourceRGZeroMomentumTest_prod {n : ℕ} (label : Fin n → Fin 4)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (∏ i, (sourceRGZeroMomentumTest label).jetValue i (α i) (x i)) =
      if α = (fun i => (label i, JetMultiIndex.zero)) then 1 else 0 := by
  let w : Fin n → JetLeg := fun i => (label i, JetMultiIndex.zero)
  change _ = if α = w then _ else _
  by_cases h : α = w
  · simp [h, w, sourceRGZeroMomentumTest_jetValue]
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ w i := by
      exact not_forall.mp (fun e => h (funext e))
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [sourceRGZeroMomentumTest_jetValue, ite_eq_right hi])

/-- The actual selected alternating contraction has an absolutely convergent
zero-momentum readout in each retained label word. Its factorial-normalized
size is bounded by the centered mass at zero momenta
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.localizedZeroMomentumReadout_of_centeredMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    {κ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel)
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀) {N : Fin (r + 1) → ℝ}
    (hU : CoefficientRgCenteredColorInputs d root pivot κ s b₀ U N)
    {M : ℝ} (label : Fin d.external → Fin 4)
    (hM : Summable (sourceRGCenteredColorMass g κ s d root (b 0) (b 1) 0 U) ∧
      (∑' v, sourceRGCenteredColorMass g κ s d root (b 0) (b 1) 0 U v) ≤ M) :
    let F := jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external) d.family g.value
      (sourceRGRawLocalizedBilinearInput d root b U)
    let w : Fin d.external → JetLeg := fun i => (label i, JetMultiIndex.zero)
    Summable (F w) ∧ ‖∑' x, F w x‖ / (d.external.factorial : ℝ) ≤ s ^ 2 * M := by
  intro F w
  let K := jetKernelOneStepNormalizedContraction (q := d.pairs) (n := d.external) d.family g.value
    (sourceRGRawLocalizedBilinearInput d root b U)
  have hM' (q : Fin d.external → ℂ) (hq : ∀ t, ‖q t‖ ≤ 0) :
      Summable (sourceRGCenteredColorMass g κ s d root (b 0) (b 1) q U) ∧
        (∑' v, sourceRGCenteredColorMass g κ s d root (b 0) (b 1) q U v) ≤ M := by
    have he : q = 0 := funext fun t => norm_eq_zero.mp (le_antisymm (hq t) (norm_nonneg _))
    rw [he]
    exact hM
  have hs : (0 : ℝ) ≤ 1 * s := by simpa only [one_mul] using G.scale_pos.le
  have hsumm (π : Equiv.Perm (Fin d.external)) : Summable (K (w ∘ π)) := by
    have h := (d.localizedOrderedPairing_of_centeredMass g G hs₁ root b U pivot hb₀ hU
      le_rfl hs (sourceRGZeroMomentumTest (label ∘ π)) hM').1 (w ∘ π)
    have hp (x : Fin d.external → ℤ × ℤ) :
        (∏ t, (sourceRGZeroMomentumTest (label ∘ π)).jetValue t ((w ∘ π) t) (x t)) = 1 := by
      rw [sourceRGZeroMomentumTest_prod]
      exact ite_eq_left rfl
    change Summable (fun x => K (w ∘ π) x *
      ∏ t, (sourceRGZeroMomentumTest (label ∘ π)).jetValue t ((w ∘ π) t) (x t)) at h
    simp_rw [hp, mul_one] at h
    exact h
  have hF : Summable (F w) := by
    change Summable (fun x : Fin d.external → ℤ × ℤ =>
      (d.external.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin d.external),
        (Equiv.Perm.sign π : ℂ) * K (w ∘ π) (x ∘ π))
    exact (summable_sum fun π _ => ((hsumm π).comp_injective
      (jetOccurrencePermute (A := ℤ × ℤ) π).injective).mul_left
        (Equiv.Perm.sign π : ℂ)).mul_left _
  refine ⟨hF, ?_⟩
  have h := d.localizedAlternatingPairing_norm_le_of_centeredMass g G hs₁ root b U pivot
    hb₀ hU le_rfl hs (sourceRGZeroMomentumTest label) hM'
  change ‖(d.external.factorial : ℂ)⁻¹ * ∑ α, ∑' x, F α x *
    (∏ i, (sourceRGZeroMomentumTest label).jetValue i (α i) (x i))‖ ≤ _ at h
  have he (α : Fin d.external → JetLeg) :
      (∑' x, F α x * ∏ i, (sourceRGZeroMomentumTest label).jetValue i (α i) (x i)) =
        if α = w then ∑' x, F w x else 0 := by
    have hp (x : Fin d.external → ℤ × ℤ) :
        (∏ i, (sourceRGZeroMomentumTest label).jetValue i (α i) (x i)) =
          if α = w then 1 else 0 :=
      sourceRGZeroMomentumTest_prod label α x
    simp_rw [hp]
    by_cases hα : α = w
    · simp only [hα, ite_true, mul_one]
    · simp only [ite_eq_right hα, mul_zero, tsum_zero]
  have hsum : (∑ α : Fin d.external → JetLeg, ∑' x, F α x *
      (∏ i, (sourceRGZeroMomentumTest label).jetValue i (α i) (x i))) = ∑' x, F w x := by
    simp_rw [he]
    simp
  rw [hsum] at h
  simp only [norm_mul, norm_inv, Complex.norm_natCast, sourceRGZeroMomentumTest_mass,
    Finset.prod_const_one, one_pow, one_mul, mul_one] at h
  simpa only [div_eq_mul_inv, mul_comm] using h

end TiltedIsing.Impl.RG
