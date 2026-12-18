-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearSplit
public import TiltedIsing.Impl.RG.JetKernelSymbolJets
import Mathlib.Tactic

/-! # The jet correction to marked bilinear localization -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The coefficient at the source removed by centering the positions of a
positive-order word. The physical zero-momentum subtraction retains this
coefficient in the remainder (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
noncomputable def sourceRGRawBilinearJetCorrection
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel)
    (l : Fin (d.family.words root).length → JetLeg)
    (y : Fin (d.family.words root).length → ℤ × ℤ) : ℂ :=
  if ((((l (b 0)).1.val % 2 = 0) ≠ ((l (b 1)).1.val % 2 = 0)) ∧ d.mask root l) ∧
      ((fun i => (l i).2) ≠ (fun _ => JetMultiIndex.zero) ∧ y = 0) then
    ∑' z, sourceRGRawMaskedInput d.family d.mask U root l z
  else 0

/-- Physical localization subtracts the coefficient at zero
quasi-particle momenta. Positive-order words are retained in full
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
noncomputable def sourceRGRawPhysicalBilinearWord
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel)
    (l : Fin (d.family.words root).length → JetLeg)
    (y : Fin (d.family.words root).length → ℤ × ℤ) : ℂ :=
  let K := sourceRGRawMaskedInput d.family d.mask U
  if (((l (b 0)).1.val % 2 = 0) ≠ ((l (b 1)).1.val % 2 = 0)) ∧ d.mask root l then
    K root l y -
      (if (fun i => (l i).2) = (fun _ => JetMultiIndex.zero) ∧ y = 0 then
        ∑' z, K root l z else 0)
  else 0

/-- The physical marked word splits into the centered word and the
positive-order coefficient at the source. This holds before contraction,
with the same color mask on both terms (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawPhysicalBilinearWord_eq
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length) (U : Fin (r + 1) → SourceRGRawKernel)
    (l : Fin (d.family.words root).length → JetLeg)
    (y : Fin (d.family.words root).length → ℤ × ℤ) :
    sourceRGRawPhysicalBilinearWord d root b U l y =
      sourceRGRawMixedBilinearWord d root b U l y +
        sourceRGRawBilinearJetCorrection d root b U l y := by
  by_cases hm : (((l (b 0)).1.val % 2 = 0) ≠ ((l (b 1)).1.val % 2 = 0)) ∧ d.mask root l
  · by_cases hj : (fun i => (l i).2) = (fun _ => JetMultiIndex.zero) <;>
      by_cases hy : y = 0 <;>
      simp [sourceRGRawPhysicalBilinearWord, sourceRGRawMixedBilinearWord,
        sourceRGRawBilinearJetCorrection, hm, hj, hy]
  · simp only [sourceRGRawPhysicalBilinearWord, sourceRGRawMixedBilinearWord,
      sourceRGRawBilinearJetCorrection, ite_eq_right hm, zero_add]
    rw [ite_eq_right (by exact fun h => hm h.1)]

/-- The correction at the source has a positive-order multiplier. Under
a common momentum dilation by a factor in [0,1] it gains at least one power
of that factor (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawBilinearJetCorrection_scaled_le
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length) (U : Fin (r + 1) → SourceRGRawKernel)
    (l : Fin (d.family.words root).length → JetLeg)
    (y : Fin (d.family.words root).length → ℤ × ℤ)
    (q : Fin (d.family.words root).length → ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    let J := sourceRGRawBilinearJetCorrection d root b U l y
    let α i := (l i).1
    let m i := (l i).2
    ‖J * jetWordMultiplier α m (fun i => t • q i)‖ ≤ t * ‖J * jetWordMultiplier α m q‖ := by
  intro J α m
  by_cases hm : m = (fun _ => JetMultiIndex.zero)
  · have hJ : J = 0 := by simp [J, sourceRGRawBilinearJetCorrection, show
        (fun i => (l i).2) = (fun _ => JetMultiIndex.zero) from hm]
    simp [hJ]
  · have horder : 0 < ∑ i, (m i).order := by
      by_contra! hz
      apply hm
      funext i
      apply Subtype.ext
      funext a
      have hi := (Finset.single_le_sum
        (f := fun j => (m j).order) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hz
      have ha := (Finset.single_le_sum
        (f := (m i).val) (fun j _ => Nat.zero_le _) (Finset.mem_univ a)).trans hi
      exact Nat.le_zero.mp ha
    rw [jetWordMultiplier_smul, ← mul_left_comm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ht]
    simpa only [pow_one] using
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht ht₁ horder) (norm_nonneg _)

/-- Concentrating the positive-order coefficient at the source costs no
additional weighted absolute mass. The estimate acts at each jet word, so
it preserves the derivative weights in the marked endpoint norm
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawBilinearJetCorrection_mass_le_of_summable
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length) (U : Fin (r + 1) → SourceRGRawKernel)
    (l : Fin (d.family.words root).length → JetLeg)
    (w : (Fin (d.family.words root).length → ℤ × ℤ) → ℝ)
    (hw : ∀ x, 1 ≤ w x) (hw₀ : w 0 = 1) (v : ℂ) :
    let K := sourceRGRawMaskedInput d.family d.mask U root l
    Summable (fun x => ‖v * K x‖ * w x) →
      (∑' x, ‖v * sourceRGRawBilinearJetCorrection d root b U l x‖ * w x) ≤
        ∑' x, ‖v * K x‖ * w x := by
  intro K hK
  have hle x : ‖v * K x‖ ≤ ‖v * K x‖ * w x :=
    le_mul_of_one_le_right (norm_nonneg _) (hw x)
  have h := hK.of_nonneg_of_le (fun x => norm_nonneg (v * K x)) hle
  by_cases hJ : ((((l (b 0)).1.val % 2 = 0) ≠ ((l (b 1)).1.val % 2 = 0)) ∧ d.mask root l) ∧
      (fun i => (l i).2) ≠ (fun _ => JetMultiIndex.zero)
  · have he x : ‖v * sourceRGRawBilinearJetCorrection d root b U l x‖ * w x =
        if x = 0 then ‖v * ∑' z, K z‖ else 0 := by
      by_cases hx : x = 0
      · subst x
        simp only [sourceRGRawBilinearJetCorrection, and_assoc] at hJ ⊢
        simp [K, hJ.1, hJ.2.1, hJ.2.2, hw₀]
      · simp [sourceRGRawBilinearJetCorrection, hx]
    simp_rw [he]
    rw [tsum_ite_eq, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum hle hK)
  · have he x : sourceRGRawBilinearJetCorrection d root b U l x = 0 := by
      unfold sourceRGRawBilinearJetCorrection
      exact ite_eq_right fun hx => hJ ⟨hx.1, hx.2.1⟩
    simp only [he, mul_zero, norm_zero, zero_mul, tsum_zero]
    exact tsum_nonneg (fun x => mul_nonneg (norm_nonneg _) (zero_le_one.trans (hw x)))

/-- Summing the concentration estimate over all jet labels preserves
the complete marked child mass, with the coefficient weight allowed to
depend on its jet order (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawBilinearJetCorrection_jointMass_le_of_summable
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length) (U : Fin (r + 1) → SourceRGRawKernel)
    (w : (Fin (d.family.words root).length → ℤ × ℤ) → ℝ)
    (hw : ∀ x, 1 ≤ w x) (hw₀ : w 0 = 1)
    (v : (Fin (d.family.words root).length → JetLeg) → ℂ) :
    let K (z : (Fin (d.family.words root).length → JetLeg) ×
        (Fin (d.family.words root).length → ℤ × ℤ)) :=
      ‖v z.1 * sourceRGRawMaskedInput d.family d.mask U root z.1 z.2‖ * w z.2
    let J (z : (Fin (d.family.words root).length → JetLeg) ×
        (Fin (d.family.words root).length → ℤ × ℤ)) :=
      ‖v z.1 * sourceRGRawBilinearJetCorrection d root b U z.1 z.2‖ * w z.2
    Summable K → Summable J ∧ ∑' z, J z ≤ ∑' z, K z := by
  intro K J hK
  have hK₀ (z) : 0 ≤ K z := mul_nonneg (norm_nonneg _) (zero_le_one.trans (hw z.2))
  have hJ₀ (z) : 0 ≤ J z := mul_nonneg (norm_nonneg _) (zero_le_one.trans (hw z.2))
  have hKprod := (summable_prod_of_nonneg hK₀).mp hK
  have hJfiber l : Summable (fun x => J (l, x)) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro x hx
    have hne : x ≠ 0 := fun h => hx (Finset.mem_singleton.mpr h)
    simp [J, sourceRGRawBilinearJetCorrection, hne]
  have hle l : (∑' x, J (l, x)) ≤ ∑' x, K (l, x) :=
    sourceRGRawBilinearJetCorrection_mass_le_of_summable d root b U l w hw hw₀ (v l) (hKprod.1 l)
  have hJs := hKprod.2.of_nonneg_of_le (fun l => tsum_nonneg fun x => hJ₀ (l, x)) hle
  have hJ : Summable J := (summable_prod_of_nonneg hJ₀).mpr ⟨hJfiber, hJs⟩
  refine ⟨hJ, ?_⟩
  rw [hJ.tsum_prod, hK.tsum_prod]
  exact hJs.tsum_le_tsum hle hKprod.2

/-- In the signed contraction the physical remainder consists of the
position-centered part and the jet correction. The absolute convergence
premises concern the actual internal assignment series in the two slots
of the sum (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawPhysicalBilinear_contraction_split_of_summable
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    let K := sourceRGRawMaskedInput d.family d.mask U
    let P := sourceRGRawPhysicalBilinearWord d root b U
    let W := sourceRGRawMixedBilinearWord d root b U
    let J := sourceRGRawBilinearJetCorrection d root b U
    let term (Y : (Fin (d.family.words root).length → JetLeg) →
        (Fin (d.family.words root).length → ℤ × ℤ) → ℂ)
        (π : Equiv.Perm (Fin d.external)) (z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) :=
      jetKernelOneStepInputProduct d.family (Function.update K root Y)
        (jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)) *
      renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g.value z)
    (∀ π, Summable (term W π)) → (∀ π, Summable (term J π)) →
    jetKernelOneStepAlternatingContraction d.family g.value (Function.update K root P) α x =
      jetKernelOneStepAlternatingContraction d.family g.value (Function.update K root W) α x +
      jetKernelOneStepAlternatingContraction d.family g.value (Function.update K root J) α x := by
  intro K P W J term hW hJ
  have hP : P = W + J := by
    funext l y
    exact sourceRGRawPhysicalBilinearWord_eq d root b U l y
  rw [hP]
  exact jetKernelOneStepAlternatingContraction_update_add_of_summable
    (q := d.pairs) (n := d.external) d.family g.value K root W J α x hW hJ

end TiltedIsing.Impl.RG
