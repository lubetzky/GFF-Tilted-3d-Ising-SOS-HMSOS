-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceContractedSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Propagation of source-disc values on the actual raw recursion -/

public section

namespace TiltedIsing.Impl.RG

private theorem sourceDiscMass_tsum_sub_le {I : Type*} {R : ℝ} {f df : I → ℂ → ℂ}
    (H : HmsosSampledSourceDiscMass R f df) (hR : 0 < R)
    (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) R) :
    ‖(∑' i, f i t) - (∑' i, f i 0)‖ ≤ (∑' i, H.mass i) * ‖t‖ := by
  have hd (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) R) :
      ‖∑' i, df i w‖ ≤ ∑' i, H.mass i := by
    have hs := H.summable.of_nonneg_of_le (fun i => norm_nonneg (df i w))
      (fun i => H.derivative_bound i w hw)
    exact (norm_tsum_le_tsum_norm hs).trans
      (hs.tsum_le_tsum (fun i => H.derivative_bound i w hw) H.summable)
  simpa only [sub_zero] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (H.hasDerivAt_tsum hR w hw).hasDerivWithinAt)
    hd (convex_ball (0 : ℂ) R) (Metric.mem_ball_self hR) ht

private theorem sourceDiscMass_nested_tsum_sub_le {I : Type*} {J : I → Type*}
    {R : ℝ} {f df : (i : I) → J i → ℂ → ℂ}
    (H : HmsosSampledSourceDiscMass R (fun z : Σ i, J i => f z.1 z.2)
      (fun z : Σ i, J i => df z.1 z.2))
    (hR : 0 < R) (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) R) :
    ‖(∑' i, ∑' j, f i j t) - (∑' i, ∑' j, f i j 0)‖ ≤ (∑' i, H.mass i) * ‖t‖ := by
  have hd (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) R) :
      ‖∑' i, ∑' j, df i j w‖ ≤ ∑' i, H.mass i := by
    have hs := H.summable.of_nonneg_of_le (fun i => norm_nonneg (df i.1 i.2 w))
      (fun i => H.derivative_bound i w hw)
    rw [← hs.of_norm.tsum_sigma]
    exact (norm_tsum_le_tsum_norm hs).trans
      (hs.tsum_le_tsum (fun i => H.derivative_bound i w hw) H.summable)
  simpa only [sub_zero] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (H.hasDerivAt_tsum_sigma hR w hw).hasDerivWithinAt)
    hd (convex_ball (0 : ℂ) R) (Metric.mem_ball_self hR) ht

/-- The zero-source-subtracted self and branching sums transport a source
value bound to the successor coefficient on the same disc. The output
vanishes at least linearly in the source amplitude, with the exact field
normalization and the two absolute contraction masses. This estimate is
for the literal sourced recursion on its ordinary input
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgPhysicalSourceFieldDifference_succ_value_le_of_signedDiscMass
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (j n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (h₀ : δ₀ 0 = fun _ _ _ => 0)
    {R A : ℝ} (hR : 0 < R) :
    let δ := sourceRGSourceFieldDifference D shells H V₀ δ₀ j
    let V := (sourceRGSourceFreeInput D shells H V₀ j).value
    let G (t : ℂ) := sourceRGRawAdd V (δ (t • a))
    let U (t : ℂ) : SourceRGRawKernel := fun m b y => deriv (fun z => G z m b y) t
    (∀ t ∈ Metric.ball (0 : ℂ) R, ‖δ (t • a) n α x‖ ≤ A * ‖t‖) →
    ∀ (hself : HmsosSampledSourceDiscMass R
        (fun z : JetKernelOneStepCanonicalSelfIndex => fun t =>
          sourceRGRawColorContraction (sourceRGPairing D shells j) 1 z.datum (fun _ => G t) n α x)
        (fun z t => sourceRGRawColorContraction (sourceRGPairing D shells j) 1 z.datum
          (fun _ => U t) n α x))
      (hbranch : HmsosSampledSourceDiscMass R
        (fun z : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) => fun t =>
          (Nat.factorial (z.1 + 2) : ℂ)⁻¹ *
            sourceRGRawColorContraction (sourceRGPairing D shells j) (z.1 + 2) z.2 (fun _ => G t) n α x)
        (fun z t => (Nat.factorial (z.1 + 2) : ℂ)⁻¹ * ∑ i : Fin (z.1 + 2),
          sourceRGRawColorContraction (sourceRGPairing D shells j) (z.1 + 2) z.2
            (Function.update (fun _ => G t) i (U t)) n α x)),
    ∀ t ∈ Metric.ball (0 : ℂ) R,
      ‖sourceRGSourceFieldDifference D shells H V₀ δ₀ (j + 1) (t • a) n α x‖ ≤
        (‖(H.normalization j)⁻¹‖ ^ (n / 2) *
          (A + ((∑' i, hself.mass i) + ∑' i, hbranch.mass i))) * ‖t‖ := by
  intro δ V G U hδ hself hbranch t ht
  have hG₀ : G 0 = V := by
    funext m b y
    simp only [G, zero_smul, δ, sourceRGSourceFieldDifference_zero D shells H V₀ δ₀ h₀ j,
      sourceRGRawAdd, add_zero]
  have hself' := sourceDiscMass_tsum_sub_le hself hR t ht
  have hbranch' := sourceDiscMass_nested_tsum_sub_le
    (f := fun (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) z =>
      (Nat.factorial (r + 2) : ℂ)⁻¹ *
        sourceRGRawColorContraction (sourceRGPairing D shells j) (r + 2) d (fun _ => G z) n α x)
    (df := fun (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) z =>
      (Nat.factorial (r + 2) : ℂ)⁻¹ * ∑ i : Fin (r + 2),
        sourceRGRawColorContraction (sourceRGPairing D shells j) (r + 2) d
          (Function.update (fun _ => G z) i (U z)) n α x) hbranch hR t ht
  rw [hG₀] at hself' hbranch'
  let g := sourceRGPairing D shells j
  let S (W : SourceRGRawKernel) := ∑' z : JetKernelOneStepCanonicalSelfIndex,
    sourceRGRawColorContraction g 1 z.datum (fun _ => W) n α x
  let T (W : SourceRGRawKernel) := ∑' r : ℕ, ∑' d : JetKernelOneStepColorDatum (r + 2),
    (Nat.factorial (r + 2) : ℂ)⁻¹ * sourceRGRawColorContraction g (r + 2) d (fun _ => W) n α x
  change ‖((H.normalization j)⁻¹ ^ (n / 2)) *
      ((G t n α x + S (G t) + T (G t)) - (V n α x + S V + T V))‖ ≤ _
  have he : (G t n α x + S (G t) + T (G t)) - (V n α x + S V + T V) =
      (δ (t • a) n α x + (S (G t) - S V)) + (T (G t) - T V) := by
    simp only [G, sourceRGRawAdd]
    abel
  rw [he, norm_mul, norm_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
  calc
    _ ≤ ‖δ (t • a) n α x‖ + ‖S (G t) - S V‖ + ‖T (G t) - T V‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ A * ‖t‖ + (∑' i, hself.mass i) * ‖t‖ + (∑' i, hbranch.mass i) * ‖t‖ :=
      add_le_add (add_le_add (hδ t ht) hself') hbranch'
    _ = _ := by ring

/-- The successor value bound with its two signed masses combined into
one nonnegative coefficient (Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgPhysicalSourceFieldDifference_succ_value_le_of_discMass
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (j n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (h₀ : δ₀ 0 = fun _ _ _ => 0)
    {R A : ℝ} (hR : 0 < R) :
    let δ := sourceRGSourceFieldDifference D shells H V₀ δ₀ j
    let V := (sourceRGSourceFreeInput D shells H V₀ j).value
    let G (t : ℂ) := sourceRGRawAdd V (δ (t • a))
    let U (t : ℂ) : SourceRGRawKernel := fun m b y => deriv (fun z => G z m b y) t
    (∀ t ∈ Metric.ball (0 : ℂ) R, ‖δ (t • a) n α x‖ ≤ A * ‖t‖) →
    HmsosSampledSourceContractedDiscMass (sourceRGPairing D shells j) G U R n α x →
    ∃ B ≥ 0, ∀ t ∈ Metric.ball (0 : ℂ) R,
      ‖sourceRGSourceFieldDifference D shells H V₀ δ₀ (j + 1) (t • a) n α x‖ ≤
        (‖(H.normalization j)⁻¹‖ ^ (n / 2) * (A + B)) * ‖t‖ := by
  intro δ V G U hδ hmass
  obtain ⟨⟨hself⟩, ⟨hbranch⟩⟩ := hmass
  let B := (∑' i, hself.mass i) + ∑' i, hbranch.mass i
  have hB : 0 ≤ B := add_nonneg
    (tsum_nonneg (hself.mass_nonneg hR))
    (tsum_nonneg (hbranch.mass_nonneg hR))
  refine ⟨B, hB, fun t ht => ?_⟩
  exact coefficientRgPhysicalSourceFieldDifference_succ_value_le_of_signedDiscMass
    D shells H V₀ δ₀ a j n α x h₀ hR hδ hself hbranch t ht

end TiltedIsing.Impl.RG
