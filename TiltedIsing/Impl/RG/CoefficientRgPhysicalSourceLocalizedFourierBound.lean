-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredFourierBound
import Mathlib.Tactic

/-! # The weighted Fourier bound on the localized marked color -/

public section

namespace TiltedIsing.Impl.RG

open scoped Classical

/-- At fixed complete degrees and a fixed Fourier test, the localized
bilinear pairing over all compatible labels is controlled by the
centered color mass. Its input masses come from the same weighted
child kernels used by the centered tree estimate
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.bilinearTest_fourierNorm_le_of_centeredMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    {κ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel) (k : Fin d.external → ℂ)
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀) {N : Fin (r + 1) → ℝ}
    (hU : CoefficientRgCenteredColorInputs d root pivot κ s b₀ U N)
    (hM : Summable (sourceRGCenteredColorMass g κ s d root (b 0) (b 1) k U)) :
    let a : GaussianOccurrenceFamily (Fin (r + 1)) (d.pairs + d.pairs + d.external) := d.family
    let i : Fin (d.pairs + d.pairs + d.external) := (a.words root).get (b 0)
    let l : Fin (d.pairs + d.pairs + d.external) := (a.words root).get (b 1)
    let X := Fin (d.pairs + d.pairs + d.external) → ℤ × ℤ
    let A := Fin (d.pairs + d.pairs + d.external) → JetLeg
    let z (α : A) (x : X) := fun j => (α j, x j)
    let w (α : A) (x : X) := sourceRGMarkedOccurrenceAssignment (z α x) i l 0
    let P (x : X) : Fin 2 → ℤ × ℤ := ![x i, x l]
    let K (α : A) (y : Fin 2 → ℤ × ℤ) := sourceRGRawMaskedInput a d.mask U root
      (fun j => α ((a.words root).get j)) (y ∘ b.symm)
    let J (α : A) (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      jetKernelOneStepDatumNormalization (q := d.pairs) (n := d.external) a *
        ∏ u ∈ Finset.univ.erase root, sourceRGRawMaskedInput a d.mask U u
          (fun j => α ((a.words u).get j)) (fun j => (v ((a.words u).get j)).2)
    let T (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      Complex.exp (Complex.I *
        (sourceRGRetainedTestAngle (v ∘ sourceRetainedBlock d.pairs d.external) k : ℂ))
    let V (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      renormalizedVertexCumulant a (fun f j => g.value
        (v (sourceBlackBlock d.pairs d.external f)) (v (sourceWhiteBlock d.pairs d.external j)))
    let B (α : A) :=
      if (α i).1.val % 2 = 0 ∧ (α l).1.val % 2 ≠ 0 ∧
          d.mask root (fun j => α ((a.words root).get j)) then
        s ^ jetWordOrder (α ∘ sourceRetainedBlock d.pairs d.external) *
          ‖∑' x, (K α (P x) - sourceBilinearLocal (K α) (P x)) *
            (J α (w α x) * (T (z α x) * V (z α x)))‖
      else 0
    Summable B ∧ (∑' α, B α) ≤ (s ^ 2 * (d.external.factorial : ℝ)) *
      ∑' v, sourceRGCenteredColorMass g κ s d root (b 0) (b 1) k U v := by
  intro a i l X A z w P K J T V B
  obtain ⟨hcov, hOrd, hMark⟩ := hU.unweightedMasses_of_scale G.scale_pos hs₁ hb₀
  let C (α : A) := s ^ jetWordOrder (α ∘ sourceRetainedBlock d.pairs d.external) *
    ‖∑' x, T (w α x) * sourceRGCenteredColorTerm g d root (b 0) (b 1) k U (z α x)‖
  have hC : Summable C ∧ (∑' α, C α) ≤ (s ^ 2 * (d.external.factorial : ℝ)) *
      ∑' v, sourceRGCenteredColorMass g κ s d root (b 0) (b 1) k U v :=
    (sourceRGCenteredColor_fourierNorm_le_of_summable g G.kappa_nonneg G.scale_pos
      d root (b 0) (b 1) k U hM).2
  have hC0 (α : A) : 0 ≤ C α := mul_nonneg (pow_nonneg G.scale_pos.le _) (norm_nonneg _)
  have hB (α : A) : 0 ≤ B α ∧ B α ≤ C α := by
    by_cases hα : (α i).1.val % 2 = 0 ∧ (α l).1.val % 2 ≠ 0 ∧
        d.mask root (fun j => α ((a.words root).get j))
    · have he := d.bilinearTest_tsum_eq_centeredColorTerm_of_shellControl
        g G hs₁ root b α hα.1 hα.2.1 hα.2.2 U k pivot hcov hOrd hMark
      have heq :
          (∑' x, (K α (P x) - sourceBilinearLocal (K α) (P x)) *
            (J α (w α x) * (T (z α x) * V (z α x)))) =
          ∑' x, T (w α x) * sourceRGCenteredColorTerm g d root (b 0) (b 1) k U (z α x) := he
      simp only [B, ite_eq_left hα, heq]
      exact ⟨hC0 α, le_rfl⟩
    · simp only [B, ite_eq_right hα, le_refl, true_and]
      exact hC0 α
  have hsum := hC.1.of_nonneg_of_le (fun α => (hB α).1) (fun α => (hB α).2)
  exact ⟨hsum, (hsum.tsum_le_tsum (fun α => (hB α).2) hC.1).trans hC.2⟩

end TiltedIsing.Impl.RG
