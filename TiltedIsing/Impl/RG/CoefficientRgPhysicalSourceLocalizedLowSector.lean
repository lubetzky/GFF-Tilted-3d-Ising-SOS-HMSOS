-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLowSectorBound
import Mathlib.Tactic

/-! # Spectral bound for one localized marked Wick datum -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators Classical

/-- The original localized Wick coefficient tested against retained low
fields in one label sector. The centered color mass pays for the signed
position sum and the retained jet weights; the actual low fields enter
through their spectral masses (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.bilinearTest_lowSector_norm_le_of_centeredMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    {κ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel)
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀) {N : Fin (r + 1) → ℝ}
    (hU : CoefficientRgCenteredColorInputs d root pivot κ s b₀ U N)
    {R L M : ℝ} (hL : 1 ≤ L) (hR : R ≤ L * s)
    (φ : JetLowFamily R d.external) (label : Fin d.external → Fin 4)
    (hM : ∀ q : Fin d.external → ℂ, (∀ t, ‖q t‖ ≤ R) →
      Summable (sourceRGCenteredColorMass g κ s d root (b 0) (b 1) q U) ∧
        (∑' v, sourceRGCenteredColorMass g κ s d root (b 0) (b 1) q U v) ≤ M) :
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
    let V (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      renormalizedVertexCumulant a (fun f j => g.value
        (v (sourceBlackBlock d.pairs d.external f)) (v (sourceWhiteBlock d.pairs d.external j)))
    let Y (x : X) := x ∘ sourceRetainedBlock d.pairs d.external
    let order (α : A) (t : Fin d.external) := (α (sourceRetainedBlock d.pairs d.external t)).2
    let F (α : A) (x : X) :=
      if ((α i).1.val % 2 = 0 ∧ (α l).1.val % 2 ≠ 0 ∧
          d.mask root (fun j => α ((a.words root).get j))) ∧
          (fun t => (α (sourceRetainedBlock d.pairs d.external t)).1) = label then
        (K α (P x) - sourceBilinearLocal (K α) (P x)) *
          (J α (w α x) * V (z α x))
      else 0
    ‖∑ α, ∑' x, F α x * ∏ t, φ.jetValue t (label t, order α t) (Y x t)‖ ≤
      (L ^ (2 * d.external) * ((s ^ 2 * (d.external.factorial : ℝ)) * M)) *
        ∏ t, ∫ q, ‖(φ t (label t)).density q‖ ∂(φ t (label t)).spectralMeasure := by
  intro a i l X A z w P K J V Y order F
  obtain ⟨hcov, hOrd, hMark⟩ := hU.unweightedMasses_of_scale G.scale_pos hs₁ hb₀
  have hF (α : A) : Summable fun x => ‖F α x‖ := by
    by_cases hα : ((α i).1.val % 2 = 0 ∧ (α l).1.val % 2 ≠ 0 ∧
        d.mask root (fun j => α ((a.words root).get j))) ∧
        (fun t => (α (sourceRetainedBlock d.pairs d.external t)).1) = label
    · simpa only [F, ite_eq_left hα] using
        (d.bilinearTest_absolute_and_centered_of_shellControl
          g G hs₁ root b α hα.1.1 hα.1.2.1 hα.1.2.2 U 0 pivot hcov hOrd hMark).1
    · simp only [F, ite_eq_right hα, norm_zero, summable_zero]
  apply sourceRGRetainedLowSector_norm_le_of_scaledFourierBound G.scale_pos.le hL hR
    φ label order Y F hF
  intro q hq
  obtain ⟨hMq, hmass⟩ := hM q hq
  obtain ⟨-, hB⟩ := d.bilinearTest_fourierNorm_le_of_centeredMass
    g G hs₁ root b U q pivot hb₀ hU hMq
  let T (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
    Complex.exp (Complex.I *
      (sourceRGRetainedTestAngle (v ∘ sourceRetainedBlock d.pairs d.external) q : ℂ))
  let B (α : A) :=
    if (α i).1.val % 2 = 0 ∧ (α l).1.val % 2 ≠ 0 ∧
        d.mask root (fun j => α ((a.words root).get j)) then
      s ^ jetWordOrder (α ∘ sourceRetainedBlock d.pairs d.external) *
        ‖∑' x, (K α (P x) - sourceBilinearLocal (K α) (P x)) *
          (J α (w α x) * (T (z α x) * V (z α x)))‖
    else 0
  have hle (α : A) :
      s ^ jetWordOrder (fun t => (label t, order α t)) *
        ‖∑' x, F α x * Complex.exp (Complex.I *
          (sourceRGRetainedTestAngle (fun t => ((label t, order α t), Y x t)) q : ℂ))‖ ≤ B α := by
    let good := (α i).1.val % 2 = 0 ∧ (α l).1.val % 2 ≠ 0 ∧
      d.mask root (fun j => α ((a.words root).get j))
    let selected := (fun t => (α (sourceRetainedBlock d.pairs d.external t)).1) = label
    change _ ≤ if good then _ else 0
    by_cases hs : good ∧ selected
    · have he : (fun t => (label t, order α t)) =
          α ∘ sourceRetainedBlock d.pairs d.external := by
        funext t
        exact Prod.ext (congrFun hs.2 t).symm rfl
      have hphase (x : X) : Complex.exp (Complex.I *
          (sourceRGRetainedTestAngle (fun t => ((label t, order α t), Y x t)) q : ℂ)) =
          T (z α x) := by
        have hy : (fun t => ((label t, order α t), Y x t)) =
            z α x ∘ sourceRetainedBlock d.pairs d.external := by
          funext t
          exact Prod.ext (congrFun he t) rfl
        rw [hy]
      have hf (x : X) : F α x =
          (K α (P x) - sourceBilinearLocal (K α) (P x)) * (J α (w α x) * V (z α x)) := by
        change (if good ∧ selected then _ else 0) = _
        rw [ite_eq_left hs]
      rw [ite_eq_left hs.1, he]
      simp_rw [hf, hphase]
      apply le_of_eq
      congr 1
      apply congrArg norm
      apply tsum_congr
      intro x
      ac_rfl
    · have hf (x : X) : F α x = 0 := by
        change (if good ∧ selected then _ else 0) = _
        rw [ite_eq_right hs]
      simp_rw [hf, zero_mul, tsum_zero, norm_zero, mul_zero]
      split
      · exact mul_nonneg (pow_nonneg G.scale_pos.le _) (norm_nonneg _)
      · exact le_rfl
  calc
    _ ≤ ∑ α, B α := Finset.sum_le_sum fun α _ => hle α
    _ = ∑' α, B α := by rw [tsum_fintype]
    _ ≤ (s ^ 2 * (d.external.factorial : ℝ)) * ∑' v,
        sourceRGCenteredColorMass g κ s d root (b 0) (b 1) q U v := hB
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)

end TiltedIsing.Impl.RG
