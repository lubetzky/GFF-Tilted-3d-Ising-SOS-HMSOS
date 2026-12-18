-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceFiniteContractions
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceSpatialBound
import TiltedIsing.Impl.RG.JetKernelOneStepCovariance

/-! # Analyticity of the actual reference color terms on a scalar disc

Lemma 5.22 [`lem:reference-history-derivatives`]. The absolute spatial estimate applies to the exact
signed contraction, including the input colors, output alternation,
and Fourier translation character. The radius comes from the common
shell and kernel bounds on the path.
-/

public section

namespace TiltedIsing.Impl.RG

open Classical Metric
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- A selected coefficient of the actual reference step is analytic
along a complex path whose incoming coefficients are analytic. The
absolute internal-position bound follows from the primitive shell
control and incoming chart norms on the surrounding circle. -/
theorem coefficientRgReferenceColorContraction_analytic_of_shellControl
    (D : AdaptedInfraredCutoffData) (k : ℕ) {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1))
    (K : ℂ → Fin (r + 1) → JetKernel D.shell.p) (z : ℂ → ℕ → ℂ)
    (c : ℂ) {R κ ρ s c₁ cΓ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hs : 0 < s)
    (hz : ∀ u ∈ closedBall c R, AnalyticAt ℂ (fun t => z t k) u ∧ ‖z u k‖ < 1)
    (hcoeff : ∀ u ∈ closedBall c R, ∀ i a x,
      AnalyticAt ℂ (fun t => (K t i).value (d.family.words i).length a x) u)
    (M : Fin (r + 1) → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hK : ∀ u ∈ sphere c R, ∀ i, (K u i).normAt κ ρ s ≤ ENNReal.ofReal (M i))
    (hS : ∀ u ∈ sphere c R, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D (z u) true k)) κ s c₁ cΓ))
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    let g (u : ℂ) := sourceRGShellPairing D (criticalComplexShells D (z u) true k)
    AnalyticOnNhd ℂ
      (fun u => (JetKernel.oneStepColorContraction (g u) (r + 1) d (K u)).value d.external α x)
      (ball c (R / 2)) := by
  intro g
  let F (u : ℂ) := jetKernelOneStepMaskedInput d.family d.mask (K u)
  let heven := fun i => (d.length i).symm ▸ d.even i
  let pin : Fin d.external := ⟨0, by have hh := d.nonconstant; change 2 ≤ d.external at hh; omega⟩
  have hKanalytic (u : ℂ) (hu : u ∈ closedBall c R) (i : Fin (r + 1)) (a y) :
      AnalyticAt ℂ (fun t => F t i a y) u := by
    unfold F jetKernelOneStepMaskedInput
    split_ifs
    · exact hcoeff u hu i a y
    · exact analyticAt_const
  have hpinned (a : Fin d.external → JetLeg) (y : Fin d.external → ℤ × ℤ)
      (hy : y pin = 0) :
      AnalyticOnNhd ℂ (fun u => jetKernelOneStepContraction d.family (g u).value (F u) a y)
        (ball c (R / 2)) := by
    obtain ⟨B, hB⟩ :=
      coefficientRgReferenceWick_sum_le_of_shellControl d κ ρ s c₁ cΓ hρ hs a y hy M hM
    exact coefficientRgReferenceContraction_analytic_of_circle D k d.family heven a y F z c
      (B := B) hR hz hKanalytic (fun u hu T => hB (g u) (hS u hu).some (K u) (hK u hu) T)
  have hraw (a : Fin d.external → JetLeg) (y : Fin d.external → ℤ × ℤ) :
      AnalyticOnNhd ℂ (fun u => jetKernelOneStepContraction d.family (g u).value (F u) a y)
        (ball c (R / 2)) := by
    let t := y pin
    let y₀ : Fin d.external → ℤ × ℤ := fun i => y i - t
    have heq (u : ℂ) :
        jetKernelOneStepContraction d.family (g u).value (F u) a y =
          jetKernelOneStepContraction d.family (g u).value (F u) a y₀ *
            renormalizedLatticeCharacter (jetWordMomentum D.shell.p a) t := by
      have ht := jetKernelOneStepContraction_translate d.family heven (g u).value t
        (fun l => renormalizedLatticeCharacter
          (infraredSignedMomentum l.1 (D.shell.p (infraredLabelFlavor l.1))) t)
        ((g u).translate t)
        ((g u).phase t)
        (F u) (fun i b v => by
          simpa only [jetWordMomentum, renormalizedLatticeCharacter_sum] using
            jetKernelOneStepMaskedInput_translate d.family d.mask (K u) i b v t)
        a y₀
      simpa only [y₀, sub_add_cancel, jetWordMomentum, renormalizedLatticeCharacter_sum] using! ht
    intro u hu
    rw [funext heq]
    exact (hpinned a y₀ (sub_self t) u hu).mul analyticAt_const
  intro u hu
  simp only [JetKernel.oneStepColorContraction_value, jetKernelOneStepAlternatingContraction,
    jetKernelOneStepAlternating, jetKernelOneStepNormalizedContraction]
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_sum
  intro π _
  exact analyticAt_const.mul (analyticAt_const.mul (hraw (α ∘ π) (x ∘ π) u hu))

end TiltedIsing.Impl.RG
