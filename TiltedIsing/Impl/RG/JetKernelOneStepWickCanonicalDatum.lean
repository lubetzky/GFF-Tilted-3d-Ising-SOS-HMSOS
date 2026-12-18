-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickDatumClasses
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
public import TiltedIsing.Impl.RG.JetKernelOneStepWickIntegrationClasses
import Mathlib.Tactic

/-! # All input replacements for an actual shell contraction -/

public section
open Classical
open scoped ContDiff BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Compact support in a Euclidean ball strictly within the chart
implies that the symbol vanishes on all chart faces. -/
theorem jetWick_chart_boundary_zero_of_support
    {R : ℝ} (hR : R < Real.pi) (F : ℝ × ℝ → ℂ)
    (hF : ∀ q : ℂ, F (q.re, q.im) ≠ 0 → ‖q‖ ≤ R)
    (u : Fin 2 → ℝ) (hu : ∃ i, 1 / 2 ≤ |u i|) :
    infraredUnitChart F u = 0 := by
  by_contra hne
  let q : ℂ := ⟨2 * Real.pi * u 0, 2 * Real.pi * u 1⟩
  have hq : ‖q‖ ≤ R := hF q hne
  obtain ⟨i, hi⟩ := hu
  have hp : Real.pi ≤ |2 * Real.pi * u i| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le]
  have hpi : Real.pi ≤ ‖q‖ := by
    fin_cases i
    · exact hp.trans (Complex.abs_re_le_norm q)
    · exact hp.trans (Complex.abs_im_le_norm q)
  exact hR.not_ge (hpi.trans hq)

/-- Each complete color datum respects the full low forms on finite
input kernels. The shell supplies the Fourier representation and Gram
and line data. The proof uses the positive pinned mass for each
switch of representative. -/
theorem jetWickCanonicalDatum_lowEquivalent
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} {R : ℝ} (hR : R < Real.pi)
    (F : Fin 2 → ℝ × ℝ → ℂ)
    (hF : ∀ w, ContDiff ℝ ∞ (F w))
    (hsupp : ∀ w (q : ℂ), F w (q.re, q.im) ≠ 0 → ‖q‖ ≤ R)
    {κ ρ s c₁ cΓ : ℝ} (hρ : 0 < ρ)
    (S : JetKernelTreeShellControl (jetKernelOneStepShellPairingData p
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w)))) κ s c₁ cΓ)
    (d : JetKernelOneStepColorDatum (r + 1))
    (K L : Fin (r + 1) → JetKernel p)
    (hK : ∀ i, (K i).FiniteAt κ ρ s) (hL : ∀ i, (L i).FiniteAt κ ρ s)
    (hKL : ∀ i, (K i).LowEquivalent R (L i)) :
    let g := jetKernelOneStepShellPairingData p
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w)))
    (JetKernel.oneStepColorContraction g (r + 1) d K).LowEquivalent R
      (JetKernel.oneStepColorContraction g (r + 1) d L) := by
  intro g
  let f := fun w => jetShellInverseDensity 1 (F w)
  letI := S.normedGroup
  letI := S.innerSpace
  have hshell : JetCanonicalShellBounds S.gramSpace g κ s c₁ cΓ :=
    ⟨S.left, S.right, S.gram, S.left_bound, S.right_bound, S.line_summable, S.line_bound⟩
  have hsumm := jetShellMultiplierJets_summable_of_shellBounds f S.gramSpace S.kappa_nonneg hshell
  have hf (w : Fin 2) : Continuous (f w) := by
    unfold f jetShellInverseDensity
    exact continuous_const.mul ((hF w).continuous.comp (by fun_prop))
  have hs (w : Fin 2) (q : ℂ) (hq : f w q ≠ 0) : ‖q‖ ≤ R :=
    hsupp w q (by intro h; exact hq (by simp [f, jetShellInverseDensity, h]))
  have slices : JetShellSlicesAt R f := fun α β m x =>
    jetKernelOneStep_multiplier_pairing_low R f hf hs hsumm α β m x
  let B (l : JetLeg) := Real.sqrt (cΓ * s) * s ^ l.2.order
  let C₀ : ℝ := (∑ l, B l) ^ 2
  have hB (l : JetLeg) : 0 ≤ B l := by
    exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg S.scale_pos.le _)
  have hBle (l : JetLeg) : B l ≤ ∑ l', B l' :=
    Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ l)
  have hcov (l m : JetLeg × (ℤ × ℤ)) : ‖g.value l m‖ ≤ C₀ := by
    rw [S.gram]
    refine (norm_inner_le_norm (S.left l) (S.right m)).trans ?_
    change _ ≤ (∑ l, B l) ^ 2
    rw [pow_two]
    exact mul_le_mul ((S.left_bound l).trans (hBle l.1)) ((S.right_bound m).trans (hBle m.1))
      (norm_nonneg _) (Finset.sum_nonneg (fun j _ => hB j))
  let V (t : Finset (Fin (r + 1))) (i : Fin (r + 1)) :=
    if i ∈ t then L i else K i
  have hV (t : Finset (Fin (r + 1))) (i : Fin (r + 1)) : (V t i).FiniteAt κ ρ s := by
    by_cases hi : i ∈ t <;> simp [V, hi, hK, hL]
  have hstep (t : Finset (Fin (r + 1))) (i : Fin (r + 1)) (hi : i ∉ t) :
      (JetKernel.oneStepColorContraction g (r + 1) d (V t)).LowEquivalent R
        (JetKernel.oneStepColorContraction g (r + 1) d (V (insert i t))) := by
    refine JetKernel.oneStepColorContraction_lowEquivalent_update_of_pinned hR.le F hF
      (fun w => jetWick_chart_boundary_zero_of_support hR (F w) (hsupp w))
      hsupp (fun m w => hsumm _ m w) slices d i (V t) (V (insert i t))
      (fun j hj => by simp [V, hj]) (by simpa [V, hi] using hKL i)
      C₀ (sq_nonneg _) hcov ?_
    intro W hW T hT
    have hW' : ∀ j, (W j).FiniteAt κ ρ s := by
      rcases (Finset.mem_insert.mp hW) with eq | hmem
      · subst W
        exact hV t
      · have eq := Finset.mem_singleton.mp hmem
        subst W
        exact hV (insert i t)
    exact jetWickPhysical_pinned_majorant_summable d g S.left S.right κ ρ s c₁ cΓ T hρ
      S.kappa_nonneg S.scale_pos S.line_pos.le S.gram_pos hT S.gram S.left_bound S.right_bound
      S.line_summable S.line_bound W hW'
  have hall (t : Finset (Fin (r + 1))) :
      (JetKernel.oneStepColorContraction g (r + 1) d K).LowEquivalent R
        (JetKernel.oneStepColorContraction g (r + 1) d (V t)) := by
    induction t using Finset.induction_on with
    | empty => simp [V, JetKernel.LowEquivalent]
    | @insert i t hi ih =>
      intro n φ hφ
      exact (ih n φ hφ).trans (hstep t i hi n φ hφ)
  simpa [V] using hall Finset.univ

end TiltedIsing.Impl.RG
