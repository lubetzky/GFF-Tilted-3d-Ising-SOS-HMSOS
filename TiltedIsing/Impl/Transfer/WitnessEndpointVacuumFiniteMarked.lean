-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointVacuumLinearBound
import Mathlib.Tactic

/-! # Removing the marked smallness restriction from the scalar derivative -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- An arbitrary finite marked mass can be used for the derivative
at zero. Shrink the affine perturbation to the convergence disc,
then use the chain rule to undo the rescaling. Only the ordinary
mass determines the convergence factor in the bound
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sourceOnlyIncrement_linearBound_of_finiteMarkedRows
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (κ ρ s c₁ cΓ : ℝ) (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (V : JetKernel p) (Q : SourceRGRawKernel) (hρ : 0 < ρ) (hV : V.FiniteAt κ ρ s)
    (marked : (Σ k : ℕ, Fin (k + 2) → Bool) → ℝ) (hm : ∀ w, 0 ≤ marked w)
    (O M : ℝ) (hO : 0 ≤ O) (hM : 0 ≤ M)
    (hsmall : c₁ / cΓ * (O / 2) < 1) :
    let ordinary (w : Σ k : ℕ, Fin (k + 2) → Bool) :=
      (s ^ 2)⁻¹ * (V.maskedDegreeNorm κ s w.1 (jetKernelOneStepWordColorMask w.2)).toReal
    (∑' w, ENNReal.ofReal ((4 * Real.sqrt (cΓ * s)) ^ (w.1 + 2) * ordinary w)) ≤
      ENNReal.ofReal O →
    (∑' w, ENNReal.ofReal ((4 * Real.sqrt (cΓ * s)) ^ (w.1 + 2) * marked w)) ≤
      ENNReal.ofReal M →
    let W (j : ℕ) (d : SourceRGVacuumColorDatum (j + 1)) (i : Fin (j + 1))
        (z : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ)) :=
      (s ^ 2)⁻¹ * jetPositionWeight κ s (fun k => (z k).2) *
        ‖(s : ℂ) ^ jetWordOrder (fun k => (z k).1) *
          sourceRGRawMaskedInput d.family d.mask (fun _ => Q) i (fun k => (z k).1)
            (fun k => (z k).2)‖
    (∀ j d i, Summable (W j d i) ∧
      (∑' z, W j d i z) ≤ (d.degree i + 2).factorial * marked ⟨d.degree i, d.color i⟩) →
    ∃ b : ℂ, HasDerivAt
      (fun t : ℂ => sourceRGSourceOnlyIncrement g V.value (fun n a x => t * Q n a x)) b 0 ∧
      ‖b‖ ≤ s ^ 2 * M * (1 - c₁ / cΓ * (O / 2))⁻¹ := by
  intro ordinary hordinary hmarked W hMarked
  let lam := c₁ / cΓ
  have hmarg : 0 < 1 - lam * (O / 2) := sub_pos.mpr hsmall
  obtain ⟨ε,hε,hεm⟩ := exists_pos_mul_lt hmarg (lam * (M / 2))
  have hsmall' : c₁ / cΓ * ((O + ε * M) / 2) < 1 := by
    change lam * ((O + ε * M) / 2) < 1
    have he : lam * ((O + ε * M) / 2) =
        lam * (O / 2) + lam * (M / 2) * ε := by ring
    rw [he]
    linarith
  let marked' (w : Σ k : ℕ, Fin (k + 2) → Bool) := ε * marked w
  let Q' : SourceRGRawKernel := fun n a x => (ε : ℂ) * Q n a x
  have hm' (w) : 0 ≤ marked' w := mul_nonneg hε.le (hm w)
  have hmass' : (∑' w, ENNReal.ofReal ((4 * Real.sqrt (cΓ * s)) ^ (w.1 + 2) * marked' w)) ≤
      ENNReal.ofReal (ε * M) := by
    have he (w) : (4 * Real.sqrt (cΓ * s)) ^ (w.1 + 2) * marked' w =
        ε * ((4 * Real.sqrt (cΓ * s)) ^ (w.1 + 2) * marked w) := by unfold marked'; ring
    simp only [he, ENNReal.ofReal_mul hε.le, ENNReal.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hmarked bot_le
  obtain ⟨b,hb,hbM⟩ := witnessEndpoint_sourceOnlyIncrement_linearBound_of_inputRows
    g κ ρ s c₁ cΓ S V Q' hρ hV marked' hm' O (ε * M) hO (mul_nonneg hε.le hM) hsmall'
      hordinary hmass' (by
        intro j d i
        have he (z : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ)) :
            (s ^ 2)⁻¹ * jetPositionWeight κ s (fun k => (z k).2) *
              ‖(s : ℂ) ^ jetWordOrder (fun k => (z k).1) *
                sourceRGRawMaskedInput d.family d.mask (fun _ => Q') i (fun k => (z k).1)
                  (fun k => (z k).2)‖ = ε * W j d i z := by
          by_cases hz : d.mask i (fun k => (z k).1)
          · simp only [Q', W, sourceRGRawMaskedInput, hz, ite_true, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hε]
            ring
          · simp only [W, sourceRGRawMaskedInput, hz, ite_false, mul_zero, norm_zero]
        simp only [he]
        obtain ⟨hsumm,hbound⟩ := hMarked j d i
        refine ⟨hsumm.mul_left _, ?_⟩
        rw [tsum_mul_left]
        exact (mul_le_mul_of_nonneg_left hbound hε.le).trans_eq (by unfold marked'; ring))
  let e : ℂ := ε
  have he : e ≠ 0 := by
    change (ε : ℂ) ≠ 0
    exact_mod_cast hε.ne'
  have hlinear : HasDerivAt (fun t : ℂ => e⁻¹ * t) e⁻¹ 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℂ)).const_mul e⁻¹
  have hb₀ : HasDerivAt (fun t : ℂ => sourceRGSourceOnlyIncrement g V.value
      (fun n a x => t * Q' n a x)) b (e⁻¹ * 0) := by
    simpa only [mul_zero] using hb
  have hbc := hb₀.comp (0 : ℂ) hlinear
  refine ⟨b * e⁻¹, ?_, ?_⟩
  · convert hbc using 1
    funext t
    congr 1
    funext n a x
    change t * Q n a x = (e⁻¹ * t) * (e * Q n a x)
    field_simp
  · rw [norm_mul, norm_inv, show ‖e‖ = ε by
      exact (Complex.norm_real ε).trans (abs_of_pos hε)]
    apply (mul_le_mul_of_nonneg_right hbM (inv_nonneg.mpr hε.le)).trans_eq
    field_simp [hε.ne']

end TiltedIsing.Impl.Transfer
