-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredSpatial
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedPhase
import Mathlib.Tactic

/-! # Absolute convergence of tested complete source data -/

public section

namespace TiltedIsing.Impl.RG

open scoped InnerProductSpace

/-- The full, unalternated Wick test at fixed Fourier frequencies is
absolutely summable on any injectively selected set of configurations
when the anchored complete majorant is summable (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCompleteTest_summable_of_anchoredMajorant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (A B : JetLeg × (ℤ × ℤ) → H) {R κ s : ℝ}
    (hR : 0 ≤ R) (hκ : 0 ≤ κ) (hs : 0 < s)
    (hgram : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ R) (hB : ∀ l, ‖B l‖ ≤ R)
    (hmajor : Summable (jetKernelOneStepCompleteMajorant a g K R
      (fun _ x => sourceAnchoredAreaWeight κ s 0 x)))
    {ι : Type*} (e : ι → Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (he : Function.Injective e) (c : ℂ) (k : Fin n → ℂ) :
    Summable (fun i => ‖c * (jetKernelOneStepInputProduct a K (e i) *
      (Complex.exp (Complex.I * (sourceRGRetainedTestAngle (e i ∘ sourceRetainedBlock q n) k : ℂ)) *
        renormalizedVertexCumulant a (fun f j =>
          g (e i (sourceBlackBlock q n f)) (e i (sourceWhiteBlock q n j)))))‖) := by
  apply ((hmajor.comp_injective he).mul_left (‖c‖ * s ^ 2)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro i
  let z := e i
  let C : Matrix (Fin q) (Fin q) ℂ := fun f j =>
    g (z (sourceBlackBlock q n f)) (z (sourceWhiteBlock q n j))
  let M := jetKernelOneStepWickMajorant a C R
  have hM := jetKernelOneStep_cumulant_le_majorant a heven C
    (fun f => A (z (sourceBlackBlock q n f)))
    (fun j => B (z (sourceWhiteBlock q n j))) R hR
    (fun _ _ => hgram _ _) (fun _ => hA _) (fun _ => hB _)
  have hw (x : Fin n → ℤ × ℤ) : 1 ≤ s ^ 2 * sourceAnchoredAreaWeight κ s 0 x := by
    unfold sourceAnchoredAreaWeight jetPositionWeight
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]
    exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  have hphase : ‖Complex.exp (Complex.I *
      (sourceRGRetainedTestAngle (z ∘ sourceRetainedBlock q n) k : ℂ))‖ = 1 :=
    Complex.norm_exp_I_mul_ofReal _
  change ‖c * (jetKernelOneStepInputProduct a K z * (_ * renormalizedVertexCumulant a C))‖
    ≤ (‖c‖ * s ^ 2) * jetKernelOneStepCompleteMajorant a g K R
      (fun _ x => sourceAnchoredAreaWeight κ s 0 x) z
  rw [norm_mul, norm_mul, norm_mul, hphase, one_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM (norm_nonneg _))
    (norm_nonneg _)).trans ?_
  unfold jetKernelOneStepCompleteMajorant
  change ‖c‖ * (‖jetKernelOneStepInputProduct a K z‖ * M) ≤
    (‖c‖ * s ^ 2) * (sourceAnchoredAreaWeight κ s 0
      (fun j => (z (sourceRetainedBlock q n j)).2) * ‖jetKernelOneStepInputProduct a K z‖ * M)
  calc
    _ = (‖c‖ * (‖jetKernelOneStepInputProduct a K z‖ * M)) * 1 := (mul_one _).symm
    _ ≤ (‖c‖ * (‖jetKernelOneStepInputProduct a K z‖ * M)) *
        (s ^ 2 * sourceAnchoredAreaWeight κ s 0 (fun j => (z (sourceRetainedBlock q n j)).2)) :=
      mul_le_mul_of_nonneg_left (hw _) (mul_nonneg (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hM)))
    _ = _ := by ring

end TiltedIsing.Impl.RG
