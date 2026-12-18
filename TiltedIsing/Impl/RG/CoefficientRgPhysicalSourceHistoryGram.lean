-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredHistory
import Mathlib.Tactic

/-! # Uniform residual Gram cost for a centered source history -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The Gram product of a physical residual minor is bounded by one shell
factor per surviving pair and by the exact jet-order powers. This estimate
holds at every choice of sites, so the same budget applies after centering
either marked leg (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelTreeShellControl.residualGramWeight_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) {q r : ℕ}
    (a d : Fin q → JetLeg × (ℤ × ℤ)) (h : ContractionHistory q r) :
    let :=  G.normedGroup
    firstTreeResidualGramWeight (G.left ∘ a) (G.right ∘ d) h ≤
      (cΓ * s) ^ (q - r) *
        s ^ ((∑ i, (a (contractionResidualBlack h i)).1.2.order) +
          ∑ i, (d (contractionResidualWhite h i)).1.2.order) := by
  let :=  G.normedGroup
  let :=  G.innerSpace
  let A i := (a (contractionResidualBlack h i)).1.2.order
  let B i := (d (contractionResidualWhite h i)).1.2.order
  let M := Real.sqrt (cΓ * s)
  have hpow (f : Fin (q - r) → ℕ) :
      (∏ i, M * s ^ (f i)) = M ^ (q - r) * s ^ (∑ i, f i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    simp
  have hM : M * M = cΓ * s := by
    rw [← pow_two]
    exact Real.sq_sqrt (mul_nonneg G.gram_pos.le G.scale_pos.le)
  calc
    _ ≤ (∏ i, M * s ^ A i) * (∏ i, M * s ^ B i) := by
      unfold firstTreeResidualGramWeight
      apply mul_le_mul
      · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun i _ => G.left_bound (a (contractionResidualBlack h i)))
      · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun i _ => G.right_bound (d (contractionResidualWhite h i)))
      · exact Finset.prod_nonneg fun _ _ => norm_nonneg _
      · exact Finset.prod_nonneg fun _ _ =>
          mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg G.scale_pos.le _)
    _ = _ := by
      rw [hpow, hpow, mul_mul_mul_comm, ← mul_pow, hM, ← pow_add]

end TiltedIsing.Impl.RG
