-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalKernelGram
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic

/-! # Add the actual family kernel and section Gram on one carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open scoped InnerProductSpace ComplexInnerProductSpace

/-- Combine the oriented first-step family kernel with a section correction
Gram on the same finite endpoint carrier. Endpoint phases stay explicit;
the direct sum adds the two vector costs without a matrix-size factor. -/
theorem uvPrincipalKernel_addSectionGram
    {ι : Type*} {C : FirstStepFamilyGramConstants}
    (D : FirstStepFamilyCovariance ι C) (member : ι) {m : ℕ}
    {a : ℝ} (ha : 0 < a) (x z : Fin m → ℤ × ℤ)
    (phaseLeft phaseRight : Fin m → ℂ)
    (base correction : Matrix (Fin m) (Fin m) ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U V : Fin m → H) {u v : ℝ}
    (hbase : ∀ i j, base i j =
      phaseLeft i * D.kernel member (x i-z j) * phaseRight j)
    (hcorrection : ∀ i j, correction i j = inner ℂ (U i) (V j))
    (hphaseLeft : ∀ i, ‖phaseLeft i‖ ≤ 1)
    (hphaseRight : ∀ j, ‖phaseRight j‖ ≤ 1)
    (hU : ∀ i, ‖U i‖ ≤ u) (hV : ∀ j, ‖V j‖ ≤ v) :
    ∃ F G : Fin m → WithLp 2 (CorrectGramSpace × H),
      (∀ i j, (base+correction) i j = inner ℂ (F i) (G j)) ∧
      (∀ i, ‖F i‖ ≤ C.ordinaryMass/a + u) ∧
      (∀ j, ‖G j‖ ≤ Real.sqrt (1+a^2) + v) := by
  classical
  obtain ⟨F₀,G₀,hkernel,hF₀,hG₀⟩ :=
    uvPrincipalFamilyKernel_orientedGram D member ha x z
  let F (i : Fin m) : WithLp 2 (CorrectGramSpace × H) :=
    WithLp.toLp 2 ((star (phaseLeft i)) • F₀ i, U i)
  let G (j : Fin m) : WithLp 2 (CorrectGramSpace × H) :=
    WithLp.toLp 2 ((phaseRight j) • G₀ j, V j)
  have hpair (p : CorrectGramSpace) (q : H) :
      ‖(WithLp.toLp 2 (p,q) : WithLp 2 (CorrectGramSpace × H))‖ ≤ ‖p‖+‖q‖ := by
    rw [WithLp.prod_norm_eq_of_L2, Real.sqrt_le_iff]
    change 0 ≤ ‖p‖+‖q‖ ∧ ‖p‖^2+‖q‖^2 ≤ (‖p‖+‖q‖)^2
    exact ⟨by positivity, by nlinarith [mul_nonneg (norm_nonneg p) (norm_nonneg q)]⟩
  refine ⟨F,G,?_,?_,?_⟩
  · intro i j
    change base i j + correction i j =
      inner ℂ (WithLp.toLp 2 ((star (phaseLeft i)) • F₀ i,U i))
        (WithLp.toLp 2 ((phaseRight j) • G₀ j,V j))
    rw [WithLp.prod_inner_apply, hbase i j, hcorrection i j]
    simp only [inner_smul_left, inner_smul_right]
    simp only [starRingEnd_apply, star_star]
    rw [hkernel i j]
    ring
  · intro i
    calc
      ‖F i‖ ≤ ‖(star (phaseLeft i)) • F₀ i‖ + ‖U i‖ := hpair _ _
      _ ≤ C.ordinaryMass/a + u := by
        rw [norm_smul, norm_star]
        exact add_le_add
          ((mul_le_of_le_one_left (norm_nonneg (F₀ i)) (hphaseLeft i)).trans (hF₀ i))
          (hU i)
  · intro j
    calc
      ‖G j‖ ≤ ‖(phaseRight j) • G₀ j‖ + ‖V j‖ := hpair _ _
      _ ≤ Real.sqrt (1+a^2) + v := by
        rw [norm_smul]
        exact add_le_add
          ((mul_le_of_le_one_left (norm_nonneg (G₀ j)) (hphaseRight j)).trans (hG₀ j))
          (hV j)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

