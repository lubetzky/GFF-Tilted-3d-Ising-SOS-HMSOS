-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksInheritedDatumDerivative
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksDatumPath

import Mathlib.Tactic

/-! # Extra degree weight for a single selected contraction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- A kernel supported at one field degree changes its weighted norm by
exactly the weight ratio to that degree. The bound applies to the literal
kernel without a degree truncation. -/
private theorem normAt_mul_degree_of_supported {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ b s R : ℝ) (hR : 0 ≤ R) (m : ℕ)
    (hK : ∀ n, n ≠ m → ∀ a x, K.value n a x = 0) :
    K.normAt κ (b * R) s = ENNReal.ofReal (R ^ m) * K.normAt κ b s := by
  unfold JetKernel.normAt
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : n + 2 = m
  · rw [← hn, mul_pow, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hR _)]
    congr 2
    ring
  · have hz : K.degreeNorm κ s n = 0 := by
      unfold JetKernel.degreeNorm
      have he (a : Fin (n + 2) → JetLeg) : K.sectorNorm κ s (n + 1) a = 0 := by
        rw [K.sectorNorm_eq_at κ s (n + 1) a 0]
        simp only [hK (n + 2) hn, norm_zero, zero_mul, ENNReal.ofReal_zero, tsum_zero]
      simp only [he, tsum_zero, mul_zero]
    simp only [hz, mul_zero]

/-- A fixed selected contraction is continuous into the full pretrim
chart at a larger degree weight. The constant may depend on the datum's
external degree. Uniform mass is supplied separately by the tree majorant. -/
theorem exists_continuousFullDatum_with_degreeWeight
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1)) (ζ : ℂ) (hζ : ζ ≠ 0)
    (R : ℝ) (hR : 0 < R) :
    let P := coefficientRgPretrimParameters
      { Q with ρ := Q.ρ * R, rho_pos := mul_pos Q.rho_pos hR }
    ∃ M : ContinuousMultilinearMap ℂ (fun _ : Fin (r + 1) => JetKernelFiniteInputSpace p Q)
        (JetKernelTreeFullSpace p P),
      ∀ K, (M K).val = S.vertexNormalized Q a ζ K := by
  intro P
  let I := Fin (r + 1) → JetKernelFiniteInputSpace p Q
  let P₀ := coefficientRgPretrimParameters Q
  obtain ⟨M, hM⟩ := exists_continuousFullDatum Q S a ζ hζ
  have hn (K : I) : (M K).val.normAt P.κ P.ρ P.s =
      ENNReal.ofReal (R ^ a.external) * (M K).val.normAt P₀.κ P₀.ρ P₀.s := by
    change (M K).val.normAt P₀.κ (P₀.ρ * R) P₀.s = _
    apply normAt_mul_degree_of_supported _ _ _ _ _ hR.le
    intro n hne α x
    rw [hM, S.vertexNormalized_apply]
    unfold JetKernelOneStepColorDatum.external at hne
    simp [JetKernel.normalize, JetKernel.smul, JetKernel.oneStepColorContraction,
      JetKernel.oneStepMaskedContraction, JetKernel.oneStepSector, hne]
  let L : MultilinearMap ℂ (fun _ : Fin (r + 1) => JetKernelFiniteInputSpace p Q)
      (JetKernelTreeFullSpace p P) :=
    { toFun := fun K => ⟨(M K).val, (hn K).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (M K).property)⟩
      map_update_add' := fun K i X Y =>
        Subtype.ext (congrArg (fun W : JetKernelTreeFullSpace p P₀ => W.val) (M.map_update_add K i X Y))
      map_update_smul' := fun K i c X =>
        Subtype.ext (congrArg (fun W : JetKernelTreeFullSpace p P₀ => W.val) (M.map_update_smul K i c X)) }
  refine ⟨L.mkContinuous (R ^ a.external * ‖M‖) ?_, fun K => hM K⟩
  intro K
  change ((M K).val.normAt P.κ P.ρ P.s).toReal ≤ _
  rw [hn K, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (M.le_opNorm K) (pow_nonneg hR.le _)

/-- The affine covariance and all ordered children may vary together in
the full pretrim chart with the same degree reserve as the unchanged carry. -/
theorem exists_differentiableOn_pencilDatum_with_degreeWeight
    {p : Fin 2 → ℝ × ℝ} {g dg : JetKernelOneStepPairingData p}
    (Q : JetKernelTreeNormParameters) {c₁ cΓ d : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (T : JetKernelTreeShellControl dg Q.κ Q.s (d * c₁) (d * cΓ))
    (hd : 0 < d) {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (ζ : ℂ) (hζ : ζ ≠ 0) (R : ℝ) (hR : 0 < R)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (U : Set E)
    (θ : E → ℂ) (K : E → Fin (r + 1) → JetKernelFiniteInputSpace p Q)
    (hθ : DifferentiableOn ℂ θ U) (hK : DifferentiableOn ℂ K U) :
    let P := coefficientRgPretrimParameters
      { Q with ρ := Q.ρ * R, rho_pos := mul_pos Q.rho_pos hR }
    ∃ F : E → JetKernelTreeFullSpace p P, DifferentiableOn ℂ F U ∧
      ∀ x, (F x).val = jetPropagatorMarkNormalizedDatum a g dg (fun i => (K x i).val) ζ (θ x) := by
  classical
  intro P
  let v := jetPropagatorMarkNodes d a.pairs
  have hM (j : Fin (a.pairs + 1)) :
      ∃ M : ContinuousMultilinearMap ℂ (fun _ : Fin (r + 1) => JetKernelFiniteInputSpace p Q)
          (JetKernelTreeFullSpace p P),
        ∀ L, (M L).val = (S.perturb T hd (v j)
          (jetPropagatorMarkNodes_norm_le d a.pairs hd j)).vertexNormalized Q a ζ L :=
    exists_continuousFullDatum_with_degreeWeight Q (S.perturb T hd (v j)
      (jetPropagatorMarkNodes_norm_le d a.pairs hd j)) a ζ hζ R hR
  choose M hM using hM
  let F (x : E) := ∑ j, (Lagrange.basis Finset.univ v j).eval (θ x) • M j (K x)
  refine ⟨F, ?_, ?_⟩
  · apply DifferentiableOn.fun_sum
    intro j _
    have hb := (Lagrange.basis Finset.univ v j).differentiable.comp_differentiableOn hθ
    have hm : Differentiable ℂ (M j) := fun x => ((M j).hasFDerivAt (x := x)).differentiableAt
    exact hb.smul (hm.comp_differentiableOn hK)
  · intro x
    change (∑ j, (Lagrange.basis Finset.univ v j).eval (θ x) • M j (K x)).val = _
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, hM]
    rw [jetPropagatorMarkNormalizedDatum_interpolation a g dg Q.κ Q.ρ Q.s c₁ cΓ d ζ S T hd
      Q.rho_pos (fun i => (K x i).val) (fun i => (K x i).property) (θ x)]
    apply Finset.sum_congr rfl
    intro j _
    rfl

end TiltedIsing.Impl.RG.Packet3
