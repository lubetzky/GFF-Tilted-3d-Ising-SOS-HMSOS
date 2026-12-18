-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryBounds
public import TiltedIsing.Impl.RG.CoefficientRgShellControlGeneric
import Mathlib.Tactic

/-! # Spatial gain when the marked occurrence is in the residual minor -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators InnerProductSpace

private theorem sourceResidual_prod_update_le
    {E : Type*} [NormedAddCommGroup E] {q n : ℕ}
    (ι : Fin n ↪ Fin q) (A : Fin q → E) (i : Fin n) (a : E) (L : ℝ)
    (ha : ‖a‖ ≤ L * ‖A (ι i)‖) :
    (∏ k, ‖Function.update A (ι i) a (ι k)‖) ≤ L * ∏ k, ‖A (ι k)‖ := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
    ← Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
      (fun k => ‖A (ι k)‖) (Finset.mem_univ i), ← mul_assoc]
  have hrest : (∏ k ∈ Finset.univ.erase i, ‖Function.update A (ι i) a (ι k)‖) =
      ∏ k ∈ Finset.univ.erase i, ‖A (ι k)‖ := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (fun he => Finset.ne_of_mem_erase hk (ι.injective he))]
  rw [hrest]
  exact mul_le_mul_of_nonneg_right ha (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- A residual black displacement in the actual shell realization gains one
momentum radius times its distance. Every selected line and every untouched
residual norm keeps its original budget (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem norm_sourceShellHistory_sub_residualBlack_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ R : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hG : G.HasDisplacementBound R)
    {V : Type*} [LinearOrder V] [Fintype V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (a d : Fin q → JetLeg × (ℤ × ℤ)) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length) (e : Fin (q - S.toList.length))
    (x : ℤ × ℤ) :
    letI := G.normedGroup
    let i := contractionResidualBlack h e
    let C : Matrix (Fin q) (Fin q) ℂ := fun k l => g.value (a k) (d l)
    let C' := C.updateRow i (fun l => g.value ((a i).1, x) (d l))
    ‖contractionCovarianceProduct C' h * (wickResidualMatrix S b w C' t h).det -
      contractionCovarianceProduct C h * (wickResidualMatrix S b w C t h).det‖ ≤
        ‖contractionCovarianceProduct C h‖ *
          ((R * ‖jetShellSite x - jetShellSite (a i).2‖) *
            firstTreeResidualGramWeight (G.left ∘ a) (G.right ∘ d) h) := by
  letI := G.normedGroup
  letI := G.innerSpace
  intro i C C'
  let A := G.left ∘ a
  let B := G.right ∘ d
  let A' := G.left ((a i).1, x)
  have hC : C = fun k l => ⟪A k, B l⟫_ℂ := funext fun k => funext fun l => G.gram _ _
  have hC' : C' = C.updateRow i (fun l => ⟪A', B l⟫_ℂ) := by
    change C.updateRow i _ = _
    congr 1
    funext l
    exact G.gram _ _
  rw [hC', hC]
  refine (norm_sourceHistory_sub_updateRow_residual_le S b w A B t h e A').trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hgain : ‖A' - A i‖ ≤ R * ‖jetShellSite x - jetShellSite (a i).2‖ * ‖A i‖ :=
    hG.1 (a i).1 x (a i).2
  rw [firstTreeResidualGramWeight, firstTreeResidualGramWeight, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (sourceResidual_prod_update_le (contractionResidualBlack h) A e _ _ hgain)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- The residual white displacement has the same gain at the original minor
size, with the black norms and selected lines unchanged. -/
theorem norm_sourceShellHistory_sub_residualWhite_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ R : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hG : G.HasDisplacementBound R)
    {V : Type*} [LinearOrder V] [Fintype V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (a d : Fin q → JetLeg × (ℤ × ℤ)) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length) (e : Fin (q - S.toList.length))
    (x : ℤ × ℤ) :
    letI := G.normedGroup
    let i := contractionResidualWhite h e
    let C : Matrix (Fin q) (Fin q) ℂ := fun k l => g.value (a k) (d l)
    let C' := C.updateCol i (fun k => g.value (a k) ((d i).1, x))
    ‖contractionCovarianceProduct C' h * (wickResidualMatrix S b w C' t h).det -
      contractionCovarianceProduct C h * (wickResidualMatrix S b w C t h).det‖ ≤
        ‖contractionCovarianceProduct C h‖ *
          ((R * ‖jetShellSite x - jetShellSite (d i).2‖) *
            firstTreeResidualGramWeight (G.left ∘ a) (G.right ∘ d) h) := by
  letI := G.normedGroup
  letI := G.innerSpace
  intro i C C'
  let A := G.left ∘ a
  let B := G.right ∘ d
  let B' := G.right ((d i).1, x)
  have hC : C = fun k l => ⟪A k, B l⟫_ℂ := funext fun k => funext fun l => G.gram _ _
  have hC' : C' = C.updateCol i (fun k => ⟪A k, B'⟫_ℂ) := by
    change C.updateCol i _ = _
    congr 1
    funext k
    exact G.gram _ _
  rw [hC', hC]
  refine (norm_sourceHistory_sub_updateCol_residual_le S b w A B t h e B').trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hgain : ‖B' - B i‖ ≤ R * ‖jetShellSite x - jetShellSite (d i).2‖ * ‖B i‖ :=
    hG.2 (d i).1 x (d i).2
  rw [firstTreeResidualGramWeight, firstTreeResidualGramWeight, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (sourceResidual_prod_update_le (contractionResidualWhite h) B e _ _ hgain)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- A pointwise bound on the difference of two contractions with the same
forest and history survives integration over the unit interpolation cube.
This applies to both the selected-line and residual-vector estimates. -/
theorem norm_sourceHistory_integral_sub_le_of_pointwise
    {V : Type*} [LinearOrder V] [Fintype V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (C C' : Matrix (Fin q) (Fin q) ℂ) (h : ContractionHistory q S.toList.length)
    (hac : (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S).IsAcyclic)
    (B : ℝ)
    (hb : ∀ t, ‖contractionCovarianceProduct C' h * (wickResidualMatrix S b w C' t h).det -
        contractionCovarianceProduct C h * (wickResidualMatrix S b w C t h).det‖ ≤ B) :
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    ‖contractionCovarianceProduct C' h * (∫ t in cube, (wickResidualMatrix S b w C' t h).det) -
      contractionCovarianceProduct C h * (∫ t in cube, (wickResidualMatrix S b w C t h).det)‖ ≤ B := by
  intro cube
  let k (D : Matrix (Fin q) (Fin q) ℂ) (t : S → ℝ) :=
    contractionCovarianceProduct D h * (wickResidualMatrix S b w D t h).det
  have hc (D : Matrix (Fin q) (Fin q) ℂ) : Continuous (k D) := by
    apply continuous_const.mul
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    unfold wickResidualMatrix
    exact (Complex.continuous_ofReal.comp
      ((continuous_forestInterpolation hac _ _).comp
        (continuous_forestEdgeParameters _ _ S))).mul continuous_const
  have hint (D : Matrix (Fin q) (Fin q) ℂ) : IntegrableOn (k D) cube :=
    (hc D).continuousOn.integrableOn_compact isCompact_Icc
  rw [← integral_const_mul, ← integral_const_mul]
  change ‖(∫ t in cube, k C' t) - (∫ t in cube, k C t)‖ ≤ B
  rw [← integral_sub (hint C') (hint C)]
  letI : IsFiniteMeasure (volume.restrict cube) :=
    ⟨by simp [cube, Real.volume_Icc_pi]⟩
  have hl := norm_integral_le_of_norm_le_const (μ := volume.restrict cube)
    (Filter.Eventually.of_forall hb)
  simpa [cube, Real.volume_Icc_pi, Measure.real] using hl

end TiltedIsing.Impl.RG
