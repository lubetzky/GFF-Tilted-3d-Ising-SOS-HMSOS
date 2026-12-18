-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusResidualWinding
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceWickSign
import Mathlib.Tactic.Ring

/-! # Signed endpoint, tree and residual defects on a fixed BBF channel -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical MeasureTheory
open scoped BigOperators

/-- Telescope a product by changing its factors in their given order. -/
theorem product_sub_product_first {r : ℕ} (E E₀ : Fin r → ℂ) :
    (∏ i, E i) - (∏ i, E₀ i) =
      ∑ i, ∏ j, if j < i then E₀ j else if j = i then E j - E₀ j else E j := by
  have h := (MultilinearMap.mkPiAlgebra ℂ (Fin r) ℂ).map_sub_map_piecewise E₀ E Finset.univ
  rw [Finset.piecewise_univ] at h
  simp only [MultilinearMap.mkPiAlgebra_apply, Finset.mem_univ, true_implies] at h
  rw [← neg_sub, h, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let a (j : Fin r) := if j < i then E₀ j else E j
  have h₀ : (fun j : Fin r => if j < i then E₀ j else if i = j then E₀ j - E j else E j) =
      Function.update a i (E₀ i - E i) := by
    funext j
    by_cases hij : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hij, hij, Ne.symm hij, a]
  have h₁ : (fun j : Fin r => if j < i then E₀ j else if j = i then E j - E₀ j else E j) =
      Function.update a i (E i - E₀ i) := by
    funext j
    by_cases hij : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hij, hij, a]
  rw [h₀, h₁]
  change -(MultilinearMap.mkPiAlgebra ℂ (Fin r) ℂ)
      (Function.update a i (E₀ i - E i)) =
    (MultilinearMap.mkPiAlgebra ℂ (Fin r) ℂ) (Function.update a i (E i - E₀ i))
  rw [← neg_sub (E i) (E₀ i), MultilinearMap.map_update_neg, neg_neg]

/-- On one compatible lift, the signed difference of the quotient and
lifted channels telescopes at the first changed endpoint, selected
tree image, or residual image. The ordering is that of the original
endpoint slots, tree occurrences, and determinant columns. The same
formula applies to an empty external word. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem shellChannel_sub_eq_firstWinding
    (Γ : AddSubgroup Pt) [Fintype (Pt ⧸ Γ)]
    (τ : Fin 2 → AddChar Pt ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (L R : Fin q → JetLeg × Pt) (E E₀ : Fin (r+1) → ℂ) (weight : ℂ) :
    let s := infraredScale D.shell k
    let C : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
        ((L i).1, ((L i).2 : Pt ⧸ Γ)) ((R j).1, ((R j).2 : Pt ⧸ Γ))
    let C₀ : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      finiteVolumeBBFLiftedUnitPairing D τ g s cGram (L i) (R j)
    let t := h.1.val.toList.length
    let X (i : Fin t) := L (jetKernelOneStepHistoryBlackEmbedding h.2.val i)
    let Y (i : Fin t) := R (jetKernelOneStepHistoryWhiteEmbedding h.2.val i)
    let line i (γ : Γ) := finiteVolumeBBFLiftedUnitPairing D τ g s cGram
      ((X i).1, (X i).2 + γ.val) (Y i)
    let I (A : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ x in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex A x h.2.val).det
    let endpoints :=
      ∑ i, ∏ j, if j < i then E₀ j else if j = i then E j - E₀ j else E j
    let lines := ∑ k : Fin t, ∑' γ : Fin t → Γ,
      if γ k ≠ 0 ∧ ∀ i < k, γ i = 0 then ∏ i, line i (γ i) else 0
    let residual := shellResidualWindingIntegral Γ τ D g s cGram
      h.1.val a.blackVertex a.whiteVertex h.2.val L R
    let sign := weight * sourceRGWickHistorySign a h
    sign * (∏ i, E i) * sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val C -
      sign * (∏ i, E₀ i) * sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val C₀ =
      sign * (endpoints * contractionCovarianceProduct C h.2.val * I C +
        (∏ i, E₀ i) * lines * I C +
        (∏ i, E₀ i) * contractionCovarianceProduct C₀ h.2.val * residual) := by
  intro s C C₀ t X Y line I endpoints lines residual sign
  have hE : (∏ i, E i) - (∏ i, E₀ i) = endpoints := product_sub_product_first E E₀
  have hL : contractionCovarianceProduct C h.2.val -
      contractionCovarianceProduct C₀ h.2.val = lines := by
    refine (sourceRGShellBounds_treeProduct_sub_eq_firstWinding Γ τ hτ D k κ c₁ cΓ cGram
      g hm hg h.2.val L R).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    apply tsum_congr
    intro γ
    apply ite_congr rfl
    · intro _
      apply Finset.prod_congr rfl
      intro j _
      have hshift : (X j).2 - (Y j).2 + (γ j).val =
          (X j).2 + (γ j).val - (Y j).2 := by abel
      let pair (z : Pt) := τ (infraredLabelFlavor (X j).1.1) z *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value
          ((X j).1,z) ((Y j).1,0)
      exact congrArg pair hshift
    · intro _
      rfl
  have hR : I C - I C₀ = residual :=
    sourceRGShellBounds_residualIntegral_sub_eq_firstWinding Γ τ hτ D k κ c₁ cΓ cGram
      g hm hg h.1.val h.1.property a.blackVertex a.whiteVertex h.2.val L R
  rw [← hE, ← hL, ← hR]
  unfold sourceShellHistoryValue
  change sign * (∏ i, E i) * (contractionCovarianceProduct C h.2.val * I C) -
    sign * (∏ i, E₀ i) * (contractionCovarianceProduct C₀ h.2.val * I C₀) = _
  ring

end TiltedIsing.Impl.RG.Packet3

