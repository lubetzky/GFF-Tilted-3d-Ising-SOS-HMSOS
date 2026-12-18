-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusResidualWinding
import Mathlib.Tactic

/-! # The signed residual comparison with intact cofactor determinants -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical MeasureTheory
open scoped BigOperators

/-- The signed difference telescopes at the first changed column.
 Earlier columns use the principal matrix and later columns the full
 matrix. The determinant of the mixed matrix keeps the cofactor signs
 together. -/
theorem matrix_det_sub_eq_firstColumn {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    let mixed (j : Fin n) : Matrix (Fin n) (Fin n) ℂ := fun i k =>
      if k < j then B i k else if k = j then A i k - B i k else A i k
    A.det - B.det = ∑ j, (mixed j).det := by
  intro mixed
  let det := (Matrix.detRowAlternating : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ).toMultilinearMap
  have hdet (M : Matrix (Fin n) (Fin n) ℂ) : det M.transpose = M.det := Matrix.det_transpose M
  have h := det.map_sub_map_piecewise B.transpose A.transpose Finset.univ
  have hu : (Finset.univ : Finset (Fin n)).piecewise A.transpose B.transpose = A.transpose := by
    funext i
    simp [Finset.piecewise]
  simp only [hu, Finset.mem_univ, true_implies, hdet] at h
  rw [← neg_sub, h, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let base (k : Fin n) := if k < j then B.transpose k else A.transpose k
  let col := A.transpose j - B.transpose j
  have hneg : (fun k => if k < j then B.transpose k else if j = k then
        B.transpose k - A.transpose k else A.transpose k) = Function.update base j (-col) := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [col]
    · simp [hk, Ne.symm hk, base]
  have hpos : (mixed j).transpose = Function.update base j col := by
    funext k i
    change mixed j i k = Function.update base j col k i
    by_cases hk : k = j
    · subst k
      simp [mixed, col]
    · by_cases hkj : k < j <;> simp [hk, hkj, mixed, base]
  rw [hneg, det.map_update_neg, neg_neg, ← hpos, hdet]

/-- A first nonprincipal residual column consists of the full signed
 sum over its nonzero images. The other columns keep their Gram
 matrices. No expansion into individual permutation products is
 needed for this regrouping. -/
theorem residualDet_sub_eq_firstImageColumn {n : ℕ} {Y : Type*} [Zero Y]
    (row : Fin n → Fin n → Y → ℂ) (hs : ∀ i j, Summable (fun y => ‖row i j y‖)) :
    let A : Matrix (Fin n) (Fin n) ℂ := fun i j => ∑' y, row i j y
    let B : Matrix (Fin n) (Fin n) ℂ := fun i j => row i j 0
    let mixed (j : Fin n) : Matrix (Fin n) (Fin n) ℂ := fun i k =>
      if k < j then B i k else if k = j then ∑' y : {y : Y // y ≠ 0}, row i k y.val else A i k
    A.det - B.det = ∑ j, (mixed j).det := by
  intro A B mixed
  rw [matrix_det_sub_eq_firstColumn A B]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ext i k
  simp only [mixed]
  split_ifs with h₁ h₂
  · rfl
  · let s : Set Y := {y | y ≠ 0}
    have hh := (hs i k).of_norm.hasSum.sub (hasSum_ite_eq (0 : Y) (row i k 0))
    have he : (fun y => row i k y - (if y = 0 then row i k 0 else 0)) = s.indicator (row i k) := by
      funext y
      by_cases h : y = 0 <;> simp [h, s]
    rw [he] at hh
    exact hh.tsum_eq.symm.trans (tsum_subtype s (row i k)).symm
  · rfl

/-- In the physical shell, regroup the signed residual winding integral
 into determinants with one changed column and the same forest cube.
 The row signs and the weights of the selected history are unchanged. -/
theorem shellResidualWindingIntegral_eq_firstColumn
    (Γ : AddSubgroup Pt) [Fintype (Pt ⧸ Γ)]
    (τ : Fin 2 → AddChar Pt ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (b w : Fin q → V) (h : ContractionHistory q S.toList.length) (l m : Fin q → JetLeg × Pt) :
    let s := infraredScale D.shell k
    let J : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
        ((l i).1, ((l i).2 : Pt ⧸ Γ)) ((m j).1, ((m j).2 : Pt ⧸ Γ))
    let G : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      finiteVolumeBBFLiftedUnitPairing D τ g s cGram (l i) (m j)
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let At t := wickResidualMatrix S b w J t h
    let Bt t := wickResidualMatrix S b w G t h
    let mixed t (j : Fin (q - S.toList.length)) : Matrix _ _ ℂ := fun i a =>
      if a < j then Bt t i a else if a = j then At t i a - Bt t i a else At t i a
    shellResidualWindingIntegral Γ τ D g s cGram S b w h l m =
      ∫ t in cube, ∑ j, (mixed t j).det := by
  intro s J G cube At Bt mixed
  have hA : IntegrableOn (fun t => (At t).det) cube := by
    simpa only [At, cube, eval_contractionHistoryMinor] using integrableOn_contractionHistoryMinor hS b w J h
  have hB : IntegrableOn (fun t => (Bt t).det) cube := by
    simpa only [Bt, cube, eval_contractionHistoryMinor] using integrableOn_contractionHistoryMinor hS b w G h
  have hEq := sourceRGShellBounds_residualIntegral_sub_eq_firstWinding Γ τ hτ D k κ c₁ cΓ cGram
    g hm hg S hS b w h l m
  change (∫ t in cube, (At t).det) - (∫ t in cube, (Bt t).det) = _ at hEq
  rw [← hEq, ← integral_sub hA hB]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => matrix_det_sub_eq_firstColumn (At t) (Bt t)

end TiltedIsing.Impl.RG.Packet3

