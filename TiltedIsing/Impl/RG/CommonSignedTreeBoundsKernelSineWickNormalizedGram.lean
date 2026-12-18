-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickSpatial
public import TiltedIsing.Impl.RG.FirstTreesGram

import Mathlib.Tactic

/-! # Unit residual vectors for the centered sine row -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators TensorProduct InnerProductSpace

/-- For a selected history and interpolation parameter, the actual
centered residual matrix has unit-bounded vectors after extracting
one shell factor per moved slot and the derivative powers of the
original legs. The factorization holds simultaneously at all sites. -/
theorem wickSineResidual_normalizedGram
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ R : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hS : S.HasDisplacementBound R)
    (hR : 0 < R)
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (T : Finset (ForestPair V)) (bv wv : Fin q → V) (t : T → ℝ)
    (h : ContractionHistory q T.toList.length)
    (a b : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg) :
    letI shellNormedGroup := S.normedGroup
    letI shellInnerSpace := S.innerSpace
    let H := S.gramSpace ⊗[ℂ] EuclideanSpace ℂ V
    let dl i := Real.sqrt (cΓ * s) * ((a i).elim 1 (fun _ => R) * s ^ (l i).2.order)
    let dr j := Real.sqrt (cΓ * s) * ((b j).elim 1 (fun _ => R) * s ^ (m j).2.order)
    let C (x y : Fin q → Pt) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => sineWickCovariance g.value (a i) (b j) (l i, x i) (m j, y j)
    ∃ L U : (Fin q → Pt) → Fin (q - T.toList.length) → H,
      (∀ x i, ‖L x i‖ ≤ 1) ∧ (∀ y j, ‖U y j‖ ≤ 1) ∧
      ∀ x y i j, wickResidualMatrix T bv wv (C x y) t h i j =
        ((dl (contractionResidualBlack h i) * dr (contractionResidualWhite h j) : ℝ) : ℂ) *
          ⟪L x i, U y j⟫_ℂ := by
  let shellNormedGroup := S.normedGroup
  let shellInnerSpace := S.innerSpace
  intro H dl dr C
  let G := forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e : ForestPair V => e.1.2) T
  let T' := forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e : ForestPair V => e.1.2) T t
  obtain ⟨v, hv, hn⟩ := forestInterpolation_tensor_gram (H := S.gramSpace) G T'
  let move (U : JetLeg × Pt → S.gramSpace) (a : Option (Fin 2)) (l : JetLeg) (x : Pt) :=
    a.elim (U (l, x)) (fun e => sineCentral e (fun y => U (l, y)) x)
  have hnorm (U : JetLeg × Pt → S.gramSpace)
      (hU : ∀ z, ‖U z‖ ≤ Real.sqrt (cΓ * s) * s ^ z.1.2.order)
      (hd : ∀ l x y, ‖U (l, x) - U (l, y)‖ ≤ R * ‖jetShellSite x - jetShellSite y‖ * ‖U (l, y)‖)
      (a : Option (Fin 2)) (l : JetLeg) (x : Pt) :
      ‖move U a l x‖ ≤ Real.sqrt (cΓ * s) * (a.elim 1 (fun _ => R) * s ^ l.2.order) := by
    cases a with
    | none => simpa only [move, Option.elim_none, one_mul] using hU (l, x)
    | some e =>
      exact (norm_sineCentral_le_of_displacement (fun y => U (l, y)) e x (hd l)).trans
        (by simpa only [Option.elim_some, mul_left_comm] using
          mul_le_mul_of_nonneg_left (hU (l, x)) hR.le)
  have hp (a : Option (Fin 2)) (l : JetLeg) :
      0 < Real.sqrt (cΓ * s) * (a.elim 1 (fun _ => R) * s ^ l.2.order) := by
    apply mul_pos (Real.sqrt_pos.2 (mul_pos S.gram_pos S.scale_pos))
    exact mul_pos (by cases a <;> simp [hR]) (pow_pos S.scale_pos _)
  let il := contractionResidualBlack h
  let ir := contractionResidualWhite h
  let L (x : Fin q → Pt) i : H := move S.left (a (il i)) (l (il i)) (x (il i)) ⊗ₜ[ℂ] v (bv (il i))
  let U (y : Fin q → Pt) j : H := move S.right (b (ir j)) (m (ir j)) (y (ir j)) ⊗ₜ[ℂ] v (wv (ir j))
  let Ln (x : Fin q → Pt) i := (((dl (il i))⁻¹ : ℝ) : ℂ) • L x i
  let Un (y : Fin q → Pt) j := (((dr (ir j))⁻¹ : ℝ) : ℂ) • U y j
  have hLn x i : ‖Ln x i‖ ≤ 1 := by
    dsimp only [Ln, L]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hp _ _).le), hn]
    exact (mul_le_mul_of_nonneg_left
      (hnorm S.left S.left_bound hS.1 _ _ _) (inv_nonneg.mpr (hp _ _).le)).trans_eq
      (inv_mul_cancel₀ (hp _ _).ne')
  have hUn y j : ‖Un y j‖ ≤ 1 := by
    dsimp only [Un, U]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hp _ _).le), hn]
    exact (mul_le_mul_of_nonneg_left
      (hnorm S.right S.right_bound hS.2 _ _ _) (inv_nonneg.mpr (hp _ _).le)).trans_eq
      (inv_mul_cancel₀ (hp _ _).ne')
  refine ⟨Ln, Un, hLn, hUn, ?_⟩
  intro x y i j
  have he : C x y (il i) (ir j) =
      ⟪move S.left (a (il i)) (l (il i)) (x (il i)),
        move S.right (b (ir j)) (m (ir j)) (y (ir j))⟫_ℂ := by
    dsimp only [C, sineWickCovariance, move]
    simp_rw [S.gram]
    exact sineWickPairing_eq_inner (a (il i)) (b (ir j))
      (fun x => S.left (l (il i), x)) (fun y => S.right (m (ir j), y)) (x (il i)) (y (ir j))
  have hLu : ((dl (il i) : ℝ) : ℂ) • Ln x i = L x i := by
    dsimp only [Ln]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀
      (show dl (il i) ≠ 0 from (hp _ _).ne'), Complex.ofReal_one, one_smul]
  have hUu : ((dr (ir j) : ℝ) : ℂ) • Un y j = U y j := by
    dsimp only [Un]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀
      (show dr (ir j) ≠ 0 from (hp _ _).ne'), Complex.ofReal_one, one_smul]
  calc
    _ = ⟪L x i, U y j⟫_ℂ := by
      rw [wickResidualMatrix]
      change (forestInterpolation G T' (bv (il i)) (wv (ir j)) : ℂ) * C x y (il i) (ir j) = _
      rw [he, hv]
      exact mul_comm _ _
    _ = _ := by
      rw [← hLu, ← hUu, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      change (dl (il i) : ℂ) * ((dr (ir j) : ℂ) * ⟪Ln x i, Un y j⟫_ℂ) =
        ((dl (il i) * dr (ir j) : ℝ) : ℂ) * ⟪Ln x i, Un y j⟫_ℂ
      rw [show ((dl (il i) * dr (ir j) : ℝ) : ℂ) =
        (dl (il i) : ℂ) * (dr (ir j) : ℂ) from Complex.ofReal_mul _ _]
      exact (mul_assoc _ _ _).symm

end TiltedIsing.Impl.RG.Packet3
