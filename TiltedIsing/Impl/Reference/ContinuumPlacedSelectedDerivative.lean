-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumHistoryDisplacement
public import TiltedIsing.Impl.Reference.ContinuumPlacedHistory
import Mathlib.Tactic

/-! # A selected derivative in a pinned signed planar history -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- In the signed BBF history, differentiate the selected line in the
relative position direction `δ`. For a black derivative use its
displacement as `δ`, and for a white derivative use its negative.
The history keeps its Wick signs, retained probe, residual determinant
and root, and gains one power of the shell radius (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem absorbedPlanarShell_placedHistory_selectedDerivative_le
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ (κ t : ℝ),
        0 ≤ κ → κ ≤ κ₀ → 0 ≤ t → t ≤ ((2 : ℝ) ^ j)⁻¹ →
      ∀ {r q d n : ℕ} {J : Fin (r+1) → Type*} [∀ i, Fintype (J i)]
        {O : Type*} [Fintype O] [Nonempty O]
        (root : Fin (r+1)) (S : Finset (ForestPair (Fin (r+1)))) (_hS : S ∈ wickSpanningTrees)
        (b w : Fin q → Σ i, J i) (χ ψ : Fin q → ℤˣ)
        (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
        (_hb : A.blackVertex = fun k => (b k).1) (_hw : A.whiteVertex = fun k => (w k).1)
        (H : JetKernelOneStepCompatibleHistories S.toList A.blackVertex A.whiteVertex)
        (v : ∀ i, J i → ℝ × ℝ) (out : O → Σ i, J i)
        (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
        (mark : Fin S.toList.length) (δ : ℝ × ℝ),
        let s := ((2 : ℝ) ^ j)⁻¹
        let x (y : Fin (r+1) → ℝ × ℝ) (k : Σ i, J i) := v k.1 k.2 + y k.1
        let U y i := (χ i, x y (b i))
        let V y i := (ψ i, x y (w i))
        let C y := absorbedPlanarShellCovariance P c j z (U y) (V y)
        let i := jetKernelOneStepHistoryBlackEmbedding H.val mark
        let l := jetKernelOneStepHistoryWhiteEmbedding H.val mark
        let dC y := if χ i = ψ l then
          -fderiv ℝ (shellInverseFourierInterpolation (P.shellMultiplier c j z (χ i)))
            (x y (b i) - x y (w l)) δ else 0
        let C' y := (C y).updateRow i (fun k => if k = l then C y i k + dC y else C y i k)
        let K := ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖
        let Γ := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) * s
        (∫⁻ y, ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun o => t • x y (out o))) *
            ‖referenceUV_markedDensity A id id e (C' y) u S H.val -
              referenceUV_markedDensity A id id e (C y) u S H.val‖ₑ ∂referencePlanar_pinnedPi root) ≤
          (∏ i, ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun k => t • v i k))) *
            ((ENNReal.ofReal B * ENNReal.ofReal (B / s) ^ (r - 1)) *
              ENNReal.ofReal (‖δ‖ * Γ ^ (q - S.toList.length) * K)) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hmass⟩ := absorbedPlanarShell_markedSpanningLines_weighted_le P hc
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro j z hz κ t hκ hk ht hts r q d n J _ O _ _ root S hS b w χ ψ A hb hw H v out e u
    mark δ s x U V C i l dC C' K Γ
  let I := {a : Fin (r+1) // a ≠ root}
  let T := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
  let hT := (wickSpanningTrees_isTree hS).connected
  let p := renormalizedAnchorParent T hT root
  let idx := jetKernelOneStepParentLineIndex S hS root
  let ib (k : I) := jetKernelOneStepHistoryBlackEmbedding H.val (idx k)
  let iw (k : I) := jetKernelOneStepHistoryWhiteEmbedding H.val (idx k)
  have hr (k : Fin (r+1)) (hi : k ≠ root) : T.dist root root < T.dist k root := by
    rw [SimpleGraph.dist_self]
    exact hT.pos_dist_of_ne hi
  have hslots := planarHistory_parentLineSlots root S hS b w A.blackVertex A.whiteVertex hb hw H
  choose a f fwd hblack hwhite using hslots
  let m := idx.symm mark
  let D (y : Fin (r+1) → ℝ × ℝ) (k : I) :=
    if fwd k then x y ⟨k.val, f k⟩ - x y ⟨p k, a k⟩
    else x y ⟨p k, a k⟩ - x y ⟨k.val, f k⟩
  let G (k : I) := shellInverseFourierInterpolation (P.shellMultiplier c j z (χ (ib k)))
  let L (k : I) (u : ℝ × ℝ) := if k = m then ‖fderiv ℝ (G k) u‖ₑ else ‖G k u‖ₑ
  let Q (y : Fin (r+1) → ℝ × ℝ) :=
    ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun o => t • x y (out o)))
  let factor := ENNReal.ofReal (‖δ‖ * Γ ^ (q - S.toList.length) * K)
  have hD (y : Fin (r+1) → ℝ × ℝ) (k : I) : x y (b (ib k)) - x y (w (iw k)) = D y k := by
    rw [show b (ib k) = _ from hblack k, show w (iw k) = _ from hwhite k]
    unfold D
    split_ifs <;> rfl
  have hmark : idx m = mark := Equiv.apply_symm_apply idx mark
  have him : ib m = i := congrArg (jetKernelOneStepHistoryBlackEmbedding H.val) hmark
  have hlm : iw m = l := congrArg (jetKernelOneStepHistoryWhiteEmbedding H.val) hmark
  have hpoint (y : Fin (r+1) → ℝ × ℝ) :
      ‖referenceUV_markedDensity A id id e (C' y) u S H.val -
        referenceUV_markedDensity A id id e (C y) u S H.val‖ₑ ≤
        (∏ k, L k (D y k)) * factor := by
    let R (h : Fin S.toList.length) :=
      if h = mark then ENNReal.ofReal ‖dC y‖
      else ‖C y (jetKernelOneStepHistoryBlackEmbedding H.val h)
        (jetKernelOneStepHistoryWhiteEmbedding H.val h)‖ₑ
    have hΓ : 0 ≤ Γ := by dsimp [Γ, s]; positivity [P.sqrtDisc_pos]
    have hfirst := ENNReal.ofReal_le_ofReal
      (norm_absorbedPlanarShell_markedDensity_addSelected_le P hc hz j A e u S hS H.val
        (U y) (V y) mark (dC y))
    rw [ofReal_norm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)] at hfirst
    simp only [ofReal_norm] at hfirst
    have hprod : (∏ h, R h) ≤ (∏ k, L k (D y k)) * ENNReal.ofReal ‖δ‖ := by
      rw [← Equiv.prod_comp idx R]
      let RI : I → ℝ≥0∞ := fun k => R (idx k)
      change (∏ k, RI k) ≤ _
      rw [← Finset.mul_prod_erase Finset.univ RI (Finset.mem_univ m),
        ← Finset.mul_prod_erase Finset.univ (fun k => L k (D y k)) (Finset.mem_univ m)]
      refine (mul_le_mul' (show RI m ≤ L m (D y m) * ENNReal.ofReal ‖δ‖ from ?_) ?_).trans_eq
        (mul_right_comm _ _ _)
      · change R (idx m) ≤ L m (D y m) * _
        simp only [R, hmark, ite_true, L]
        by_cases h : χ i = ψ l
        · have hd : dC y = -(fderiv ℝ (G m) (D y m)) δ := by
            dsimp only [dC, G]
            rw [if_pos h, ← him, ← hlm, hD]
          rw [hd, norm_neg, ← ofReal_norm (fderiv ℝ (G m) (D y m)),
            ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.le_opNorm _ _)
        · have hd : dC y = 0 := by simp only [dC, if_neg h]
          simp [hd]
      · apply Finset.prod_le_prod
        intro k hmem
        have hkm : k ≠ m := Finset.ne_of_mem_erase hmem
        have hidx : idx k ≠ mark := fun heq => hkm (idx.injective (heq.trans hmark.symm))
        change R (idx k) ≤ L k (D y k)
        simp only [R, L, ite_eq_right hidx, ite_eq_right hkm]
        change ‖C y (ib k) (iw k)‖ₑ ≤ ‖G k (D y k)‖ₑ
        by_cases h : χ (ib k) = ψ (iw k)
        · simp only [C, U, V, absorbedPlanarShellCovariance, Matrix.of_apply, absorbedPlanarShellEntry,
            ite_eq_left h, enorm_neg, hD, G, le_refl]
        · simp only [C, U, V, absorbedPlanarShellCovariance, Matrix.of_apply, absorbedPlanarShellEntry,
            ite_eq_right h, neg_zero, enorm_zero, zero_le]
    have hRunfold : (∏ h, R h) = ‖dC y‖ₑ *
        ∏ h ∈ Finset.univ.erase mark, ‖C y (jetKernelOneStepHistoryBlackEmbedding H.val h)
          (jetKernelOneStepHistoryWhiteEmbedding H.val h)‖ₑ := by
      rw [← Finset.mul_prod_erase Finset.univ R (Finset.mem_univ mark)]
      rw [show R mark = ‖dC y‖ₑ by simp [R]]
      congr 1
      exact Finset.prod_congr rfl (fun h hm => ite_eq_right (Finset.ne_of_mem_erase hm))
    rw [← hRunfold] at hfirst
    refine hfirst.trans ((mul_le_mul' (mul_le_mul' hprod le_rfl) le_rfl).trans_eq ?_)
    dsimp only [factor]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (norm_nonneg _)]
    simp only [mul_assoc, Γ, s, K, ofReal_norm]
  calc
    _ ≤ ∫⁻ y, (Q y * ∏ k, L k (D y k)) * factor ∂referencePlanar_pinnedPi root :=
      lintegral_mono fun y => by rw [mul_assoc]; exact mul_le_mul' le_rfl (hpoint y)
    _ = (∫⁻ y, Q y * ∏ k, L k (D y k) ∂referencePlanar_pinnedPi root) * factor :=
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := (mul_le_mul' (hmass j z hz κ t hκ hk ht hts root (fun k => T.dist k root)
      hr p (renormalizedAnchorParent_decreases T hT root) v out a f fwd (χ ∘ ib) m) le_rfl).trans_eq
        (mul_assoc _ _ _)

end TiltedIsing.Impl.Reference.Packet7R1
