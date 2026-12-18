-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSinePrefixReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelMarks

import TiltedIsing.Impl.RG.ForestFormulaTensor
import Mathlib.Tactic

/-! # Primitive pointwise costs of a centered signed Wick row -/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG.Packet3

/-- One centered endpoint pays either its plain jet power or that power
times the primitive displacement radius. -/
noncomputable def item5CenteredLegCost (R s : ℝ) (axis : Option (Fin 2)) (l : JetLeg) : ℝ :=
  axis.elim 1 (fun _ => R) * s ^ l.2.order

/-- A selected centered line carries its actual spatial weight at any
rate below the primitive shell rate. This is a pointwise consequence of
the signed displacement line sum on that same shell. -/
theorem item5_centeredLine_norm_mul_weight_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s c₁ cΓ M τ : ℝ} (S : SineBranchShellControl g κ s c₁ cΓ M)
    (hκ : 0 ≤ κ) (hτ : τ ≤ κ) (a b : Option (Fin 2)) (l m : JetLeg) (x y : Pt) :
    ‖sineWickCovariance g.value a b (l, x) (m, y)‖ *
        Real.exp (τ * conditionalRGScaledEdgeLength s x y) ≤
      (c₁ / s) * item5CenteredLegCost S.radius s a l * item5CenteredLegCost S.radius s b m := by
  have hterm := (S.lines l m a b).1.le_tsum (x - y)
    (fun (t : Pt) _ => mul_nonneg (norm_nonneg (sineWickCovariance g.value a b (l, t) (m, 0)))
      (Real.exp_nonneg _))
  have htranslate := sineWickCovariance_translate g.value g.translate a b y (l, x - y) (m, 0)
  simp only [sub_add_cancel, zero_add] at htranslate
  have hweight := sourceWickEdgeWeight_le_lineWeight κ s hκ S.shell.scale_pos.le x y
  have hmono : Real.exp (τ * conditionalRGScaledEdgeLength s x y) ≤
      Real.exp (κ * conditionalRGScaledEdgeLength s x y) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hτ (Real.sqrt_nonneg _)
  rw [htranslate]
  exact (mul_le_mul_of_nonneg_left (hmono.trans hweight) (norm_nonneg _)).trans
    (hterm.trans (S.lines l m a b).2)

/-- At a fixed forest point a centered residual determinant pays the
ordinary squared Gram constant and each surviving centered leg once.
This includes the empty determinant. -/
theorem item5_centeredResidual_det_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s c₁ cΓ M : ℝ} (S : SineBranchShellControl g κ s c₁ cΓ M)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (u : h.1.val → ℝ) (axis axis' : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg × Pt) :
    let E : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      sineWickCovariance g.value (axis i) (axis' j) (l i) (m j)
    ‖(wickResidualMatrix h.1.val a.blackVertex a.whiteVertex E u h.2.val).det‖ ≤
      (cΓ * s) ^ (q - h.1.val.toList.length) *
        ((∏ i, item5CenteredLegCost S.radius s (axis (contractionResidualBlack h.2.val i))
          (l (contractionResidualBlack h.2.val i)).1) *
         ∏ j, item5CenteredLegCost S.radius s (axis' (contractionResidualWhite h.2.val j))
          (m (contractionResidualWhite h.2.val j)).1) := by
  letI shellNormedGroup := S.shell.normedGroup
  letI shellInnerSpace := S.shell.innerSpace
  intro E
  let T := h.1.val
  let fst (e : ForestPair (Fin (r + 1))) := e.1.1
  let snd (e : ForestPair (Fin (r + 1))) := e.1.2
  let G := forestEdgeSetGraph fst snd T
  let σ := forestEdgeParameters fst snd T u
  obtain ⟨v, hv, hvnorm⟩ := forestInterpolation_exists_complex_unit_gram G σ
  let b := contractionResidualBlack h.2.val
  let w := contractionResidualWhite h.2.val
  have hE (i j : Fin q) : E i j = ⟪
      (axis i).elim (S.shell.left (l i))
        (fun e => sineCentral e (fun x => S.shell.left ((l i).1, x)) (l i).2),
      (axis' j).elim (S.shell.right (m j))
        (fun e => sineCentral e (fun x => S.shell.right ((m j).1, x)) (m j).2)⟫_ℂ := by
    simp only [E, sineWickCovariance, S.shell.gram]
    exact sineWickPairing_eq_inner (axis i) (axis' j)
      (fun x => S.shell.left ((l i).1, x)) (fun x => S.shell.right ((m j).1, x))
      (l i).2 (m j).2
  have hdet := sineResidualDet_le_of_displacement S.shell S.displacement S.radius_nonneg
    (l ∘ b) (m ∘ w) (axis ∘ b) (axis' ∘ w) (v ∘ a.blackVertex ∘ b) (v ∘ a.whiteVertex ∘ w)
    (fun i => hvnorm _) (fun j => hvnorm _)
  have hmatrix : wickResidualMatrix T a.blackVertex a.whiteVertex E u h.2.val =
      Matrix.of (fun i j =>
        ⟪v (a.blackVertex (b i)), v (a.whiteVertex (w j))⟫_ℂ * E (b i) (w j)) := by
    ext i j
    exact congrArg (· * E (b i) (w j)) (hv _ _).symm
  rw [hmatrix]
  simp only [hE]
  exact hdet

end TiltedIsing.Impl.RG.Packet3
