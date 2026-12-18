-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOutputDiameter
import Mathlib.Tactic

/-! # Output diameter on the actual external images -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped BigOperators

/-- Each external line can pay the quotient edge cost with its actual
lifted length, including external lines crossing the reference cell.
The inequality holds for every assignment of period lifts. -/
theorem lastMode_liftedExternal_edgeCost_le
    (Γ : AddSubgroup HexCoord) (x z : HexCoord) :
    torusFirstTreesQuotientEdgeCost Γ (x : HexCoord ⧸ Γ) (z : HexCoord ⧸ Γ) ≤
      Real.sqrt (1 + ‖jetShellSite x - jetShellSite z‖) := by
  have hsite : jetShellSite (x - z) = jetShellSite x - jetShellSite z := by
    apply Complex.ext <;> simp [jetShellSite]
  have hnorm : ‖jetShellSite (x - z)‖ = momentumNorm ((x - z).1, (x - z).2) := by
    simp [jetShellSite, Complex.norm_def, Complex.normSq_apply, momentumNorm, pow_two]
  unfold torusFirstTreesQuotientEdgeCost
  apply Real.sqrt_le_sqrt
  apply add_le_add_right
  change infraredTorusDistance Γ
    (QuotientAddGroup.mk' Γ x - QuotientAddGroup.mk' Γ z) ≤ _
  rw [← map_sub, ← hsite, hnorm]
  exact infraredTorusDistance_le_lift Γ _

/-- The chart weight of the surviving fields is bounded for each actual
lifted external assignment by the product of weights on that assignment
and on at most two root paths of the lifted contraction tree
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_liftedExternal_outputDiameterWeight_le
    (Γ : AddSubgroup HexCoord)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hc : G.Connected)
    (root : V) (P : V → Set ℂ) (x₀ : ℂ) (hx₀ : x₀ ∈ P root)
    (child parent : {v : V // v ≠ root} → ℂ)
    (hchild : ∀ v, child v ∈ P v.val)
    (hparent : ∀ v, parent v ∈ P (renormalizedAnchorParent G hc root v))
    (b : V → ℝ) (hb : ∀ v, 0 ≤ b v)
    (hhop : ∀ v x y, x ∈ P v → y ∈ P v → Real.sqrt ‖x - y‖ ≤ b v)
    {n : ℕ} (owner : Fin n → V) (port z : Fin n → HexCoord)
    (hz : ∀ i, jetShellSite (port i) ∈ P (owner i))
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (fun i => (z i : HexCoord ⧸ Γ)))) ≤
      (∏ v, Real.exp (2 * κ * Real.sqrt s * b v)) *
        (∏ v, Real.exp (2 * κ * Real.sqrt s * Real.sqrt ‖child v - parent v‖)) *
          ∏ i, Real.exp (2 * κ * Real.sqrt s *
            Real.sqrt (1 + ‖jetShellSite (port i) - jetShellSite (z i)‖)) := by
  refine (lastMode_liftedPort_outputDiameterWeight_le Γ G hc root P x₀ hx₀ child parent hchild
    hparent b hb hhop owner port hz (fun i => (z i : HexCoord ⧸ Γ)) κ s hκ hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _)
  intro i _
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (lastMode_liftedExternal_edgeCost_le Γ
    (port i) (z i)) (by positivity))

/-- Distinct lifted outputs that coincide on the torus pay a period
through their external lines and two paths of the same lifted forest.
This handles the geometric cost of a pinned-root exterior collision
in the ultraviolet comparison (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_liftedExternal_collisionRate_le
    {Ξ : Type} {V : Type*} [TopologicalSpace Ξ] [Fintype V] [DecidableEq V]
    (A : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ A.tori)
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (P : V → Set ℂ) (x₀ : ℂ) (hx₀ : x₀ ∈ P root)
    (child parent : {v : V // v ≠ root} → ℂ)
    (hchild : ∀ v, child v ∈ P v.val)
    (hparent : ∀ v, parent v ∈ P (renormalizedAnchorParent G hc root v))
    (b : V → ℝ) (hb : ∀ v, 0 ≤ b v)
    (hhop : ∀ v x y, x ∈ P v → y ∈ P v → Real.sqrt ‖x - y‖ ≤ b v)
    (v w : V) (portX portY : ℂ) (hpX : portX ∈ P v) (hpY : portY ∈ P w)
    (x y : HexCoord) (hne : x ≠ y)
    (hxy : (x : HexCoord ⧸ rgPeriodLattice T.basis) = (y : HexCoord ⧸ rgPeriodLattice T.basis))
    (a : ℝ) (ha : 0 ≤ a) :
    Real.exp (a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) ≤
      Real.exp (a * Real.sqrt (1 + ‖portX - jetShellSite x‖)) *
        Real.exp (a * Real.sqrt (1 + ‖portY - jetShellSite y‖)) *
        (∏ u, Real.exp (2 * a * b u)) *
        ∏ u, Real.exp (2 * a * Real.sqrt ‖child u - parent u‖) := by
  let Γ := rgPeriodLattice T.basis
  have hper : y - x ∈ Γ := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' Γ (y - x) = 0
    rw [map_sub]
    change (y : HexCoord ⧸ Γ) - (x : HexCoord ⧸ Γ) = 0
    rw [hxy, sub_self]
  have hsite : jetShellSite (y - x) = jetShellSite y - jetShellSite x := by
    apply Complex.ext <;> simp [jetShellSite]
  have hsize := torusFirstStep_period_jetShellSite_lower A hT (y - x)
    hper (sub_ne_zero.mpr hne.symm)
  rw [hsite] at hsize
  have hW := lastMode_liftedPort_winding_le G hc root P x₀ hx₀ child parent
    hchild hparent b hb hhop v w portX portY (jetShellSite (y - x)) hpX hpY
  rw [hsite, show portX - portY + (jetShellSite y - jetShellSite x) =
    (portX - jetShellSite x) - (portY - jetShellSite y) by abel] at hW
  let r := ‖portX - jetShellSite x‖
  let s := ‖portY - jetShellSite y‖
  have hsum :
      Real.sqrt ‖(portX - jetShellSite x) - (portY - jetShellSite y)‖ ≤
        Real.sqrt (1 + r) + Real.sqrt (1 + s) := by
    have htri : ‖(portX - jetShellSite x) - (portY - jetShellSite y)‖ ≤ r + s :=
      norm_sub_le _ _
    have hr : 0 ≤ 1 + r := by dsimp only [r]; positivity
    have hs : 0 ≤ 1 + s := by dsimp only [s]; positivity
    have hmul := mul_nonneg (Real.sqrt_nonneg (1 + r)) (Real.sqrt_nonneg (1 + s))
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hr, Real.sq_sqrt hs]
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [← Finset.mul_sum]
  calc
    _ ≤ a * (Real.sqrt (1 + r) + Real.sqrt (1 + s) + 2 * (∑ u, b u) +
        2 * ∑ u, Real.sqrt ‖child u - parent u‖) :=
      mul_le_mul_of_nonneg_left (by linarith [(Real.sqrt_le_sqrt hsize).trans hW]) ha
    _ = _ := by dsimp only [r, s]; ring

end TiltedIsing.Impl.Transfer
