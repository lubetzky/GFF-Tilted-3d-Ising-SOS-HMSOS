-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeMarkedNorm
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletWinding
import Mathlib.Tactic

/-! # Distance weight of the surviving ultraviolet ports -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped BigOperators

private theorem ultravioletJetDistance_le_liftedPort
    (Γ : AddSubgroup (ℤ × ℤ)) (x y : ℤ × ℤ) :
    finiteVolumeJetDistance Γ
      ((x : (ℤ × ℤ) ⧸ Γ) - (y : (ℤ × ℤ) ⧸ Γ)) ≤ ‖jetShellSite x - jetShellSite y‖ := by
  change finiteVolumeJetDistance Γ (QuotientAddGroup.mk' Γ x - QuotientAddGroup.mk' Γ y) ≤ _
  rw [← map_sub (QuotientAddGroup.mk' Γ) x y]
  apply (finiteVolumeJetDistance_le_lift Γ (x - y)).trans
  have h : jetShellSite (x - y) = jetShellSite x - jetShellSite y := by
    apply Complex.ext <;> simp [jetShellSite]
  rw [← h, Prod.norm_def]
  exact max_le (by simpa [rgIntegerDisplacement, jetShellSite, Real.norm_eq_abs] using
      Complex.abs_re_le_norm (jetShellSite (x - y)))
    (by simpa [rgIntegerDisplacement, jetShellSite, Real.norm_eq_abs] using
      Complex.abs_im_le_norm (jetShellSite (x - y)))

private theorem ultravioletPort_sqrtNorm_sub_le (x y z : ℂ) :
    Real.sqrt ‖x - z‖ ≤ Real.sqrt ‖x - y‖ + Real.sqrt ‖y - z‖ := by
  have ht : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x - y) (y - z)
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  nlinarith [Real.sq_sqrt (norm_nonneg (x - y)), Real.sq_sqrt (norm_nonneg (y - z)),
    mul_nonneg (Real.sqrt_nonneg ‖x - y‖) (Real.sqrt_nonneg ‖y - z‖)]

/-- The diameter weight of the surviving fields is paid by at most two
root paths in the same lifted forest. The tree lines are charged at
their lifted lengths and each input size is charged at most twice.
The displacement to each actual external output has its own row weight,
as in the winding argument of the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem lastMode_liftedPort_outputDiameterWeight_le
    (Γ : AddSubgroup (ℤ × ℤ))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hc : G.Connected)
    (root : V) (P : V → Set ℂ) (x₀ : ℂ) (hx₀ : x₀ ∈ P root)
    (child parent : {v : V // v ≠ root} → ℂ)
    (hchild : ∀ v, child v ∈ P v.val)
    (hparent : ∀ v, parent v ∈ P (renormalizedAnchorParent G hc root v))
    (b : V → ℝ) (hb : ∀ v, 0 ≤ b v)
    (hhop : ∀ v x y, x ∈ P v → y ∈ P v → Real.sqrt ‖x - y‖ ≤ b v)
    {n : ℕ} (owner : Fin n → V) (port : Fin n → ℤ × ℤ)
    (hz : ∀ i, jetShellSite (port i) ∈ P (owner i))
    (z : Fin n → (ℤ × ℤ) ⧸ Γ)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ z)) ≤
      (∏ v, Real.exp (2 * κ * Real.sqrt s * b v)) *
        (∏ v, Real.exp (2 * κ * Real.sqrt s * Real.sqrt ‖child v - parent v‖)) *
          ∏ i, Real.exp (2 * κ * Real.sqrt s *
            torusFirstTreesQuotientEdgeCost Γ (port i : (ℤ × ℤ) ⧸ Γ) (z i)) := by
  classical
  let p (i : Fin n) : (ℤ × ℤ) ⧸ Γ := port i
  let extCost (i : Fin n) := torusFirstTreesQuotientEdgeCost Γ (p i) (z i)
  let cost := 2 * (∑ v, b v) + 2 * (∑ v, Real.sqrt ‖child v - parent v‖) +
    2 * ∑ i, extCost i
  have hcost : 0 ≤ cost := by
    dsimp [cost]
    have hbSum : 0 ≤ ∑ v, b v := Finset.sum_nonneg (fun v _ => hb v)
    have hextSum : 0 ≤ ∑ i, extCost i := Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
    positivity
  have hlift (i : Fin n) : ∃ v : ℤ × ℤ, (v : (ℤ × ℤ) ⧸ Γ) = z i ∧
      Real.sqrt ‖jetShellSite v - jetShellSite (port i)‖ ≤ extCost i := by
    obtain ⟨x, hx, hdist⟩ := infraredTorusDistance_attained Γ (z i - p i)
    refine ⟨x + port i, ?_, ?_⟩
    · change QuotientAddGroup.mk' Γ (x + port i) = _
      rw [map_add, show QuotientAddGroup.mk' Γ x = z i - p i from hx]
      exact sub_add_cancel _ _
    · have hadd : jetShellSite (x + port i) - jetShellSite (port i) = jetShellSite x := by
        apply Complex.ext <;> simp [jetShellSite]
      have hnorm : ‖jetShellSite x‖ = momentumNorm (x.1, x.2) := by
        simp [jetShellSite, Complex.norm_def, Complex.normSq_apply, momentumNorm, pow_two]
      rw [hadd, hnorm, ← hdist]
      unfold extCost torusFirstTreesQuotientEdgeCost
      rw [← neg_sub, torusFirstTrees_quotientDistance_neg]
      exact Real.sqrt_le_sqrt (by linarith)
  choose lift hlift hleg using hlift
  have hpair (i j : Fin n) : Real.sqrt ‖jetShellSite (lift i) - jetShellSite (lift j)‖ ≤ cost := by
    let x := jetShellSite (port i)
    let y := jetShellSite (port j)
    have h := lastMode_liftedPort_winding_le G hc root P x₀ hx₀ child parent hchild hparent
      b hb hhop (owner j) (owner i) y x (x - y) (hz j) (hz i)
    rw [show y - x + (x - y) = 0 by abel, norm_zero, Real.sqrt_zero, zero_add] at h
    have hi := Finset.single_le_sum (f := extCost) (fun i _ => Real.sqrt_nonneg _)
      (Finset.mem_univ i)
    have hj := Finset.single_le_sum (f := extCost) (fun i _ => Real.sqrt_nonneg _)
      (Finset.mem_univ j)
    have h₁ := ultravioletPort_sqrtNorm_sub_le (jetShellSite (lift i)) x (jetShellSite (lift j))
    have h₂ := ultravioletPort_sqrtNorm_sub_le x y (jetShellSite (lift j))
    have h₃ := hleg i
    have h₄ := hleg j
    rw [norm_sub_rev] at h₄
    dsimp only [cost]
    linarith
  have hdiam : finiteVolumeJetDiameter Γ z ≤ cost ^ 2 := by
    unfold finiteVolumeJetDiameter
    rw [← Real.coe_toNNReal (cost ^ 2) (sq_nonneg cost), NNReal.coe_le_coe]
    apply Finset.sup_le
    intro ij _
    apply Real.toNNReal_mono
    rw [← hlift ij.1, ← hlift ij.2]
    refine (ultravioletJetDistance_le_liftedPort Γ (lift ij.1) (lift ij.2)).trans ?_
    exact (Real.sqrt_le_iff.mp (hpair ij.1 ij.2)).2
  have hroot : Real.sqrt (finiteVolumeJetDiameter Γ z) ≤ cost :=
    Real.sqrt_le_iff.mpr ⟨hcost, hdiam⟩
  rw [Real.sqrt_mul hs, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_sum,
    ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [← Finset.mul_sum]
  calc
    _ ≤ κ * (Real.sqrt s * cost) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)) hκ
    _ = _ := by dsimp [cost, extCost, p]; ring

end TiltedIsing.Impl.Transfer
