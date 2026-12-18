-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointRootClusterMass
import TiltedIsing.Impl.RG.JetKernelOneStepMajorant
import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumDegreeReserve
import Mathlib.Tactic

/-! # Absolute complete-word vacuum mass with one marked root -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- At fixed complete input words and one marked slot, the sum of
absolute vacuum contributions obeys the anchored tree bound. The norm
is taken before the sum over all spatial and jet assignments, as
required for the degree and colour fibres of the sampled scalar
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_quotientAnchoredVacuumWordMass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (κ s Λ : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (hΛ : 0 ≤ Λ)
    (hline : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (anchor : Q[Γ])
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (N : Fin (r + 1) → ℝ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1)
    (heven : ∀ i, Even (a.words i).length) :
    let W (i : Fin (r + 1)) (y : Fin (a.words i).length → JetLeg × Q[Γ]) :=
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y j).2)
    (∀ i, i ≠ root →
      (∑ y : {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0},
        W i y.val * ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ N i) →
    ((∑ y : Fin (a.words root).length → JetLeg × Q[Γ],
        ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor (fun j => (y j).2))) *
          ‖K root (fun j => (y j).1) (fun j => (y j).2)‖) ≤ N root) →
    (∑ y : Fin (q + q + 0) → JetLeg × Q[Γ],
      ‖jetKernelOneStepInputProduct a K y *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g
          (fun i => y (Fin.castAdd 0 i)))‖) ≤
      s ^ 2 * ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
        Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = i})) : ℝ) *
        ((∏ i, N i) * Λ ^ r)) := by
  intro W hrelative hmarked
  let V (_ : Fin 0 → JetLeg) (x : Fin 0 → Q[Γ]) :=
    (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor x)
  have hmajor := witnessEndpoint_quotientRootClusterMajorant_le Γ a g ht κ s Λ hκ hs
    hΛ hline root pivot anchor K hK N hrelative hmarked
  let mass (y : Fin (q + q + 0) → JetLeg × Q[Γ]) :=
    ‖jetKernelOneStepInputProduct a K y *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance g (fun i => y (Fin.castAdd 0 i)))‖
  have hpoint (y : Fin (q + q + 0) → JetLeg × Q[Γ]) :
      (s ^ 2)⁻¹ * mass y ≤ jetKernelOneStepCompleteMajorant a g K 1 V y := by
    let z (i : Fin (q + q)) := y (Fin.castAdd 0 i)
    let C := jetKernelOneStepCovariance g z
    let x (i : Fin 0) := (y (Fin.natAdd (q + q) i)).2
    have hw : (s ^ 2)⁻¹ ≤ V (fun i => (y (Fin.natAdd (q + q) i)).1) x := by
      calc
        _ = (s ^ 2)⁻¹ * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))) (by positivity)
    have hc := jetKernelOneStep_cumulant_le_majorant a heven C
      (fun i => A (z (Fin.castAdd q i))) (fun i => B (z (Fin.natAdd q i))) 1
      zero_le_one (fun i j => hg _ _) (fun i => hA _) (fun i => hB _)
    have hcoef : 0 ≤ V (fun i => (y (Fin.natAdd (q + q) i)).1) x :=
      (inv_nonneg.mpr (sq_nonneg s)).trans hw
    change (s ^ 2)⁻¹ * ‖jetKernelOneStepInputProduct a K y * renormalizedVertexCumulant a C‖ ≤
      (V (fun i => (y (Fin.natAdd (q + q) i)).1) x * ‖jetKernelOneStepInputProduct a K y‖) *
        jetKernelOneStepWickMajorant a C 1
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) hc
      (norm_nonneg _) (mul_nonneg hcoef (norm_nonneg _))
  have hsum := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hpoint y)
  rw [← Finset.mul_sum, ← div_eq_inv_mul] at hsum
  exact ((div_le_iff₀ (sq_pos_of_pos hs)).mp (hsum.trans hmajor)).trans_eq (mul_comm _ _)

set_option backward.isDefEq.respectTransparency false in
/-- At a fixed assigned vacuum datum, restore the physical Gram factor
and divide by the logarithmic-order factorial. The bound has a
denominator equal to the number of slots and uses the same line cost
as the geometric colour-class sum, including at order one
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_quotientAnchoredVacuumWordMass_normalized_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (κ s Λ : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (hΛ : 0 ≤ Λ)
    (hline : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (anchor : Q[Γ])
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (N : Fin (r + 1) → ℝ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1)
    (heven : ∀ i, Even (a.words i).length)
    (ρ cGram : ℝ) (hρ : 0 < ρ) (hcGram : 0 ≤ cGram)
    (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1) :
    let W (i : Fin (r + 1)) (y : Fin (a.words i).length → JetLeg × Q[Γ]) :=
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y j).2)
    (∀ i, i ≠ root →
      (∑ y : {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0},
        W i y.val * ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ N i) →
    ((∑ y : Fin (a.words root).length → JetLeg × Q[Γ],
        ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor (fun j => (y j).2))) *
          ‖K root (fun j => (y j).1) (fun j => (y j).2)‖) ≤ N root) →
    let c := ((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q
    (∑ y : Fin (q + q + 0) → JetLeg × Q[Γ],
      ‖c * (jetKernelOneStepInputProduct a K y *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g
          (fun i => y (Fin.castAdd 0 i))))‖) ≤
      (s ^ 2 * (Λ / 2) ^ r / (r + 1)) * ∏ i, N i := by
  intro W hrelative hmarked c
  let count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
    Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = i}))
  have hmass := witnessEndpoint_quotientAnchoredVacuumWordMass_le Γ a g ht κ s Λ hκ hs hΛ
    hline root pivot anchor K hK N A B hg hA hB heven hrelative hmarked
  have hW i y : 0 ≤ W i y :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.exp_pos _).le
  have hN : ∀ i, 0 ≤ N i := by
    intro i
    by_cases hi : i = root
    · subst i
      exact (Finset.sum_nonneg fun y _ => mul_nonneg
        (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.exp_pos _).le) (norm_nonneg _)).trans hmarked
    · exact (Finset.sum_nonneg fun y _ => mul_nonneg (hW i y.val) (norm_nonneg _)).trans
        (hrelative i hi)
  have hdegree := witnessLastMode_vacuumDefect_degreeReserve_allOrders a
    ρ cGram Λ hρ hcGram hΛ hreserve
  have hfac : ‖c‖ * (count * Λ ^ r) ≤ (Λ / 2) ^ r / (r + 1) := by
    refine (show ‖c‖ * (count * Λ ^ r) ≤ witnessLastModeVacuumBranching Λ r from ?_).trans ?_
    · refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)).trans hdegree
      apply le_mul_of_one_le_left (by dsimp [count]; positivity)
      exact one_le_pow₀ (by norm_num)
    by_cases hr : r = 0
    · simp [hr, witnessLastModeVacuumBranching]
    have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    have hhalf : (1 / 2 : ℝ) / r ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hstep : 0 ≤ (Λ / 2) ^ r / (r + 1) := by positivity
    rw [witnessLastModeVacuumBranching, ite_eq_right hr, Nat.cast_add, Nat.cast_one, pow_succ]
    calc
      _ = ((Λ / 2) ^ r / (r + 1)) * ((1 / 2 : ℝ) / r) := by
        rw [show Λ / 2 = Λ * (1 / 2 : ℝ) by ring, mul_pow,
          one_div (((r : ℝ) + 1) * r), mul_inv_rev]
        ring
      _ ≤ _ := mul_le_of_le_one_right hstep hhalf
  simp only [norm_mul c]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hmass (norm_nonneg _)).trans ?_
  change ‖c‖ * (s ^ 2 * (count * ((∏ i, N i) * Λ ^ r))) ≤ _
  calc
    _ = s ^ 2 * (‖c‖ * (count * Λ ^ r)) * ∏ i, N i := by ring
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (sq_nonneg _))
        (Finset.prod_nonneg fun i _ => hN i)

end TiltedIsing.Impl.Transfer
