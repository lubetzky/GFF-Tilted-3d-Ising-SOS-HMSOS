-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineCoefficient
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl

import TiltedIsing.Impl.RG.CommonSignedTreeMarksWickJetTransport
import TiltedIsing.Impl.RG.JetKernelOneStepContraction
import TiltedIsing.Impl.RG.JetKernelOneStepInputMass
import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveGluing
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksWickSpatial
import Mathlib.Tactic

/-! # Absolute convergence at a distinguished covariance occurrence -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal InnerProductSpace

private theorem plainUnitLine {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl g κ s c₁ cΓ) (l m : JetLeg) :
    let F (x : Pt) := ‖jetKernelOneStepUnitPairing s cΓ g.value (l, x) (m, 0)‖
    Summable F ∧ (∑' x, F x) ≤ (c₁ / s) / (cΓ * s) := by
  intro F
  let gs := jetKernelOneStepJetPairing s g.value
  let w (x : Pt) := ‖gs (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x
  have he (x : Pt) :
      gs (l, x) (m, 0) = ((s : ℂ) ^ (l.2.order + m.2.order))⁻¹ * g.value (l, x) (m, 0) := by
    simp only [gs, jetKernelOneStepJetPairing, pow_add, mul_inv_rev]
    rw [mul_comm (((s : ℂ) ^ l.2.order)⁻¹)]
  have hws : Summable w := by
    simp only [w, he, norm_mul, mul_assoc]
    exact (S.line_summable l m).mul_left _
  have hwB : (∑' x, w x) ≤ c₁ / s := by
    dsimp only [w]
    simp_rw [he]
    exact (jetKernelOneStep_rescaled_tree_line s c₁ S.scale_pos (l.2.order + m.2.order)
      (fun x => g.value (l, x) (m, 0)) (jetKernelOneStepLineWeight κ s)
      (S.line_bound l m)).2
  have hc : 0 < cΓ * s := mul_pos S.gram_pos S.scale_pos
  have hle x : F x ≤ w x / (cΓ * s) := by
    have hweight : 1 ≤ jetKernelOneStepLineWeight κ s x :=
      Real.one_le_exp (mul_nonneg S.kappa_nonneg (Real.sqrt_nonneg _))
    change ‖((cΓ * s : ℝ) : ℂ)⁻¹ * gs (l, x) (m, 0)‖ ≤ w x / (cΓ * s)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg (gs (l, x) (m, 0))) hweight) hc.le
  have hf := (hws.div_const (cΓ * s)).of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨hf, (hf.tsum_le_tsum hle (hws.div_const _)).trans ?_⟩
  rw [tsum_div_const]
  exact div_le_div_of_nonneg_right hwB hc.le

private theorem markedSpatialMajorant_summable_of_rows {p : Fin 2 → ℝ × ℝ}
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (E : JetLeg × Pt → JetLeg × Pt → ℂ)
    (hE : ∀ t l m, E (l.1, l.2 + t) (m.1, m.2 + t) = E l m)
    (B : ℝ) (hB : 0 ≤ B)
    (hrows : ∀ l m : JetLeg, Summable (fun x : Pt => ‖E (l, x) (m, 0)‖) ∧
      (∑' x : Pt, ‖E (l, x) (m, 0)‖) ≤ B)
    (K : Fin (r + 1) → JetKernel p) (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    {κ b s : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s)
    (hK : ∀ i, (K i).FiniteAt κ b s) (hdeg : ∀ i, 2 ≤ (d.words i).length)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length) :
    Summable (fun z : {z : Fin (q + q + n) → JetLeg × Pt //
      (z ((d.words root).get (pivot root))).2 = 0} =>
      jetKernelOneStepCompleteMajorant d E
        (jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)) 1 (fun _ _ => 1) z.val) := by
  let M := jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)
  let A (i : Fin (r + 1)) (y : {y : Fin (d.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0}) :=
    ‖M i (fun j => (y.val j).1) (fun j => (y.val j).2)‖
  have hA (i : Fin (r + 1)) : Summable (A i) := by
    have hL : (d.words i).length = ((d.words i).length - 2) + 2 :=
      (Nat.sub_add_cancel (hdeg i)).symm
    have hw := ((hK i).masked_joint_of_length hb hs _ _ hL (pivot i) 1 (mask i)).1
    refine (hw.mul_left (s ^ 2)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro y
    simp only [one_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), A, M,
      jetKernelOneStepMaskedInput]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _)))
  let weight : (Fin n → JetLeg) → (Fin n → Pt) → ℝ := fun _ _ => 1
  let row (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex) :=
    jetKernelOneStepParentRow d E 0 1 root pivot h
  have hr h y i : Summable (row h y i) ∧ (∑' x, row h y i x) ≤ B := by
    simpa only [row, one_pow, one_mul] using
      jetKernelOneStepParentRow_summable d E hE 0 1 B
        (fun l m => by simpa only [jetKernelOneStepLineWeight, zero_mul, Real.exp_zero, mul_one]
          using (hrows l m).1)
        (fun l m => by simpa only [jetKernelOneStepLineWeight, zero_mul, Real.exp_zero, mul_one]
          using (hrows l m).2) root pivot h y i
  refine (jetKernelOneStep_complete_spatial_bound_at_anchor d E M
    (fun i α x t => by dsimp only [M]; rw [jetKernelOneStepMaskedInput_translate, norm_mul,
      renormalizedLatticeCharacter_norm, mul_one]) 1 zero_le_one weight (fun _ _ => zero_le_one)
    root pivot (fun _ _ => 1) (fun i => ∑' y, A i y) (fun _ _ => zero_le_one)
    (fun i => by simpa only [one_mul] using hA i) (fun _ => by simp only [one_mul, A]; exact le_rfl)
    row B hB (fun _ _ _ _ => by simp only [row, jetKernelOneStepParentRow, one_pow, one_mul,
      jetKernelOneStepLineWeight, zero_mul, Real.exp_zero, mul_one]; exact norm_nonneg _)
    (fun h y i => (hr h y i).1) (fun h y i => (hr h y i).2) ?_).1
  intro h y x
  apply le_of_eq
  have hh := jetKernelOneStep_parent_rows_product d E hE 0 1 root pivot h y x
  simp only [jetKernelOneStepHistoryLineWeight, jetKernelOneStepLineWeight, zero_mul,
    Real.exp_zero, one_mul, mul_one, one_pow, Finset.prod_const] at hh
  simp only [row, weight, Finset.prod_const_one, one_mul]
  rw [hh]
  apply Finset.prod_congr
  · ext v
    simp only [Finset.mem_univ]
  · intro v _
    rfl

/-- Absolute convergence of an original marked Wick row at any pinned
root occurrence. The children need finite norms at this shell. Both
covariances use their own primitive line and Gram bounds, and the
positive line envelope covers either covariance at every selected slot. -/
theorem wickSineMarkedCompleteRow_summable_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    {g dg : JetKernelOneStepPairingData p} {κ κ' θ b s c₁ cΓ c₁' cΓ' : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (T : JetKernelTreeShellControl dg κ' s c₁' cΓ')
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p)
    (hθ : 0 ≤ θ) (hb : 0 < b) (hK : ∀ i, (K i).FiniteAt θ b s)
    (hdeg : ∀ i, 2 ≤ (d.words i).length)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length) :
    Summable (fun z : {z : Fin (q + q + (n + 1)) → JetLeg × Pt //
        (z ((d.words root).get (pivot root))).2 = 0} =>
      wickSineMarkedCompleteRow d h g dg s o mask K z.val) := by
  letI baseNorm := S.normedGroup
  letI baseGram := S.innerSpace
  letI directionNorm := T.normedGroup
  letI directionGram := T.innerSpace
  let G := jetKernelOneStepUnitPairing s cΓ g.value
  let H := jetKernelOneStepUnitPairing s cΓ' dg.value
  let γ := cΓ' / cΓ
  have hγ : 0 < γ := div_pos T.gram_pos S.gram_pos
  let D (l m : JetLeg × Pt) := (γ : ℂ) * H l m
  let E (l m : JetLeg × Pt) : ℂ := (‖G l m‖ + ‖H l m‖ : ℝ)
  let M := jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)
  obtain ⟨hG, hGA, hGB⟩ := jetKernelOneStep_unit_gram s cΓ S.scale_pos S.gram_pos g.value
    S.left S.right S.gram S.left_bound S.right_bound
  obtain ⟨hH, hHA, hHB⟩ := jetKernelOneStep_unit_gram s cΓ' T.scale_pos T.gram_pos dg.value
    T.left T.right T.gram T.left_bound T.right_bound
  have hHle l m : ‖H l m‖ ≤ 1 := by
    rw [show H l m = _ from hH l m]
    exact (norm_inner_le_norm _ _).trans
      (by simpa only [one_mul] using mul_le_mul (hHA l) (hHB m) (norm_nonneg _) zero_le_one)
  have hEnorm l m : ‖E l m‖ = ‖G l m‖ + ‖H l m‖ :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (by positivity))
  have hDnorm l m : ‖D l m‖ = γ * ‖H l m‖ := by
    dsimp only [D]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ.le]
  have hEt t l m : E (l.1, l.2 + t) (m.1, m.2 + t) = E l m := by
    simp only [E, G, H, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, g.translate, dg.translate]
  let B := (c₁ / s) / (cΓ * s) + (c₁' / s) / (cΓ' * s)
  have hB : 0 ≤ B := by dsimp only [B]; positivity [S.line_pos, S.scale_pos, S.gram_pos, T.line_pos, T.gram_pos]
  have hrows l m : Summable (fun x : Pt => ‖E (l, x) (m, 0)‖) ∧
      (∑' x : Pt, ‖E (l, x) (m, 0)‖) ≤ B := by
    obtain ⟨h₁, h₁B⟩ := plainUnitLine S l m
    obtain ⟨h₂, h₂B⟩ := plainUnitLine T l m
    simp_rw [hEnorm]
    exact ⟨h₁.add h₂, (h₁.tsum_add h₂).trans_le (add_le_add h₁B h₂B)⟩
  have hmajor := markedSpatialMajorant_summable_of_rows d E hEt B hB hrows K mask
    hθ hb S.scale_pos hK hdeg root pivot
  let Z := {z : Fin (q + q + (n + 1)) → JetLeg × Pt // (z ((d.words root).get (pivot root))).2 = 0}
  let A (z : Z) := jetKernelOneStepCompleteMajorant d E M 1 (fun _ _ => 1) z.val
  change Summable A at hmajor
  let f (z : Z) := wickSineMarkedCompleteRow d h g dg s o mask K z.val
  let c : ℂ := (cΓ * s : ℝ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos S.gram_pos S.scale_pos).ne'
  have hg l m : jetKernelOneStepJetPairing s g.value l m = c * G l m := by
    simp only [G, jetKernelOneStepUnitPairing, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, c]
  have hdg l m : jetKernelOneStepJetPairing s dg.value l m = c * D l m := by
    have hc' : ((cΓ' * s : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos T.gram_pos T.scale_pos).ne'
    have he : c * (γ : ℂ) = ((cΓ' * s : ℝ) : ℂ) := by
      dsimp only [c, γ]
      push_cast
      have hn : (cΓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr S.gram_pos.ne'
      field_simp
    rw [show c * D l m = (c * (γ : ℂ)) * H l m by unfold D; rw [mul_assoc], he]
    simp only [H, jetKernelOneStepUnitPairing, ← mul_assoc, mul_inv_cancel₀ hc', one_mul]
  let e := ENNReal.ofReal ((4 / 5 : ℝ) ^ q)
  have he : e ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hp z : e * ‖f z‖ₑ ≤ ‖c ^ q‖ₑ * (ENNReal.ofReal (250 * γ) * ENNReal.ofReal (A z)) := by
    let v (i : Fin (q + q)) := z.val (Fin.castAdd (n + 1) i)
    let C := jetKernelOneStepCovariance G v
    let dC := jetKernelOneStepCovariance D v
    let P := jetKernelOneStepInputProduct d M z.val
    have hscale : f z = P * (c ^ q * wickHistoryMarkedOccurrence d h C dC o) := by
      unfold f wickSineMarkedCompleteRow
      simp_rw [hg, hdg]
      have hw := wickHistoryMarkedOccurrence_scale_slots d h (fun _ => c) (fun _ => 1) C dC o
      change P * wickHistoryMarkedOccurrence d h (fun i j => c * C i j)
        (fun i j => c * dC i j) o = _
      simpa only [mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow] using
        congrArg (fun x => P * x) hw
    have hlocal : e * ‖wickHistoryMarkedOccurrence d h C dC o‖ₑ ≤
        wickSineNormalizedMarkMass d h C dC q :=
      (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ o)).trans
        (wickHistoryMarkedOccurrence_mass_le d h C dC q)
    have hglobal := jetWickCompleteAbsoluteMarks_le d G D E M (fun _ _ => 1)
      (fun _ _ => zero_le_one) (jetKernelOneStepUnitVector s cΓ S.left)
      (jetKernelOneStepUnitVector s cΓ S.right) γ hγ.le hG hGA hGB
      (fun l m => by rw [hEnorm]; exact le_add_of_nonneg_right (norm_nonneg _))
      (fun l m => by rw [hDnorm, hEnorm]; gcongr; exact le_add_of_nonneg_left (norm_nonneg _))
      (fun l m => by rw [hDnorm]; exact mul_le_of_le_one_right hγ.le (hHle l m))
      (le_refl q) z.val
    rw [hscale, enorm_mul, enorm_mul]
    calc
      _ = ‖c ^ q‖ₑ * (‖P‖ₑ * (e * ‖wickHistoryMarkedOccurrence d h C dC o‖ₑ)) := by ac_rfl
      _ ≤ ‖c ^ q‖ₑ * jetWickCompleteAbsoluteMarks d G D M (fun _ _ => 1) q z.val := by
        apply mul_le_mul_right
        unfold jetWickCompleteAbsoluteMarks
        rw [one_mul, ofReal_norm]
        apply mul_le_mul_right
        change _ ≤ ∑ h' : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex,
          wickSineNormalizedMarkMass d h' C dC q
        exact hlocal.trans (Finset.single_le_sum
          (f := fun h' => wickSineNormalizedMarkMass d h' C dC q) (fun _ _ => bot_le) (Finset.mem_univ h))
      _ ≤ _ := mul_le_mul_right hglobal _
  have hAn z : 0 ≤ A z := by
    unfold A jetKernelOneStepCompleteMajorant jetKernelOneStepWickMajorant
    positivity
  have hfinite : (∑' z : Z, e * ‖f z‖ₑ) < ⊤ := by
    refine (ENNReal.tsum_le_tsum hp).trans_lt ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hAn hmajor]
    exact ENNReal.mul_lt_top enorm_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  rw [ENNReal.tsum_mul_left] at hfinite
  have hf : (∑' z : Z, ‖f z‖ₑ) ≠ ⊤ := by
    intro hh
    rw [hh, ENNReal.mul_top he] at hfinite
    exact lt_irrefl _ hfinite
  exact ((ENNReal.summable_toReal hf).congr (fun z => toReal_enorm (f z))).of_norm

end TiltedIsing.Impl.RG.Packet3
