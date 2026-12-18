-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceColorCount
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingCompleteBlock
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBranchingWeightedEngineering
import Mathlib.Tactic

/-! # Complete-degree counts for the positive one-source differences -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The normalized positive output mass pays the area ratio of four
and the usual outgoing degree factor. The derivative-jet weight is
already inside the rescaled Wick row
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRescaledColorRowMass_normalized_half_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {κ ρ s cΓ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s)
    (ζ : ℂ) {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (K : Fin r → SourceRGRawKernel) (α : Fin d.external → JetLeg)
    (x : Fin d.external → ℤ × ℤ) :
    let n := d.external
    let a := Real.sqrt (‖ζ⁻¹‖ / 2)
    let B := sourceRGRescaledColorRowMass g s cΓ d K α x
    ((ρ * Real.sqrt (s / 2)) ^ n / (n.factorial : ℝ)) * ‖ζ⁻¹‖ ^ (n / 2) *
        sourceAnchoredAreaWeight κ (s / 2) 0 x * B ≤
      4 * (a * (ρ * Real.sqrt s)) ^ n *
        (sourceAnchoredAreaWeight κ s 0 x * B / (n.factorial : ℝ)) := by
  intro n a B
  have hB : 0 ≤ B := by
    unfold B sourceRGRescaledColorRowMass sourceRGAlternatingMarkedRowMass
      jetKernelOneStepKernelMajorant jetKernelOneStepWickMajorant
    positivity
  have harea : sourceAnchoredAreaWeight κ (s / 2) 0 x ≤
      4 * sourceAnchoredAreaWeight κ s 0 x := by
    have hscale : ((s / 2) ^ 2)⁻¹ = 4 * (s ^ 2)⁻¹ := by field_simp <;> ring
    unfold sourceAnchoredAreaWeight
    rw [hscale, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (jetPositionWeight_scale_mono _ hκ (by linarith : s / 2 ≤ s)) (by positivity)
  have hn : n = 2 * (n / 2) := (Nat.two_mul_div_two_of_even d.external_even).symm
  have hpow : (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2) =
      (a * (ρ * Real.sqrt s)) ^ n := by
    have h : ‖ζ⁻¹‖ ^ (n / 2) = Real.sqrt ‖ζ⁻¹‖ ^ n := by
      conv_lhs => rw [← Real.sq_sqrt (norm_nonneg ζ⁻¹), ← pow_mul, ← hn]
    rw [h, ← mul_pow]
    congr 1
    dsimp only [a]
    rw [mul_assoc, ← Real.sqrt_mul (by positivity : 0 ≤ s / 2),
      mul_left_comm _ ρ, ← Real.sqrt_mul (by positivity : 0 ≤ ‖ζ⁻¹‖ / 2)]
    congr 2
    ring
  calc
    _ = ((a * (ρ * Real.sqrt s)) ^ n / (n.factorial : ℝ)) *
        (sourceAnchoredAreaWeight κ (s / 2) 0 x * B) := by
      rw [div_mul_eq_mul_div, hpow]
      ring
    _ ≤ ((a * (ρ * Real.sqrt s)) ^ n / (n.factorial : ℝ)) *
        ((4 * sourceAnchoredAreaWeight κ s 0 x) * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right harea hB) (by positivity)
    _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
/-- The full half-scale positive difference mass for a fixed complete
degree vector, with the ordinary pinned budget in each unmarked slot.
The factorial is the connected branching factorial
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRescaledColorRowMass_branchBlock_le_of_completeDegreeMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ ρ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    {r : ℕ} (f : Fin (r + 1) → ℕ) (hf : ∀ i, 2 ≤ f i ∧ Even (f i))
    (root : Fin (r + 1)) (U : Fin (r + 1) → SourceRGRawKernel)
    (hU : ∀ i, i ≠ root → ∀ α x t, ‖U i (f i) α (fun j => x j + t)‖ = ‖U i (f i) α x‖)
    (ζ : ℂ) :
    let d i := f i - 2
    let F i := sourceRGChildMassTerm (i = root) (0 : Fin (d i + 2)) κ s 0 (U i)
    (∀ i, Summable (F i)) →
    let X (z : SourceRGBilinearOutgoingSector f) :=
      (Fin z.datum.external → JetLeg) × (Fin z.datum.external → ℤ × ℤ)
    let B (z : SourceRGBilinearOutgoingSector f) (u : X z) :=
      let n := z.datum.external
      4 * ((r + 1).factorial : ℝ)⁻¹ *
        (Real.sqrt (‖ζ⁻¹‖ / 2) * (ρ * Real.sqrt s)) ^ n *
        (sourceAnchoredAreaWeight κ s 0 u.2 *
          sourceRGRescaledColorRowMass g s cΓ z.datum U u.1 u.2 / (n.factorial : ℝ))
    Summable (fun z : Σ z, X z => B z.1 z.2) ∧
      (∑' z : Σ z, X z, B z.1 z.2) ≤
        jetKernelOneStepCountedBranching f
          (Real.sqrt (‖ζ⁻¹‖ / 2)) (Real.sqrt cΓ / ρ) (c₁ / cΓ) *
          ∏ i, ((ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) * ∑' y, F i y := by
  classical
  intro d F hF X B
  have hd i : d i + 2 = f i := Nat.sub_add_cancel (hf i).1
  have heven i : Even (d i + 2) := (hd i).symm ▸ (hf i).2
  let E := sourceRGBilinearOutgoingRetained d
  let Sel (e : E) := JetKernelOneStepSelections (fun i => d i + 2) e.val
  let K := SourceRGBilinearOutgoingSector f
  let a := Real.sqrt (‖ζ⁻¹‖ / 2)
  let M i := ∑' y, F i y
  have hM i : 0 ≤ M i := by
    apply tsum_nonneg
    intro y
    unfold F sourceRGChildMassTerm jetPositionWeight
    split_ifs <;> positivity
  have ht (i : Fin (r + 1)) (hi : i ≠ root) :
      ∀ α x t, ‖U i (d i + 2) α (fun j => x j + t)‖ = ‖U i (d i + 2) α x‖ := by
    rw [hd]
    exact hU i hi
  have hmass (e : E) := sourceRGRescaledColorRowMass_colorSum_le_of_completeDegreeMass
    G d e.val root (fun _ => 0) U ht hF
  have hB (z : K) : Summable (B z) := by
    exact ((hmass z.1).1 z.2.1 z.2.2).mul_left _
  have hB₀ (z : K) (u : X z) : 0 ≤ B z u := by
    unfold B sourceAnchoredAreaWeight sourceRGRescaledColorRowMass
      sourceRGAlternatingMarkedRowMass jetKernelOneStepKernelMajorant jetKernelOneStepWickMajorant
      jetPositionWeight
    positivity
  have hS : Summable (fun z : Σ z, X z => B z.1 z.2) :=
    (summable_sigma_of_nonneg (fun z => hB₀ z.1 z.2)).mpr ⟨hB, Summable.of_finite⟩
  refine ⟨hS, ?_⟩
  rw [hS.tsum_sigma' hB, tsum_fintype]
  change (∑ z : K, ∑' u, B z u) ≤ _
  dsimp only [K, SourceRGBilinearOutgoingSector]
  simp only [Fintype.sum_sigma]
  let C (e : Fin (r + 1) → ℕ) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
      ∏ i, ((d i + 2).choose (e i) : ℝ) * a ^ (e i) *
        (Real.sqrt cΓ / ρ) ^ (d i + 2 - e i)
  let Y := (4 * ((c₁ / cΓ) ^ r / ((r + 1).factorial : ℝ))) *
    ∏ i, ((ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) * M i
  have hfinite (e : E) :
      (∑ S : Sel e, ∑ c : JetKernelOneStepColorFiber d e.val S, ∑' u, B ⟨e, S, c⟩ u) ≤
        Y * C e.val := by
    obtain ⟨hle, hret, hdeg, hq⟩ := sourceRGBilinearOutgoingRetained_spec heven e.property
    let k := (∑ i, e.val i) / 2 - 1
    let q := ((∑ i, (d i + 2)) - ∑ i, e.val i) / 2
    let b := 4 * ((r + 1).factorial : ℝ)⁻¹ * (a * (ρ * Real.sqrt s)) ^ (2 * k + 2)
    have hb : 0 ≤ b := by dsimp only [b, a]; positivity
    let datum (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d e.val S c
    let row (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S) (u : X ⟨e, S, c⟩) :=
      sourceAnchoredAreaWeight κ s 0 u.2 *
        sourceRGRescaledColorRowMass g s cΓ (datum S c) U u.1 u.2 /
        ((datum S c).external.factorial : ℝ)
    have hterm (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S) :
        (∑' u, B ⟨e, S, c⟩ u) = b * ∑' u, row S c u := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro u
      have hn : (datum S c).external = 2 * k + 2 :=
        (datum S c).external_eq.trans hret
      change (4 * ((r + 1).factorial : ℝ)⁻¹ *
        (a * (ρ * Real.sqrt s)) ^ (datum S c).external) * row S c u = b * row S c u
      rw [hn]
    simp_rw [hterm, ← Finset.mul_sum]
    have heng := sourceRGBranchingAnchored_selection_engineering
      (k := k + 1) (q := q) d e.val hle (by dsimp only [k]; omega)
      (by dsimp only [k, q]; omega) hq M a ρ s c₁ cΓ hρ G.scale_pos G.gram_pos
    rw [show 2 * (k + 1) = 2 * k + 2 by omega] at heng
    have hcol := (hmass e).2
    change (∑ S : Sel e, ∑ c : JetKernelOneStepColorFiber d e.val S, ∑' u, row S c u) ≤ _ at hcol
    refine (mul_le_mul_of_nonneg_left hcol hb).trans_eq ?_
    dsimp only [b, q, C, Y]
    simp only [div_eq_mul_inv] at heng ⊢
    linear_combination 4 * heng
  have hsub : E ⊆ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1)) := fun e he =>
    Fintype.mem_piFinset.mpr (fun i =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((sourceRGBilinearOutgoingRetained_spec heven he).1 i)))
  have hC (e : Fin (r + 1) → ℕ) : 0 ≤ C e := by dsimp only [C, a]; positivity
  have hY : 0 ≤ Y := by
    dsimp only [Y]
    apply mul_nonneg (by positivity [G.line_pos, G.gram_pos])
    exact Finset.prod_nonneg (fun i _ => mul_nonneg (by positivity) (hM i))
  calc
    _ ≤ ∑ e : E, Y * C e.val := Finset.sum_le_sum fun e _ => hfinite e
    _ = Y * ∑ e ∈ E, C e := by
      rw [← Finset.mul_sum, Finset.sum_subtype E (fun _ => Iff.rfl)]
    _ ≤ Y * ∑ e ∈ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1)), C e :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hC e)) hY
    _ = _ := by
      rw [show f = (fun i => d i + 2) from (funext hd).symm]
      dsimp only [Y, C, a, M, jetKernelOneStepCountedBranching]
      rw [Nat.add_sub_cancel]
      ring

end TiltedIsing.Impl.RG
