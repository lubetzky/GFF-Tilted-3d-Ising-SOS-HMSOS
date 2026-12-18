-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfSeries
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBranchingWeightedEngineering
import Mathlib.Tactic

/-! # Counted local branching on the anchored bulk chart -/

public section

namespace TiltedIsing.Impl.RG

open scoped Classical

/-- Sum the exact local readout row over retained selections and colors
at fixed complete degrees. The resulting bound has the same retained
and contracted leg count as the remainder sum and contains the product
of ordinary child masses. This version charges the full anchored
marked input mass (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawBranchingLocalBlock_le_of_completeDegreeMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s c₁ cΓ ρ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    {r : ℕ} (d : Fin (r + 1) → ℕ) (root : Fin (r + 1))
    (pivot : ∀ i, Fin (d i + 2)) (U : Fin (r + 1) → SourceRGRawKernel)
    (hU : ∀ i, i ≠ root → ∀ α x t,
      ‖U i (d i + 2) α (fun f => x f + t)‖ = ‖U i (d i + 2) α x‖)
    (ζ : ℂ) (w w' : Fin 2) (E : Finset (Fin (r + 1) → ℕ))
    (q : (Fin (r + 1) → ℕ) → ℕ)
    (hE : ∀ e ∈ E, (∀ i, e i ≤ d i + 2) ∧ (∑ i, e i) = 2 ∧
      (∑ i, (d i + 2)) = 2 * q e + 2 ∧ r ≤ q e) :
    let F i := sourceRGChildMassTerm (i = root) (pivot i) κ s 0 (U i)
    (∀ i, Summable (F i)) →
    let Sel (e : E) := JetKernelOneStepSelections (fun i => d i + 2) e.val
    let datum (e : E) (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d e.val S c
    let α : Fin 2 → JetLeg :=
      ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)]
    let T (e : E) (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S) (x : Fin 2 → ℤ × ℤ) :=
      ((r + 1).factorial : ℂ)⁻¹ *
        (ζ⁻¹ * sourceRGRawColorContraction g (r + 1) (datum e S c) U 2 α x)
    (∀ e S c, Summable (fun x => ‖T e S c x‖)) ∧
      (∑ e : E, ∑ S : Sel e, ∑ c : JetKernelOneStepColorFiber d e.val S, ∑' x, ‖T e S c x‖) ≤
        (s / ρ ^ 2) *
          jetKernelOneStepCountedBranching (fun i => d i + 2)
            (Real.sqrt (‖ζ⁻¹‖ / 2)) (Real.sqrt cΓ / ρ) (c₁ / cΓ) *
          ∏ i, ((ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) * ∑' y, F i y := by
  intro F hF Sel datum α T
  let M i := ∑' y, F i y
  have hM i : 0 ≤ M i := by
    apply tsum_nonneg
    intro y
    unfold F sourceRGChildMassTerm jetPositionWeight
    split_ifs <;> positivity
  let a := Real.sqrt (‖ζ⁻¹‖ / 2)
  let τ := Real.sqrt cΓ / ρ
  let lam := c₁ / cΓ
  let A i := (ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ) * M i
  let B (e : E) (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S)
      (y : (Fin (datum e S c).external → JetLeg) × (Fin (datum e S c).external → ℤ × ℤ)) :=
    sourceAnchoredAreaWeight κ s 0 y.2 *
      (s ^ jetWordOrder y.1 * ‖sourceRGRawColorContraction g (r + 1) (datum e S c) U
        (datum e S c).external y.1 y.2‖) / ((datum e S c).external.factorial : ℝ)
  have hB (e : E) := sourceRGBranchingAnchoredColorSum_le_of_completeDegreeMass
    G d e.val root pivot U hU hF
  let factor := 2 * s ^ 2 * ‖ζ⁻¹‖ / ((r + 1).factorial : ℝ)
  have hfactor : 0 ≤ factor := by dsimp only [factor]; positivity
  have hs := G.scale_pos
  have hrow (e : E) (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S) :
      Summable (fun x => ‖T e S c x‖) ∧ (∑' x, ‖T e S c x‖) ≤ factor * ∑' y, B e S c y := by
    let V := sourceRGRawColorContraction g (r + 1) (datum e S c) U
    let J (n : ℕ) (y : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) :=
      sourceAnchoredAreaWeight κ s 0 y.2 * (s ^ jetWordOrder y.1 * ‖V n y.1 y.2‖) /
        (n.factorial : ℝ)
    have hn : (datum e S c).external = 2 :=
      (datum e S c).external_eq.trans (hE e e.property).2.1
    let total : ℝ := ∑' y, B e S c y
    have hJ : Summable (J (datum e S c).external) ∧
        (∑' y, J (datum e S c).external y) ≤ total :=
      ⟨(hB e).1 S c, le_rfl⟩
    rw [hn] at hJ
    have hTwo : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    obtain ⟨hpos, hbound⟩ := sourceRGRaw_zeroJetMass_of_anchoredJetMass
      G.kappa_nonneg hs V ζ w w' (by simpa only [J, hTwo] using hJ.1)
      (by simpa only [J, hTwo] using hJ.2)
    have ht (x : Fin 2 → ℤ × ℤ) :
        ‖T e S c x‖ = ((r + 1).factorial : ℝ)⁻¹ * ‖ζ⁻¹ * V 2 α x‖ := by
      simp only [T, V, norm_mul, norm_inv, Complex.norm_natCast]
    simp_rw [ht]
    refine ⟨hpos.mul_left _, ?_⟩
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by dsimp only [factor]; ring)
  refine ⟨fun e S c => (hrow e S c).1, ?_⟩
  let X (e : Fin (r + 1) → ℕ) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
      ∏ i, ((d i + 2).choose (e i) : ℝ) * a ^ (e i) * τ ^ (d i + 2 - e i)
  let Y := (4 * s / ρ ^ 2) * (lam ^ r / ((r + 1).factorial : ℝ)) * ∏ i, A i
  have hζ : 2 * s ^ 2 * ‖ζ⁻¹‖ = (4 * s / ρ ^ 2) * (a * (ρ * Real.sqrt s)) ^ 2 := by
    dsimp only [a]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hs.le]
    field_simp
    ring
  have hfinite (e : E) :
      (∑ S : Sel e, ∑ c : JetKernelOneStepColorFiber d e.val S, ∑' x, ‖T e S c x‖) ≤ Y * X e := by
    have he := hE e e.property
    have hq : ((∑ i, (d i + 2)) - ∑ i, e.val i) / 2 = q e := by rw [he.2.1, he.2.2.1]; omega
    have h := (hB e).2
    rw [hq] at h
    refine (Finset.sum_le_sum (fun S _ => Finset.sum_le_sum (fun c _ => (hrow e S c).2))).trans ?_
    simp only [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left h hfactor).trans_eq ?_
    have heng := sourceRGBranchingAnchored_selection_engineering
      (k := 1) (q := q e) d e.val he.1 (by simpa using he.2.1) (by simpa using he.2.2.1)
      he.2.2.2 M a ρ s c₁ cΓ hρ hs G.gram_pos
    dsimp only [factor, Y, X, A, lam, τ]
    rw [hζ]
    simp only [Nat.mul_one, div_eq_mul_inv] at heng ⊢
    linear_combination (4 * s * (ρ ^ 2)⁻¹) * heng
  have hsubset : E ⊆ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1)) :=
    fun e he => Fintype.mem_piFinset.mpr (fun i =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((hE e he).1 i)))
  have hX (e : Fin (r + 1) → ℕ) : 0 ≤ X e := by dsimp only [X, a, τ]; positivity
  have hY : 0 ≤ Y := by
    have hA i : 0 ≤ A i := mul_nonneg (by positivity) (hM i)
    dsimp only [Y, lam]
    exact mul_nonneg (by positivity [G.line_pos, G.gram_pos])
      (Finset.prod_nonneg fun i _ => hA i)
  calc
    _ ≤ ∑ e : E, Y * X e := Finset.sum_le_sum fun e _ => hfinite e
    _ = Y * ∑ e ∈ E, X e := by
      rw [← Finset.mul_sum, Finset.sum_subtype E (fun _ => Iff.rfl)]
    _ ≤ Y * ∑ e ∈ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1)), X e :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun e _ _ => hX e)) hY
    _ = _ := by
      dsimp only [Y, X, A, a, τ, lam, jetKernelOneStepCountedBranching]
      rw [Nat.add_sub_cancel]
      ring

end TiltedIsing.Impl.RG
