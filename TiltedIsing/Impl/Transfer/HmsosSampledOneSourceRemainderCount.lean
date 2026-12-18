-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfSeries
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBranchingWeightedEngineering
import Mathlib.Tactic

/-! # Counted uncentered branching on the one-source remainder chart -/

public section

namespace TiltedIsing.Impl.RG

open scoped Classical

/-- The signed branching remainder admits the same complete-degree
count as the local row. The outgoing half-scale weight is used even
on the zero-jet quadratic output. The input estimate charges the full
anchored marked mass, so for a marginal input one uses the centered
column estimate separately (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawBranchingRemainderBlock_le_of_completeDegreeMass
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C > 0, ∀ {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
      {s c₁ cΓ ρ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
      {r : ℕ} (d : Fin (r + 1) → ℕ) (root : Fin (r + 1))
      (pivot : ∀ i, Fin (d i + 2)) (U : Fin (r + 1) → SourceRGRawKernel)
      (hU : ∀ i, i ≠ root → ∀ α x t,
        ‖U i (d i + 2) α (fun f => x f + t)‖ = ‖U i (d i + 2) α x‖)
      (ζ : ℂ) (E : Finset (Fin (r + 1) → ℕ))
      (k q : (Fin (r + 1) → ℕ) → ℕ)
      (hE : ∀ e ∈ E, (∀ i, e i ≤ d i + 2) ∧ (∑ i, e i) = 2 * k e + 2 ∧
        (∑ i, (d i + 2)) = 2 * q e + (2 * k e + 2) ∧ r ≤ q e),
      let mass i := sourceRGChildMassTerm (i = root) (pivot i) κ s 0 (U i)
      (∀ i, Summable (mass i)) →
      let Sel (e : E) := JetKernelOneStepSelections (fun i => d i + 2) e.val
      let datum (e : E) (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S) :=
        jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d e.val S c
      let T (e : E) (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S) (i : SourceRGRawSourceIndex) :=
        ((r + 1).factorial : ℂ)⁻¹ *
          ((sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) i : ℂ) *
            sourceRGRawNormalize ζ (sourceRGRawColorContraction g (r + 1) (datum e S c) U)
              (2 * i.1 + 2) i.2.1 i.2.2)
      (∀ e S c, Summable (fun i => ‖T e S c i‖)) ∧
        (∑ e : E, ∑ S : Sel e, ∑ c : JetKernelOneStepColorFiber d e.val S, ∑' i, ‖T e S c i‖) ≤
          (s * C / 2) * jetKernelOneStepCountedBranching (fun i => d i + 2)
            (Real.sqrt (‖ζ⁻¹‖ / 2)) (Real.sqrt cΓ / ρ) (c₁ / cΓ) *
          ∏ i, ((ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) * ∑' y, mass i y := by
  obtain ⟨C, hC, hhalf⟩ := sourceRGRemainderWeight_normalize_half_le
    (κ := 0) (κa := κ) le_rfl (by simpa only [zero_add] using hκ)
  refine ⟨C, hC, ?_⟩
  intro p g s c₁ cΓ ρ G hρ r d root pivot U hU ζ E k q hE mass hmass Sel datum T
  let M i := ∑' y, mass i y
  have hM i : 0 ≤ M i := by
    apply tsum_nonneg
    intro y
    unfold mass sourceRGChildMassTerm jetPositionWeight
    split_ifs <;> positivity
  let a := Real.sqrt (‖ζ⁻¹‖ / 2)
  let τ := Real.sqrt cΓ / ρ
  let lam := c₁ / cΓ
  let A i := (ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ) * M i
  let W (Z : SourceRGRawKernel) (n : ℕ)
      (y : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) :=
    sourceAnchoredAreaWeight κ s 0 y.2 *
      (s ^ jetWordOrder y.1 * ‖Z n y.1 y.2‖) / (n.factorial : ℝ)
  let B (e : E) (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S) :=
    W (sourceRGRawColorContraction g (r + 1) (datum e S c) U) (datum e S c).external
  have hB (e : E) := sourceRGBranchingAnchoredColorSum_le_of_completeDegreeMass
    G d e.val root pivot U hU hmass
  let factor (e : E) := (2 * s * C) *
    ((a * (ρ * Real.sqrt s)) ^ (2 * k e.val + 2) / ((r + 1).factorial : ℝ))
  have hs := G.scale_pos
  have hfactor (e : E) : 0 ≤ factor e := by dsimp only [factor, a]; positivity
  have hrow (e : E) (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S) :
      Summable (fun i => ‖T e S c i‖) ∧ (∑' i, ‖T e S c i‖) ≤ factor e * ∑' y, B e S c y := by
    let D := datum e S c
    let Z := sourceRGRawColorContraction g (r + 1) D U
    have hn : D.external = 2 * k e.val + 2 := D.external_eq.trans (hE e e.property).2.1
    have hsupport l (hl : l ≠ k e.val) α x : Z (2 * l + 2) α x = 0 := by
      have hne : 2 * l + 2 ≠ D.external := by rw [hn]; omega
      exact dite_eq_right hne
    let total : ℝ := ∑' y, B e S c y
    have hraw : Summable (W Z D.external) ∧ (∑' y, W Z D.external y) ≤ total :=
      ⟨(hB e).1 S c, le_rfl⟩
    rw [hn] at hraw
    have ⟨hrows, hbound⟩ := sourceRGRawRemainderMass_le_of_anchoredSectorMass
      hs hρ hC.le ζ Z (k e.val) hsupport
      (fun i => by simpa only [zero_add] using hhalf hρ.le hs ζ Z i) hraw.1 hraw.2
    let F (i : SourceRGRawSourceIndex) :=
      ‖(sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) i : ℂ) *
        sourceRGRawNormalize ζ Z (2 * i.1 + 2) i.2.1 i.2.2‖
    have hterm (i : SourceRGRawSourceIndex) : ‖T e S c i‖ = ((r + 1).factorial : ℝ)⁻¹ * F i := by
      simp only [T, F, Z, D, norm_mul, norm_inv, Complex.norm_natCast]
    simp_rw [hterm]
    refine ⟨hrows.mul_left _, ?_⟩
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by
      dsimp only [factor, a, total]
      ring)
  refine ⟨fun e S c => (hrow e S c).1, ?_⟩
  let X (e : Fin (r + 1) → ℕ) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
      ∏ i, ((d i + 2).choose (e i) : ℝ) * a ^ (e i) * τ ^ (d i + 2 - e i)
  let Y := (2 * s * C) * (lam ^ r / ((r + 1).factorial : ℝ)) * ∏ i, A i
  have hfinite (e : E) :
      (∑ S : Sel e, ∑ c : JetKernelOneStepColorFiber d e.val S, ∑' i, ‖T e S c i‖) ≤ Y * X e := by
    have he := hE e e.property
    have hq : ((∑ i, (d i + 2)) - ∑ i, e.val i) / 2 = q e := by rw [he.2.1, he.2.2.1]; omega
    have h := (hB e).2
    rw [hq] at h
    refine (Finset.sum_le_sum (fun S _ => Finset.sum_le_sum (fun c _ => (hrow e S c).2))).trans ?_
    simp only [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left h (hfactor e)).trans_eq ?_
    have heng := sourceRGBranchingAnchored_selection_engineering
      (k := k e.val + 1) (q := q e) d e.val he.1 (by omega) (by omega)
      he.2.2.2 M a ρ s c₁ cΓ hρ hs G.gram_pos
    rw [show 2 * (k e.val + 1) = 2 * k e.val + 2 by omega] at heng
    dsimp only [factor, Y, X, A, lam, τ]
    simp only [div_eq_mul_inv] at heng ⊢
    linear_combination (2 * s * C) * heng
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
