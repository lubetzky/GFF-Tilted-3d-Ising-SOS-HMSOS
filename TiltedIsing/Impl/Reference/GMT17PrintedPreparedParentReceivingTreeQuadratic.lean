-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticSymbol
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchQuadraticSeries
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementD4
import Mathlib.Tactic

/-! # The printed two-leg subtraction at a guarded predecessor -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG
open scoped BigOperators

/-- The raw two-leg symbol of one printed tree, summed over placements. -/
@[expose] noncomputable def printedPreparedTreeQuadraticSymbol (a : ℝ) (j : ℕ)
    (s : ShellHistory j) (τ : ShellTree j) (γ : Fin 2 → Fin 4) (p : Fin 2 → Momentum) : ℂ :=
  ∑' k : τ.Positions j, (τ.words a j s 0 k).symbol 0 γ p

private theorem treePlacement_quadratic_symbolMass (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (s i).2) :
    Summable (fun p : τ.Positions j => (τ.words a j s 0 p).symbolMass 0) := by
  let countPositions : Countable (τ.Positions j) := τ.countable_positions j
  obtain ⟨C, _, hM⟩ := τ.symbolMass_placement_bound a j s hZ hD 0
  exact τ.summable_symbolMass_of_placement_bound a j s 0 0 (hM 0)

/-- The raw signed quadratic placement series has a continuous summed symbol. -/
theorem continuous_printedPreparedTreeQuadraticSymbol
    (a : ℝ) (j : ℕ) (s : ShellHistory j) (τ : ShellTree j)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (s i).2)
    (γ : Fin 2 → Fin 4) :
    Continuous (printedPreparedTreeQuadraticSymbol a j s τ γ) :=
  continuous_tsum (fun p => (τ.words a j s 0 p).continuous_symbol 0 γ)
    (treePlacement_quadratic_symbolMass a j s τ hZ hD)
    (fun p k => norm_treeWords_symbol_le (τ.words a j s 0 p) 0 γ k)

private theorem treePlacement_quadratic_moment (a : ℝ) (j : ℕ) (past : ShellHistory j) (τ : ShellTree j)
    (hZ : ∀ i, 1 + (past i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (past i).2) (c : Fin 4) :
    let P := τ.words a j past 0
    let f (k : τ.Positions j) (p : Momentum) := (P k).symbol 0 (fun _ => c) ![-p, p]
    ∃ u : τ.Positions j → ℝ, Summable u ∧ ∀ k p,
      DifferentiableAt ℝ (f k) p ∧ ‖fderiv ℝ (f k) p‖ ≤ u k := by
  intro P f
  let H := τ.words_placedWordControl a j past hZ hD
  let W := τ.placementWeight j
  obtain ⟨K, hK, hF⟩ := H.fields
  obtain ⟨C, _, hC⟩ := H.moments 7
  let u (k : τ.Positions j) := (8 * K ^ 3 * C) * (W k ^ 4)⁻¹
  refine ⟨u, (τ.summable_placementWeight_inv_pow j).mul_left _, fun k p => ?_⟩
  have hW : 0 < W k := zero_lt_one.trans_le (H.weight_ge_one k)
  have hKR := mul_nonneg (zero_le_one.trans hK) hW.le
  obtain ⟨L, hL, hN⟩ := diagonalSymbol_hasFDerivAt_bound (P k) c p hKR (hF 0 k)
  refine ⟨hL.differentiableAt, ?_⟩
  have hw : (P k).weightMass * W k ^ 3 ≤ C * (W k ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hW 4), mul_assoc, ← pow_add]
    exact hC 0 k
  rw [show fderiv ℝ (f k) p = L from hL.fderiv]
  refine hN.trans ?_
  calc
    _ = (8 * K ^ 3) * ((P k).weightMass * W k ^ 3) := by ring
    _ ≤ (8 * K ^ 3) * (C * (W k ^ 4)⁻¹) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = u k := by dsimp [u]; ring

/-- The first spatial moment of a guarded placement sum pays
for the derivative of its conserving quadratic symbol. The same bound
allows the physical sine-jet operator to commute with the placement sum. -/
theorem printedPreparedTreeQuadraticSymbol_sineJet
    (a : ℝ) (j : ℕ) (past : ShellHistory j) (τ : ShellTree j)
    (hZ : ∀ i, 1 + (past i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (past i).2) (c : Fin 4) :
    let P := τ.words a j past 0
    let f (k : τ.Positions j) (p : Momentum) := (P k).symbol 0 (fun _ => c) ![-p, p]
    let F (p : Momentum) := printedPreparedTreeQuadraticSymbol a j past τ (fun _ => c) ![-p, p]
    Differentiable ℝ F ∧ ∀ p : Momentum,
      Summable (fun k : τ.Positions j => printedQuadraticSineJet (f k) p) ∧
      printedQuadraticSineJet F p = ∑' k : τ.Positions j, printedQuadraticSineJet (f k) p := by
  intro P f F
  obtain ⟨u, hu, hd⟩ := treePlacement_quadratic_moment a j past τ hZ hD c
  have hzero : Summable (fun k : τ.Positions j => f k 0) :=
    ((treePlacement_quadratic_symbolMass a j past τ hZ hD).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_treeWords_symbol_le (P k) 0 _ _)).of_norm
  have ha (p : Momentum) : HasFDerivAt F (∑' k, fderiv ℝ (f k) p) p :=
    hasFDerivAt_tsum hu (fun k p => (hd k p).1.hasFDerivAt)
      (fun k p => (hd k p).2) hzero p
  have hfd : Summable (fun k => fderiv ℝ (f k) (0 : Momentum)) :=
    (hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => (hd k 0).2)).of_norm
  have hD (g : Momentum → ℂ) (L : Momentum →L[ℝ] ℂ) (hg : HasFDerivAt g L 0)
      (v : Momentum) : deriv (fun t : ℝ => g (t • v)) 0 = L v := by
    have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact (hg.comp_hasDerivAt_of_eq 0 hv (by simp)).deriv
  let J (p : Momentum) (L : Momentum →L[ℝ] ℂ) :=
    L (1, 0) * (Real.sin p.1 : ℂ) + L (0, 1) * (Real.sin p.2 : ℂ)
  have hJ (g : Momentum → ℂ) (L : Momentum →L[ℝ] ℂ) (hg : HasFDerivAt g L 0) (p : Momentum) :
      printedQuadraticSineJet g p = J p L := by
    unfold printedQuadraticSineJet J
    have hx : deriv (fun t : ℝ => g (t, 0)) 0 = L (1, 0) := by
      simpa only [Prod.smul_def, smul_eq_mul, mul_one, mul_zero] using hD g L hg ((1, 0) : Momentum)
    have hy : deriv (fun t : ℝ => g (0, t)) 0 = L (0, 1) := by
      simpa only [Prod.smul_def, smul_eq_mul, mul_one, mul_zero] using hD g L hg ((0, 1) : Momentum)
    rw [hx, hy]
  refine ⟨fun p => (ha p).differentiableAt, fun p => ?_⟩
  let A := (Real.sin p.1 : ℂ) • ContinuousLinearMap.apply ℝ ℂ ((1, 0) : Momentum)
  let B := (Real.sin p.2 : ℂ) • ContinuousLinearMap.apply ℝ ℂ ((0, 1) : Momentum)
  have hlin (L : Momentum →L[ℝ] ℂ) : (A + B) L = J p L := by
    simp only [A, B, J, add_apply, smul_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul, mul_comm (Real.sin p.1 : ℂ), mul_comm (Real.sin p.2 : ℂ)]
  simp_rw [hJ F _ (ha 0) p, fun k => hJ (f k) _ (hd k 0).1.hasFDerivAt p, ← hlin]
  exact ⟨(A + B).summable hfd, (A + B).map_tsum hfd⟩

private theorem treePlacement_prepared_symbolMass_summable (a z : ℝ) (j : ℕ) (past : ShellHistory j) (τ : ShellTree j)
    (hZ : ∀ i, 1 + (past i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (past i).2) :
    Summable (fun k : τ.Positions j =>
      TreeWords.symbolMass ((τ.words a j past 0 k).flatMap (prepareWord z)) 0) := by
  let H := (τ.words_placedWordControl a j past hZ hD).prepare z
  let W := τ.placementWeight j
  let P (k : τ.Positions j) : TreeWords := (τ.words a j past 0 k).flatMap (prepareWord z)
  obtain ⟨K, hK, hF⟩ := H.fields
  obtain ⟨C, _, hC⟩ := H.moments 6
  refine ((τ.summable_placementWeight_inv_pow j).mul_left (2 * K ^ 2 * C)).of_nonneg_of_le
    (fun k => TreeWords.symbolMass_nonneg (P k) 0) fun k => ?_
  have hW : 0 < W k := zero_lt_one.trans_le (H.weight_ge_one k)
  have hR := mul_nonneg (zero_le_one.trans hK) hW.le
  have hm : (P k).weightMass * W k ^ 2 ≤ C * (W k ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hW 4), mul_assoc, ← pow_add]
    exact hC 0 k
  refine (TreeWords.symbolMass_le_weightMass_of_field_bound _ 0 (K * W k) hR
    (fun M hM i => (hF 0 k M hM i).2)).trans ?_
  change (P k).weightMass * (2 * (K * W k) ^ 2) ≤ _
  calc
    _ = (2 * K ^ 2) * ((P k).weightMass * W k ^ 2) := by ring
    _ ≤ (2 * K ^ 2) * (C * (W k ^ 4)⁻¹) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

/-- The printed prepared placement series has the raw quadratic
symbol minus its sine jet, with the same outgoing field rescaling. -/
theorem printedPreparedTreeQuadraticSymbol_prepared
    (a z : ℝ) (j : ℕ) (past : ShellHistory j) (τ : ShellTree j)
    (hZ : ∀ i, 1 + (past i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (past i).2) (c : Fin 4) (p : Momentum) :
    let P := τ.words a j past 0
    let F (k : Momentum) := printedPreparedTreeQuadraticSymbol a j past τ (fun _ => c) ![-k, k]
    (∑' k : τ.Positions j, TreeWords.symbol ((P k).flatMap (prepareWord z)) 0 (fun _ => c) ![-p, p]) =
      rescaleEven z 0 * (F p - printedQuadraticSineJet F p) := by
  intro P F
  let f (k : τ.Positions j) (p : Momentum) := (P k).symbol 0 (fun _ => c) ![-p, p]
  have hF (p : Momentum) : Summable (fun k => f k p) :=
    ((treePlacement_quadratic_symbolMass a j past τ hZ hD).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_treeWords_symbol_le (P k) 0 _ _)).of_norm
  have hJ := (printedPreparedTreeQuadraticSymbol_sineJet a j past τ hZ hD c).2 p
  change Summable (fun k => printedQuadraticSineJet (f k) p) ∧
    printedQuadraticSineJet F p = ∑' k, printedQuadraticSineJet (f k) p at hJ
  calc
    _ = ∑' k, rescaleEven z 0 * (f k p - printedQuadraticSineJet (f k) p) :=
      tsum_congr fun k => printedPreparedWordsQuadratic_symbol z (P k) c p
    _ = _ := by rw [tsum_mul_left, (hF p).tsum_sub hJ.1, ← hJ.2]; rfl

/-- The prepared placement symbol in degree two. -/
@[expose] noncomputable def printedPreparedTreePreparedQuadraticSymbol (a z : ℝ) (j : ℕ) (past : ShellHistory j) (τ : ShellTree j)
    (γ : Fin 2 → Fin 4) (p : Fin 2 → Momentum) : ℂ :=
  ∑' k : τ.Positions j,
    TreeWords.symbol ((τ.words a j past 0 k).flatMap (prepareWord z)) 0 γ p

/-- The signed quadratic preparation has a continuous summed symbol. -/
theorem continuous_printedPreparedTreePreparedQuadraticSymbol
    (a z : ℝ) (j : ℕ) (past : ShellHistory j) (τ : ShellTree j)
    (hZ : ∀ i, 1 + (past i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (past i).2) (γ : Fin 2 → Fin 4) :
    Continuous (printedPreparedTreePreparedQuadraticSymbol a z j past τ γ) :=
  continuous_tsum (fun k =>
    TreeWords.continuous_symbol ((τ.words a j past 0 k).flatMap (prepareWord z)) 0 γ)
    (treePlacement_prepared_symbolMass_summable a z j past τ hZ hD)
    (fun k p => norm_treeWords_symbol_le ((τ.words a j _ 0 k).flatMap (prepareWord z)) 0 γ p)

/-- The prepared placement sum commutes with the quadratic torus test. -/
theorem printedPreparedTreePreparedQuadraticSymbol_pairing (a z : ℝ) (j : ℕ) (past : ShellHistory j) (τ : ShellTree j)
    (hZ : ∀ i, 1 + (past i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (past i).2)
    (q : Probe (j + 1) 2) :
    (∑' k : τ.Positions j, torusPairing q
      (TreeWords.symbol ((τ.words a j past 0 k).flatMap (prepareWord z)) 0 q.color)) =
      torusPairing q (printedPreparedTreePreparedQuadraticSymbol a z j past τ q.color) := by
  let countPositions : Countable (τ.Positions j) := τ.countable_positions j
  let P (k : τ.Positions j) : TreeWords :=
    (τ.words a j past 0 k).flatMap (prepareWord z)
  have h := treeWords_hasSum_torusPairing_of_symbolMass (j := j + 1) (d := 0) P q
    (treePlacement_prepared_symbolMass_summable a z j past τ hZ hD)
  exact h.tsum_eq

/-- The already transported raw fibre is the quadratic placement symbol
tested on the same charge packets. -/
theorem printedPreparedTree_sampledQuadraticFibre_eq (D : InfraredShellData)
    (a : ℝ) (j : ℕ) (s : ShellHistory (j + 1)) (τ : ShellTree (j + 1))
    (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (s i).2)
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1) (q : Probe (j + 2) 2) :
    preparedParentSampledForestFibre D a j s 0 q (.inr τ) =
      ∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe q γ)
        (printedPreparedTreeQuadraticSymbol a (j + 1) s τ γ) := by
  unfold preparedParentSampledForestFibre
  refine Finset.sum_congr rfl fun γ _ => ?_
  let Q := preparedParentChargeProbe q γ
  have h := (τ.hasSum_sampledForestSymbol D a j 0 s hZ hD hz Q).tsum_eq
  change (∑' p : τ.Positions (j + 1), torusPairing Q (τ.sampledForestSymbol D a j s p 0 γ)) = _
  rw [show Q.color = γ from rfl] at h
  rw [h]
  apply congrArg (torusPairing Q)
  funext x
  exact tsum_congr fun p => τ.foldedParentSymbol_eq_words a (j + 1) s hz p 0 γ x

end TiltedIsing.Impl.Reference.GMT17Printed
