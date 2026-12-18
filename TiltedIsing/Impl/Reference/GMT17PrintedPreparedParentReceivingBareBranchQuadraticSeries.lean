-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchQuarticCollapse
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticSymbol
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchQuarticCollapse
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticSymbol
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeSplit
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementD4
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementRemainderSupport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredMass
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic

/-! # First moments of the shell-zero placement sum -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native
open scoped BigOperators

private noncomputable def positionPhaseMap (x : Position) : Momentum →L[ℝ] ℂ :=
  Complex.I • Complex.ofRealCLM.comp
    ((x.1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (x.2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem positionPhaseMap_norm_le (x : Position) :
    ‖positionPhaseMap x‖ ≤ 2 * ‖realPosition x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have h : positionPhaseMap x v = ((v.1 * (x.1 : ℝ) + v.2 * (x.2 : ℝ) : ℝ) : ℂ) * Complex.I := by
    simp [positionPhaseMap, mul_comm, mul_add]
  rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  calc
    _ ≤ ‖v.1 * (x.1 : ℝ)‖ + ‖v.2 * (x.2 : ℝ)‖ := norm_add_le _ _
    _ ≤ ‖v‖ * ‖realPosition x‖ + ‖v‖ * ‖realPosition x‖ := by
      simp only [norm_mul]
      exact add_le_add
        (mul_le_mul (norm_fst_le v) (norm_fst_le (realPosition x)) (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (norm_snd_le v) (norm_snd_le (realPosition x)) (norm_nonneg _) (norm_nonneg _))
    _ = 2 * ‖realPosition x‖ * ‖v‖ := by ring

private theorem diagonalWave_hasFDerivAt_bound (x : Position) (p : Momentum) :
    ∃ L : Momentum →L[ℝ] ℂ, HasFDerivAt (fun q => diagonalWave q x) L p ∧
      ‖L‖ ≤ 4 * ‖realPosition x‖ := by
  let L := positionPhaseMap x
  have h (q : Momentum) : Complex.exp (L q) = positionCharacter q x := by
    simp [L, positionPhaseMap, positionCharacter, mul_comm, mul_add]
  have hneg (q : Momentum) : (-L) q = L (-q) := by simp
  have h₀ := ((-L).hasFDerivAt (x := p)).cexp
  have h₁ := (L.hasFDerivAt (x := p)).cexp
  refine ⟨Complex.exp ((-L) p) • (-L) - Complex.exp (L p) • L, ?_, ?_⟩
  · have he : (fun q => Complex.exp ((-L) q)) - (fun q => Complex.exp (L q)) =
        fun q => diagonalWave q x := by
      funext q
      simp only [Pi.sub_apply, diagonalWave, hneg, h]
    exact he ▸ h₀.sub h₁
  · rw [hneg, h, h]
    refine (norm_sub_le _ _).trans ?_
    have hn := add_le_add
      (norm_smul_le (positionCharacter (-p) x) (-L))
      (norm_smul_le (positionCharacter p x) L)
    simp only [norm_positionCharacter_eq_one, one_mul, norm_neg] at hn
    exact hn.trans (by linarith [positionPhaseMap_norm_le x])

private theorem word_diagonal_hasFDerivAt_bound (F : Fin 2 → PlaneField) (c : Fin 4)
    (p : Momentum) {R : ℝ} (hR : 0 ≤ R) (hF : ∀ i, FieldWithin 0 R (F i))
    (hM : ∀ i, fieldMass (F i) ≤ R) :
    ∃ L : Momentum →L[ℝ] ℂ,
      HasFDerivAt (fun q => wordSymbol F (fun _ => c) ![-q, q]) L p ∧ ‖L‖ ≤ 8 * R ^ 3 := by
  let S := Fintype.piFinset (fun i => (F i).support)
  let b (w : Fin 2 → Leg) := ∏ i, F i (w i)
  let g (w : Fin 2 → Leg) (k : Momentum) :=
    wordSymbol (fun i => planeFieldAt (w i)) (fun _ => c) ![-k, k]
  have hp (w : Fin 2 → Leg) :
      ∃ L : Momentum →L[ℝ] ℂ, HasFDerivAt (g w) L p ∧
        ‖L‖ ≤ 4 * ‖realPosition ((w 1).1 - (w 0).1)‖ := by
    by_cases hw : (w 0).2 = c ∧ (w 1).2 = c
    · simpa only [g, pointWord_diagonal_eq_relative, ite_eq_left hw] using
        diagonalWave_hasFDerivAt_bound ((w 1).1 - (w 0).1) p
    · exact ⟨0, by simpa only [g, pointWord_diagonal_eq_relative, ite_eq_right hw]
        using (hasFDerivAt_const (0 : ℂ) p), by simp⟩
  choose L hL hn using hp
  have hsum := HasFDerivAt.fun_sum (u := S) (fun w _ => (hL w).const_mul (b w))
  refine ⟨∑ w ∈ S, b w • L w, ?_, ?_⟩
  · have he : (fun a => ∑ w ∈ S, b w * g w a) =
        fun q => wordSymbol F (fun _ => c) ![-q, q] :=
      funext fun q => (word_diagonal_resolve F c q).symm
    rw [he] at hsum
    exact hsum
  · change ‖∑ w ∈ S, b w • L w‖ ≤ _
    refine (norm_sum_le S _).trans ?_
    have hN (w : Fin 2 → Leg) (hw : w ∈ S) :
        ‖realPosition ((w 1).1 - (w 0).1)‖ ≤ 2 * R := by
      have hmem := Fintype.mem_piFinset.mp hw
      have hloc (i : Fin 2) : ‖realPosition (w i).1‖ ≤ R := by
        have h := hF i (w i) (hmem i)
        change dist (realPosition 0) (realPosition (w i).1) ≤ R at h
        rwa [show realPosition (0 : Position) = 0 by simp [realPosition], dist_comm, dist_zero_right] at h
      rw [realPosition_sub]
      exact (norm_sub_le _ _).trans (by linarith [hloc 0, hloc 1])
    calc
      _ ≤ ∑ w ∈ S, ‖b w‖ * (8 * R) := Finset.sum_le_sum fun w hw =>
        (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ((hn w).trans (by linarith [hN w hw]))
          (norm_nonneg _))
      _ = (∏ i, fieldMass (F i)) * (8 * R) := by
        simp only [← Finset.sum_mul, b, norm_prod]
        congr 1
        unfold fieldMass Finsupp.sum
        exact (Finset.prod_univ_sum (fun i => (F i).support) (fun i x => ‖F i x‖)).symm
      _ ≤ (R ^ 2) * (8 * R) := by
        rw [Fin.prod_univ_two, pow_two]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hM 0) (hM 1) (fieldMass_nonneg _) hR) (by positivity)
      _ = _ := by ring

private theorem diagonalSymbol_hasFDerivAt_bound (P : TreeWords) (c : Fin 4) (p : Momentum)
    {R : ℝ} (hR : 0 ≤ R) (hF : ∀ M ∈ P, ∀ i, FieldWithin 0 R (M.2.field i) ∧
      fieldMass (M.2.field i) ≤ R) :
    ∃ L : Momentum →L[ℝ] ℂ, HasFDerivAt (fun q => P.symbol 0 (fun _ => c) ![-q, q]) L p ∧
      ‖L‖ ≤ P.weightMass * (8 * R ^ 3) := by
  induction P with
  | nil => exact ⟨0, hasFDerivAt_const 0 p, by simp [TreeWords.weightMass]⟩
  | cons M P ih =>
    obtain ⟨L, hL, hLN⟩ := ih (fun N hN => hF N (List.mem_cons_of_mem _ hN))
    obtain ⟨d, V⟩ := M
    cases d with
    | zero =>
      have hV (i : Fin 2) : FieldWithin 0 R (V.field i) ∧ fieldMass (V.field i) ≤ R :=
        hF ⟨0, V⟩ List.mem_cons_self i
      obtain ⟨A, hA, hAN⟩ := word_diagonal_hasFDerivAt_bound V.field c p hR
        (fun i => (hV i).1) (fun i => (hV i).2)
      refine ⟨V.weight • A + L, ?_, ?_⟩
      · exact (hA.const_mul V.weight).add hL
      · refine (norm_add_le _ _).trans ?_
        simp only [TreeWords.weightMass, List.map_cons, List.sum_cons, add_mul]
        have hVA : ‖V.weight • A‖ ≤ ‖V.weight‖ * (8 * R ^ 3) :=
          (norm_smul_le V.weight A).trans (mul_le_mul_of_nonneg_left hAN (norm_nonneg V.weight))
        exact add_le_add hVA hLN
    | succ d =>
      refine ⟨L, ?_, ?_⟩
      · simpa only [TreeWords.symbol, List.map_cons, List.sum_cons, Nat.succ_ne_zero,
          dite_false, zero_add] using hL
      · simp only [TreeWords.weightMass, List.map_cons, List.sum_cons, add_mul]
        exact hLN.trans (le_add_of_nonneg_left (by positivity))

private theorem topPlacement_quadratic_moment (a : ℝ) (τ : ShellTree 0) (c : Fin 4) :
    let P := τ.words a 0 (fun _ => (bareCoordinate a, 0)) 0
    let f (k : τ.Positions 0) (p : Momentum) := (P k).symbol 0 (fun _ => c) ![-p, p]
    ∃ u : τ.Positions 0 → ℝ, Summable u ∧ ∀ k p,
      DifferentiableAt ℝ (f k) p ∧ ‖fderiv ℝ (f k) p‖ ≤ u k := by
  intro P f
  let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
  let H := τ.words_placedWordControl a 0 past (fun _ => by norm_num [past])
    (fun i => dressingDefined_zero i.val)
  let W := τ.placementWeight 0
  obtain ⟨K, hK, hF⟩ := H.fields
  obtain ⟨C, _, hC⟩ := H.moments 7
  let u (k : τ.Positions 0) := (8 * K ^ 3 * C) * (W k ^ 4)⁻¹
  refine ⟨u, (τ.summable_placementWeight_inv_pow 0).mul_left _, fun k p => ?_⟩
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

/-- The first spatial moment of a fixed shell-zero placement sum pays
for the derivative of its conserving quadratic symbol. The same bound
allows the physical sine-jet operator to commute with the placement sum. -/
theorem printedPreparedTopPlacementSymbol_quadratic_sineJet
    (a : ℝ) (τ : ShellTree 0) (c : Fin 4) :
    let P := τ.words a 0 (fun _ => (bareCoordinate a, 0)) 0
    let f (k : τ.Positions 0) (p : Momentum) := (P k).symbol 0 (fun _ => c) ![-p, p]
    let F (p : Momentum) := printedPreparedTopPlacementSymbol a τ 0 (fun _ => c) ![-p, p]
    Differentiable ℝ F ∧ ∀ p : Momentum,
      Summable (fun k : τ.Positions 0 => printedQuadraticSineJet (f k) p) ∧
      printedQuadraticSineJet F p = ∑' k : τ.Positions 0, printedQuadraticSineJet (f k) p := by
  intro P f F
  obtain ⟨u, hu, hd⟩ := topPlacement_quadratic_moment a τ c
  have hzero : Summable (fun k : τ.Positions 0 => f k 0) :=
    ((topPlacement_symbolMass_summable a τ 0).of_nonneg_of_le (fun _ => norm_nonneg _)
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

private theorem topPlacement_prepared_symbolMass_summable (a z : ℝ) (τ : ShellTree 0) :
    Summable (fun k : τ.Positions 0 =>
      TreeWords.symbolMass ((τ.words a 0 (fun _ => (bareCoordinate a, 0)) 0 k).flatMap (prepareWord z)) 0) := by
  let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
  let H := (τ.words_placedWordControl a 0 past (fun _ => by norm_num [past])
    (fun i => dressingDefined_zero i.val)).prepare z
  let W := τ.placementWeight 0
  let P (k : τ.Positions 0) : TreeWords := (τ.words a 0 past 0 k).flatMap (prepareWord z)
  obtain ⟨K, hK, hF⟩ := H.fields
  obtain ⟨C, _, hC⟩ := H.moments 6
  refine ((τ.summable_placementWeight_inv_pow 0).mul_left (2 * K ^ 2 * C)).of_nonneg_of_le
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
theorem printedPreparedTopPlacementSymbol_prepared_quadratic
    (a z : ℝ) (τ : ShellTree 0) (c : Fin 4) (p : Momentum) :
    let P := τ.words a 0 (fun _ => (bareCoordinate a, 0)) 0
    let F (k : Momentum) := printedPreparedTopPlacementSymbol a τ 0 (fun _ => c) ![-k, k]
    (∑' k : τ.Positions 0, TreeWords.symbol ((P k).flatMap (prepareWord z)) 0 (fun _ => c) ![-p, p]) =
      rescaleEven z 0 * (F p - printedQuadraticSineJet F p) := by
  intro P F
  let f (k : τ.Positions 0) (p : Momentum) := (P k).symbol 0 (fun _ => c) ![-p, p]
  have hF (p : Momentum) : Summable (fun k => f k p) :=
    ((topPlacement_symbolMass_summable a τ 0).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_treeWords_symbol_le (P k) 0 _ _)).of_norm
  have hJ := (printedPreparedTopPlacementSymbol_quadratic_sineJet a τ c).2 p
  change Summable (fun k => printedQuadraticSineJet (f k) p) ∧
    printedQuadraticSineJet F p = ∑' k, printedQuadraticSineJet (f k) p at hJ
  calc
    _ = ∑' k, rescaleEven z 0 * (f k p - printedQuadraticSineJet (f k) p) :=
      tsum_congr fun k => printedPreparedWordsQuadratic_symbol z (P k) c p
    _ = _ := by rw [tsum_mul_left, (hF p).tsum_sub hJ.1, ← hJ.2]; rfl

/-- The prepared shell-zero placement symbol in degree two. -/
@[expose] noncomputable def printedPreparedTopPreparedQuadraticSymbol (a z : ℝ) (τ : ShellTree 0)
    (γ : Fin 2 → Fin 4) (p : Fin 2 → Momentum) : ℂ :=
  ∑' k : τ.Positions 0,
    TreeWords.symbol ((τ.words a 0 (fun _ => (bareCoordinate a, 0)) 0 k).flatMap (prepareWord z)) 0 γ p

/-- The signed quadratic preparation has a continuous summed symbol. -/
theorem continuous_printedPreparedTopPreparedQuadraticSymbol
    (a z : ℝ) (τ : ShellTree 0) (γ : Fin 2 → Fin 4) :
    Continuous (printedPreparedTopPreparedQuadraticSymbol a z τ γ) :=
  continuous_tsum (fun k =>
    TreeWords.continuous_symbol ((τ.words a 0 _ 0 k).flatMap (prepareWord z)) 0 γ)
    (topPlacement_prepared_symbolMass_summable a z τ)
    (fun k p => norm_treeWords_symbol_le ((τ.words a 0 _ 0 k).flatMap (prepareWord z)) 0 γ p)

/-- The prepared placement sum commutes with the quadratic torus test. -/
theorem printedPreparedTopPreparedQuadraticSymbol_pairing (a z : ℝ) (τ : ShellTree 0)
    (q : Probe 1 2) :
    (∑' k : τ.Positions 0, torusPairing q
      (TreeWords.symbol ((τ.words a 0 (fun _ => (bareCoordinate a, 0)) 0 k).flatMap (prepareWord z)) 0 q.color)) =
      torusPairing q (printedPreparedTopPreparedQuadraticSymbol a z τ q.color) := by
  let countPositions : Countable (τ.Positions 0) := τ.countable_positions 0
  let P (k : τ.Positions 0) : TreeWords :=
    (τ.words a 0 (fun _ => (bareCoordinate a, 0)) 0 k).flatMap (prepareWord z)
  have h := treeWords_hasSum_torusPairing_of_symbolMass (j := 1) (d := 0) P q
    (topPlacement_prepared_symbolMass_summable a z τ)
  exact h.tsum_eq

end TiltedIsing.Impl.Reference.GMT17Printed
