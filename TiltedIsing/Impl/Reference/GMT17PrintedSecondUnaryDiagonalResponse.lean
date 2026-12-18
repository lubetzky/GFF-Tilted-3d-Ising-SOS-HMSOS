-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryDiagonalFormula
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryDiagonalFormula
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTopResponseSum
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryQuarticSeries
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryQuarticSeries
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeSplit
import all TiltedIsing.Impl.Reference.GMT17PrintedTopBareCarry
import all TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeReadouts
import TiltedIsing.Impl.Reference.GMT17PrintedTopAllDegrees
import Mathlib.Tactic

/-! # The alternating diagonal response of each printed unary child -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The position moment in the first Majorana color. -/
noncomputable def diagonalMoment (h : Position → ℤ) : PlaneField →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ fun b : Leg => if b.2 = 0 then (h b.1 : ℂ) else 0

private theorem diagonalMoment_at (h : Position → ℤ) (b : Leg) :
    diagonalMoment h (planeFieldAt b) = if b.2 = 0 then (h b.1 : ℂ) else 0 := by
  simp [diagonalMoment, planeFieldAt, Finsupp.linearCombination]

/-- The ordered difference of two position moments. -/
noncomputable def diagonalMomentResponse (h : Position → ℤ) :
    PlaneField [⋀^Fin 2]→ₗ[ℂ] ℂ :=
  Matrix.detRowAlternating.compLinearMap (LinearMap.pi ![fieldSymbol 0 0, diagonalMoment h])

private theorem diagonalMomentResponse_point (h : Position → ℤ) (w : Fin 2 → Leg) :
    diagonalMomentResponse h (fun i => planeFieldAt (w i)) =
      if (w 0).2 = 0 ∧ (w 1).2 = 0 then (h (w 1).1 : ℂ) - (h (w 0).1 : ℂ) else 0 := by
  change (Matrix.of fun i j : Fin 2 =>
    (![fieldSymbol 0 0, diagonalMoment h] j) (planeFieldAt (w i))).det = _
  rw [Matrix.det_fin_two]
  have he (b : Leg) : fieldSymbol 0 0 (planeFieldAt b) = if b.2 = 0 then 1 else 0 := by
    rcases b with ⟨x, c⟩
    simp [fieldSymbol_at, positionCharacter]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, diagonalMoment_at, he]
  by_cases h₀ : (w 0).2 = 0 <;> by_cases h₁ : (w 1).2 = 0 <;> simp [h₀, h₁]

/-- The projected diagonal even quadratic probe as an alternating
multilinear response on the inherited child. -/
noncomputable def diagonalRemainderResponse (p : Momentum) : PlaneField [⋀^Fin 2]→ₗ[ℂ] ℂ :=
  wordSymbolMap (fun _ => 0) ![-p, p] -
    diagonalWave p e₁ • diagonalMomentResponse Prod.fst -
    diagonalWave p e₂ • diagonalMomentResponse Prod.snd

/-- The response has exactly the symbol of the quadratic remainder on
every resolved tuple, with both exterior assignments. -/
theorem diagonalRemainderResponse_point (p : Momentum) (w : Fin 2 → Leg) :
    diagonalRemainderResponse p (fun i => planeFieldAt (w i)) =
      wordSymbol (quadraticRemainderWord w) (fun _ => 0) ![-p, p] := by
  rw [quadraticRemainderWord_symbol_eq_relative]
  simp only [diagonalRemainderResponse, sub_apply, smul_apply,
    diagonalMomentResponse_point, wordSymbolMap_apply, smul_eq_mul]
  have he (k : Momentum) (b : Leg) : fieldSymbol 0 k (planeFieldAt b) =
      if b.2 = 0 then positionCharacter (-k) b.1 else 0 :=
    fieldSymbol_at 0 k b.1 b.2
  simp only [wordSymbol, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, he, neg_neg]
  by_cases h₀ : (w 0).2 = 0 <;> by_cases h₁ : (w 1).2 = 0 <;> simp [h₀, h₁]
  simp only [diagonalRemainderWave, diagonalWave, Prod.fst_sub, Prod.snd_sub, Int.cast_sub,
    char_sub_position, neg_neg]
  ring

/-- A translation of both retained positions keeps the complete diagonal
response after the endpoint phases. This enables first-retained-field
reanchoring before the outer sum. -/
theorem diagonalRemainderResponse_translate (p : Momentum) (w : Fin 2 → Leg) (x : Position) :
    (∏ i, fermiPhase (w i).2 x) *
      diagonalRemainderResponse p (fun i => planeFieldAt ((w i).1 + x, (w i).2)) =
        diagonalRemainderResponse p (fun i => planeFieldAt (w i)) := by
  simp only [diagonalRemainderResponse_point, quadraticRemainderWord_symbol_eq_relative,
    add_sub_add_right_eq_sub]
  by_cases h : (w 0).2 = 0 ∧ (w 1).2 = 0
  · simp [h, Fin.prod_univ_two, h.1, h.2, fermiPhase, fermiPoint, positionCharacter]
  · simp [h]

private theorem diagonalRemainderResponse_permute (p : Momentum) (W : Fin 2 → PlaneField)
    (σ : Equiv.Perm (Fin 2)) : diagonalRemainderResponse p (W ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * diagonalRemainderResponse p W := by
  simpa only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul] using (diagonalRemainderResponse p).map_perm W σ

/-- The actual normalized quadratic preparation applied to a finite child
is the alternating diagonal response of the unprepared polynomial. -/
theorem prepareWords_diagonalResponse (z : ℝ) (P : TreeWords) (p : Momentum) :
    TreeWords.symbol (P.flatMap (prepareWord z)) 0 (fun _ => 0) ![-p, p] =
      rescaleEven z 0 * P.response 0 (diagonalRemainderResponse p) := by
  classical
  let L := (diagonalRemainderResponse p).toMultilinearMap
  let k : Fin 2 → Momentum := ![-p, p]
  have hsingle (M : WeightedWord) :
      (prepareWord z M).symbol 0 (fun _ => 0) k =
        rescaleEven z 0 * TreeWords.response [M] 0 L := by
    obtain ⟨d, M⟩ := M
    cases d with
    | zero =>
      let S := Fintype.piFinset fun i => (M.field i).support
      have hu (i) : M.field i = ∑ a ∈ (M.field i).support, M.field i a • planeFieldAt a := by
        have h := (Finsupp.sum_single (M.field i)).symm
        unfold Finsupp.sum at h
        simpa only [planeFieldAt, Finsupp.smul_single, smul_eq_mul, mul_one] using h
      have hL : L M.field = ∑ w ∈ S, L (fun i => M.field i (w i) • planeFieldAt (w i)) := by
        have h := L.map_sum_finset (fun i a => M.field i a • planeFieldAt a)
          (fun i => (M.field i).support)
        exact (congrArg L (funext hu)).trans h
      have hf :
          (prepareWord z ⟨0, M⟩).symbol 0 (fun _ => 0) k =
            ∑ w ∈ S, (rescaleEven z 0 * M.weight * ∏ i, M.field i (w i)) *
              wordSymbol (quadraticRemainderWord w) (fun _ => 0) k := by
        rw [prepareWord, TreeWords.symbol, list_sum_map_flatMap, Finset.sum_map_toList]
        simp only [remainderAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, dite_true]
        rfl
      rw [hf, show TreeWords.response [⟨0, M⟩] 0 L = M.weight * L M.field by
        simp [TreeWords.response], hL, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [L.map_smul_univ]
      change _ = (rescaleEven z 0 * M.weight) * ((∏ i, M.field i (w i)) *
        diagonalRemainderResponse p (fun i => planeFieldAt (w i)))
      rw [diagonalRemainderResponse_point]
      ring
    | succ d =>
      have h : (prepareWord z ⟨d + 1, M⟩).symbol 0 (fun _ => 0) k = 0 := by
        unfold TreeWords.symbol
        apply List.sum_eq_zero
        intro b hb
        obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hb
        exact dite_eq_right (fun he => Nat.succ_ne_zero d ((prepareWord_mem_degree hN).symm.trans he))
      rw [h]
      simp [TreeWords.response]
  change TreeWords.symbol (P.flatMap (prepareWord z)) 0 (fun _ => 0) k =
    rescaleEven z 0 * P.response 0 L
  induction P with
  | nil => simp [TreeWords.symbol, TreeWords.response]
  | cons M P ih =>
    rw [List.flatMap_cons, TreeWords.symbol_append_eq, hsingle M, ih, ← mul_add]
    congr 1
    simp only [TreeWords.response, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

private theorem norm_diagonalRemainderWave_le (p : Momentum) (r : Position) :
    ‖diagonalRemainderWave p r‖ ≤ 4 * (1 + ‖realPosition r‖) := by
  have hchar (p : Momentum) (x : Position) : ‖positionCharacter p x‖ = 1 := by
    simp [positionCharacter, Complex.norm_exp, Complex.mul_re]
  have hw (x : Position) : ‖diagonalWave p x‖ ≤ 2 := by
    unfold diagonalWave
    exact (norm_sub_le _ _).trans_eq (by norm_num [hchar])
  unfold diagonalRemainderWave
  refine (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl) |>.trans ?_
  rw [norm_mul, norm_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_intCast,
    Complex.norm_real, Complex.norm_real]
  have hR₁ : ‖(r.1 : ℝ)‖ ≤ ‖realPosition r‖ := norm_fst_le (realPosition r)
  have hR₂ : ‖(r.2 : ℝ)‖ ≤ ‖realPosition r‖ := norm_snd_le (realPosition r)
  calc
    _ ≤ (2 + ‖realPosition r‖ * 2) + ‖realPosition r‖ * 2 :=
      add_le_add (add_le_add (hw r) (mul_le_mul hR₁ (hw e₁) (norm_nonneg _) (norm_nonneg _)))
        (mul_le_mul hR₂ (hw e₂) (norm_nonneg _) (norm_nonneg _))
    _ ≤ _ := by linarith

/-- In quadratic degree the top bare carry is empty, so the placed slow
remainder is evaluated by the diagonal response of the inherited fast list. -/
theorem secondUnarySlow_diagonal_placement_eq_response (a w z : ℝ)
    (τ : ShellTree 0) (v : τ.Positions 0) (p : FreeMomenta 1) :
    (secondUnarySlowWords a ![(bareCoordinate a, 0), (w, z)] τ 0 v).symbol 0
      (fun _ => 0) (conservingMomenta p) =
      rescaleEven z 0 * (topFastChildWords a τ.2 v).response 0 (diagonalRemainderResponse (p 0)) := by
  classical
  let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
  rcases τ with ⟨k, endpoints⟩
  have hk : conservingMomenta p = ![-p 0, p 0] := by
    funext i
    fin_cases i <;> simp [conservingMomenta]
  have hHist : s ∘ Fin.castSucc = fun _ => (bareCoordinate a, 0) := by
    funext i
    fin_cases i
    rfl
  rw [hk]
  change TreeWords.symbol ((ShellTree.words a 0 (s ∘ Fin.castSucc) ⟨k, endpoints⟩
    0 v).flatMap (prepareWord z)) 0 (fun _ => 0) ![-p 0, p 0] = _
  rw [hHist, prepareWords_diagonalResponse, topChild_words_eq_carry_append_fast]
  split_ifs
  · rcases he : endpoints 0 with _ | ⟨b, k⟩ <;>
      simp [he, TreeWords.response, BareEndpoint.words, BareEndpoint.degree]
  · simp

/-- The complete unary diagonal symbol on the conserving surface,
with the actual printed placements grouped by their retained point word.
Only the inherited fast top placements can have quadratic degree. -/
theorem secondUnarySlow_diagonal_tsum_eq_rooted_of_mass {a : ℝ}
    (hMass : Summable (fun i : Σ s, RootedTopWord 0 × PlaneWickDatum (s + 1) 0 =>
      ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight i.1 i.2‖))
    (w z : ℝ) (p : FreeMomenta 1) :
    (∑' τ : ShellTree 0, ∑' v : τ.Positions 0,
      (secondUnarySlowWords a ![(bareCoordinate a, 0), (w, z)] τ 0 v).symbol 0
        (fun _ => 0) (conservingMomenta p)) =
      ∑' u : TopCanonicalPlacement 0,
        let v := (topContourPlacementDatum u.1.2 u.2).1
        rescaleEven z 0 * topPlacedCoefficient a u *
          (if (v.val 0).2 = 0 ∧ (v.val 1).2 = 0 then
            diagonalRemainderWave (p 0) (v.val 1).1 else 0) := by
  classical
  let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
  let F := (diagonalRemainderResponse (p 0)).toMultilinearMap
  have hBound (v : RootedTopWord 0) :
      ‖F (fun i => planeFieldAt (v.val i))‖ ≤ 4 * ‖rootedTopWeight v‖ := by
    change ‖diagonalRemainderResponse (p 0) (fun i => planeFieldAt (v.val i))‖ ≤ _
    rw [diagonalRemainderResponse_point, quadraticRemainderWord_symbol_eq_relative, norm_rootedTopWeight]
    split_ifs
    · simpa only [v.property, sub_zero] using norm_diagonalRemainderWave_le (p 0) (v.val 1).1
    · rw [norm_zero]
      positivity
  have hF := topFastChild_response_hasSum_canonical hMass F
    (diagonalRemainderResponse_permute (p 0)) (diagonalRemainderResponse_translate (p 0))
    4 (by norm_num) hBound
  have hs (τ : ShellTree 0) (v : τ.Positions 0) :=
    secondUnarySlow_diagonal_placement_eq_response a w z τ v p
  change (∑' τ : ShellTree 0, ∑' v : τ.Positions 0,
    (secondUnarySlowWords a s τ 0 v).symbol 0 (fun _ => 0) (conservingMomenta p)) = _
  have he :
      (∑' τ : ShellTree 0, ∑' v : τ.Positions 0,
        (secondUnarySlowWords a s τ 0 v).symbol 0 (fun _ => 0) (conservingMomenta p)) =
      ∑' τ : ShellTree 0, rescaleEven z 0 * ∑' v : τ.Positions 0,
        (topFastChildWords a τ.2 v).response 0 F :=
    tsum_congr (fun τ => (tsum_congr (hs τ)).trans tsum_mul_left)
  rw [he, tsum_mul_left, hF.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun u => ?_
  let v := (topContourPlacementDatum u.1.2 u.2).1
  change rescaleEven z 0 * (diagonalRemainderResponse (p 0) (fun i => planeFieldAt (v.val i)) *
    topPlacedCoefficient a u) = _
  rw [diagonalRemainderResponse_point, quadraticRemainderWord_symbol_eq_relative, v.property, sub_zero]
  ring

/-- The horizontal first jet of the actual unary all-slow diagonal sum
vanishes after summing all printed inherited trees and their placements. -/
theorem secondUnarySlow_diagonal_outer_hasDerivAt :
    ∃ r > 0, ∀ (a : ℝ), |bareCoordinate a| ≤ r → ∀ (w z : ℝ),
      HasDerivAt (fun t : ℝ => ∑' τ : ShellTree 0, ∑' v : τ.Positions 0,
        (secondUnarySlowWords a ![(bareCoordinate a, 0), (w, z)] τ 0 v).symbol 0
          (fun _ => 0) (conservingMomenta (horizontal t))) 0 0 := by
  obtain ⟨r₁, hr₁, H₁⟩ := rootedTopWick_norm_summable_allDegrees
  obtain ⟨r₂, hr₂, H₂⟩ := topRootedDiagonalRemainder_horizontal_hasDerivAt
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun a ha w z => ?_⟩
  have hs := H₂ a (ha.trans (min_le_right _ _)) z
  refine hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  exact secondUnarySlow_diagonal_tsum_eq_rooted_of_mass (H₁ a (ha.trans (min_le_left _ _)) 0)
    w z (horizontal t)

end TiltedIsing.Impl.Reference.GMT17Printed
