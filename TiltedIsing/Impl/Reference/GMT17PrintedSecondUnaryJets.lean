-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondJetIdentities
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementD4
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementTest
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondRemainderContraction
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondSinglePlaquette
import all TiltedIsing.Impl.Reference.GMT17NativePlaneConservingReadouts
import Mathlib.Tactic

/-! # The all-slow part of an inherited unary continuation

The kinetic jet and the constant quartic of each such continuation vanish
after summing the relative placements. The fast complement is separate.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The all-slow polynomial of a unary second-shell tree with inherited
child `τ`. The other term at that vertex has a nonempty fast complement. -/
noncomputable def secondUnarySlowWords (a : ℝ) (s : ShellHistory 1) (τ : ShellTree 0)
    (x : Position) (p : τ.Positions 0) : TreeWords :=
  (τ.words a 0 (s ∘ Fin.castSucc) x p).flatMap (prepareWord (s (Fin.last 1)).2)

private theorem prepareWord_quadratic_word_symbol_hasDerivAt {z : ℝ} {M N : WeightedWord}
    (hN : N ∈ prepareWord z M) (he : N.1 = 0) :
    HasDerivAt (fun t : ℝ =>
      wordSymbol (Eq.ndrec (motive := fun d => Fin (2 * (d + 1)) → PlaneField) N.2.field he)
        (fun _ => 0) (conservingMomenta (horizontal t))) 0 0 := by
  obtain ⟨d, V⟩ := M
  have hd : d = 0 := (prepareWord_mem_degree hN).symm.trans he
  subst d
  rw [prepareWord] at hN
  obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hN
  rw [remainderAt] at hv
  obtain rfl := List.mem_singleton.mp hv
  exact quadraticRemainderWord_horizontal_hasDerivAt v

/-- Every placed all-slow inherited quadratic remainder has zero
horizontal first derivative after summing its finite field occurrences. -/
theorem secondUnarySlowWords_horizontal_hasDerivAt (a : ℝ) (s : ShellHistory 1)
    (τ : ShellTree 0) (x : Position) (p : τ.Positions 0) :
    HasDerivAt (fun t : ℝ =>
      (secondUnarySlowWords a s τ x p).symbol 0 (fun _ => 0)
        (conservingMomenta (horizontal t))) 0 0 := by
  classical
  let P := τ.words a 0 (s ∘ Fin.castSucc) x p
  let z := (s (Fin.last 1)).2
  change HasDerivAt (fun t : ℝ =>
    TreeWords.symbol (P.flatMap (prepareWord z)) 0 (fun _ => 0)
      (conservingMomenta (horizontal t))) (0 : ℂ) 0
  generalize hL : P.flatMap (prepareWord z) = L
  change TreeWords at L
  have hmem : ∀ N ∈ L, ∃ M, N ∈ prepareWord z M := by
    rw [← hL]
    intro N hN
    obtain ⟨M, _, hM⟩ := List.mem_flatMap.mp hN
    exact ⟨M, hM⟩
  clear hL
  induction L with
  | nil => exact hasDerivAt_const _ _
  | cons N L ih =>
    have h := ih (fun M hM => hmem M (List.mem_cons_of_mem _ hM))
    obtain ⟨M, hM⟩ := hmem N List.mem_cons_self
    unfold TreeWords.symbol at h ⊢
    simp only [List.map_cons, List.sum_cons]
    by_cases he : N.1 = 0
    · simp only [dif_pos he]
      have hd := ((prepareWord_quadratic_word_symbol_hasDerivAt hM he).const_mul N.2.weight).add h
      convert hd using 1 <;> simp
    · simpa only [dif_neg he, zero_add] using h

/-- The sum over placements of each unary all-slow inherited
quartic vanishes at zero relative momenta. The same holds for
the outer series of these quartic values. -/
theorem secondUnarySlow_quartic_tsum_zero (a : ℝ) (s : ShellHistory 1)
    (c : Fin 4 → Fin 4) :
    (∑' τ : ShellTree 0, ∑' p : τ.Positions 0,
      (secondUnarySlowWords a s τ 0 p).symbol 1 c (fun _ => 0)) = 0 := by
  refine (tsum_congr fun τ => ?_).trans tsum_zero
  refine (tsum_congr fun p => ?_).trans tsum_zero
  apply TreeWords.quarticSymbol_zero_of_words
  intro N hN he
  obtain ⟨M, _, hM⟩ := List.mem_flatMap.mp hN
  exact prepareWord_quartic_word_symbol_zero hM he c

private noncomputable def horizontalFieldSlope (F : PlaneField) (u t : ℝ) : ℂ :=
  F.sum fun x b =>
    b * (if x.2 = 0 then positionCharacter (-(u * t, (0 : ℝ))) x.1 *
      (Complex.I * ((-u * (x.1.1 : ℝ) : ℝ) : ℂ)) else 0)

private theorem horizontalField_hasDerivAt (F : PlaneField) (u t : ℝ) :
    HasDerivAt (fun v : ℝ => fieldSymbol 0 (u * v, 0) F) (horizontalFieldSlope F u t) t := by
  unfold horizontalFieldSlope fieldSymbol
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
  refine HasDerivAt.fun_sum (fun x _ => ?_)
  by_cases hx : x.2 = 0
  · simp only [hx, ite_true]
    have hlin : HasDerivAt (fun v : ℝ => -u * v) (-u) t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-u)
    have h := ((horizontalCharacter_hasDerivAt x.1 (-u * t)).scomp t hlin).const_mul (F x)
    convert h using 1
    · funext v
      simp [neg_mul]
    · rw [Complex.real_smul, show -(u * t, (0 : ℝ)) = (-u * t, 0) by simp [neg_mul]]
      push_cast
      ring
  · simpa only [hx, ite_false, mul_zero] using (hasDerivAt_const t (0 : ℂ))

private theorem norm_horizontalFieldSlope_le (F : PlaneField) (u t R : ℝ)
    (hF : FieldWithin 0 R F) (hR : 0 ≤ R) :
    ‖horizontalFieldSlope F u t‖ ≤ fieldMass F * (|u| * R) := by
  rw [horizontalFieldSlope, fieldMass]
  unfold Finsupp.sum
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x hx
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  split_ifs
  · have hpos : ‖((x.1.1 : ℤ) : ℝ)‖ ≤ R := by
      have hb := hF x hx
      rw [show realPosition (0 : Position) = (0 : ℝ × ℝ) by simp [realPosition], dist_zero_left] at hb
      exact (norm_fst_le (realPosition x.1)).trans hb
    have hchar : ‖positionCharacter (-(u * t, (0 : ℝ))) x.1‖ = 1 := by
      simp [positionCharacter, Complex.norm_exp, Complex.mul_re]
    simpa only [norm_mul, hchar, Complex.norm_I, Complex.norm_real, one_mul, norm_neg,
      Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hpos (abs_nonneg u)
  · rw [norm_zero]
    positivity

private noncomputable def horizontalWordSlope (F : Fin 2 → PlaneField) (t : ℝ) : ℂ :=
  (horizontalFieldSlope (F 0) (-1) t * fieldSymbol 0 (t, 0) (F 1) +
    fieldSymbol 0 (-t, 0) (F 0) * horizontalFieldSlope (F 1) 1 t) -
  (horizontalFieldSlope (F 0) 1 t * fieldSymbol 0 (-t, 0) (F 1) +
    fieldSymbol 0 (t, 0) (F 0) * horizontalFieldSlope (F 1) (-1) t)

private theorem horizontalWord_hasDerivAt (F : Fin 2 → PlaneField) (t : ℝ) :
    HasDerivAt (fun v : ℝ => wordSymbol F (fun _ => 0) (conservingMomenta (horizontal v)))
      (horizontalWordSlope F t) t := by
  have h (i : Fin 2) (u : ℝ) := horizontalField_hasDerivAt (F i) u t
  convert (((h 0 (-1)).mul (h 1 1)).sub ((h 0 1).mul (h 1 (-1)))) using 1
  · funext v
    simp [wordSymbol, Matrix.det_fin_two, conservingMomenta, horizontal, add_comm]
  · simp [horizontalWordSlope, add_comm]

private theorem norm_horizontalWordSlope_le (F : Fin 2 → PlaneField) (t R : ℝ)
    (hF : ∀ i, FieldWithin 0 R (F i)) (hM : ∀ i, fieldMass (F i) ≤ R)
    (hR : 0 ≤ R) : ‖horizontalWordSlope F t‖ ≤ 4 * R ^ 3 := by
  have hS (i : Fin 2) (u : ℝ) (hu : |u| = 1) : ‖horizontalFieldSlope (F i) u t‖ ≤ R^2 := by
    simpa only [hu, one_mul, pow_two] using
      (norm_horizontalFieldSlope_le (F i) u t R (hF i) hR).trans
        (mul_le_mul_of_nonneg_right (hM i) (mul_nonneg (abs_nonneg u) hR))
  have hE (i : Fin 2) (k : Momentum) : ‖fieldSymbol 0 k (F i)‖ ≤ R :=
    (norm_fieldSymbol_le _ _ _).trans (hM i)
  rw [horizontalWordSlope]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  simp only [norm_mul]
  calc
    _ ≤ R^2 * R + R * R^2 + (R^2 * R + R * R^2) := by
      gcongr <;> first | exact hS _ _ (by norm_num) | exact hE _ _
    _ = _ := by ring

private noncomputable def TreeWords.horizontalSlope (P : TreeWords) (t : ℝ) : ℂ := by
  classical
  exact (P.map fun M : WeightedWord => if h : M.1 = 0 then
    M.2.weight * horizontalWordSlope
      (Eq.ndrec (motive := fun d => Fin (2 * (d + 1)) → PlaneField) M.2.field h) t else 0).sum

private theorem TreeWords.symbol_horizontal_hasDerivAt (P : TreeWords) (t : ℝ) :
    HasDerivAt (fun v : ℝ => P.symbol 0 (fun _ => 0) (conservingMomenta (horizontal v)))
      (P.horizontalSlope t) t := by
  classical
  induction P with
  | nil => exact hasDerivAt_const _ _
  | cons M P ih =>
    unfold TreeWords.symbol TreeWords.horizontalSlope at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    by_cases h : M.1 = 0
    · simp only [dif_pos h]
      have hd := horizontalWord_hasDerivAt
        (Eq.ndrec (motive := fun d => Fin (2 * (d + 1)) → PlaneField) M.2.field h) t
      convert (hd.const_mul M.2.weight).add ih using 1
    · simpa only [dif_neg h, zero_add] using ih

private theorem TreeWords.norm_horizontalSlope_le (P : TreeWords) (t R : ℝ) (hR : 0 ≤ R)
    (hF : ∀ M ∈ P, ∀ i, FieldWithin 0 R (M.2.field i) ∧ fieldMass (M.2.field i) ≤ R) :
    ‖P.horizontalSlope t‖ ≤ P.weightMass * (4 * R ^ 3) := by
  classical
  induction P with
  | nil => simp [TreeWords.horizontalSlope, TreeWords.weightMass]
  | cons M P ih =>
    simp only [TreeWords.horizontalSlope, TreeWords.weightMass, List.map_cons, List.sum_cons, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_
      (ih fun N hN => hF N (List.mem_cons_of_mem _ hN)))
    obtain ⟨d, M⟩ := M
    by_cases hd : d = 0
    · subst d
      change ‖M.weight * horizontalWordSlope M.field t‖ ≤ ‖M.weight‖ * (4 * R ^ 3)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_horizontalWordSlope_le M.field t R
        (fun i => (hF ⟨0, M⟩ List.mem_cons_self i).1)
        (fun i => (hF ⟨0, M⟩ List.mem_cons_self i).2) hR) (norm_nonneg M.weight)
    · simp only [dif_neg hd, norm_zero]
      positivity

/-- The kinetic jet of a unary all-slow continuation is zero even after
summing its relative endpoint placements. Three powers pay for the two
external field masses and a first derivative, and the remaining four
give the summable placement envelope. -/
theorem secondUnarySlow_diagonal_tsum_hasDerivAt (a : ℝ) (s : ShellHistory 1) (τ : ShellTree 0)
    (hZ : 1 + (s 0).2 ≠ 0) (hD : dressingDefined 0 (s 0).2) :
    HasDerivAt (fun t : ℝ => ∑' p : τ.Positions 0,
      (secondUnarySlowWords a s τ 0 p).symbol 0 (fun _ => 0)
        (conservingMomenta (horizontal t))) 0 0 := by
  let W := τ.placementWeight 0
  let P := secondUnarySlowWords a s τ
  have h := (τ.words_placedWordControl a 0 (s ∘ Fin.castSucc)
    (fun i => by have : i = 0 := Fin.eq_zero i; subst i; exact hZ)
    (fun i => by have : i = 0 := Fin.eq_zero i; subst i; exact hD)).prepare (s (Fin.last 1)).2
  obtain ⟨K, hK, hF⟩ := h.fields
  obtain ⟨C, hC, hM⟩ := h.moments 7
  have h₀ (p : τ.Positions 0) : 0 < W p := zero_lt_one.trans_le (τ.placementWeight_ge_one 0 p)
  have hnorm {n : ℕ} (hn : n ≤ 3) (p : τ.Positions 0) :
      (P 0 p).weightMass * W p ^ n ≤ C * (W p ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (h₀ p) _), mul_assoc, ← pow_add]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (τ.placementWeight_ge_one 0 p) (by omega)) ?_).trans (hM 0 p)
    unfold TreeWords.weightMass
    exact List.sum_nonneg (fun _ hb => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; exact norm_nonneg _)
  have hK₀ := zero_le_one.trans hK
  have hb (p : τ.Positions 0) (t : ℝ) :
      ‖(P 0 p).horizontalSlope t‖ ≤ (4 * K ^ 3 * C) * (W p ^ 4)⁻¹ := by
    have hWp := (h₀ p).le
    refine ((P 0 p).norm_horizontalSlope_le t (K * W p) (mul_nonneg hK₀ hWp)
      (fun M hM i => hF 0 p M hM i)).trans ?_
    calc
      _ = (4 * K ^ 3) * ((P 0 p).weightMass * W p ^ 3) := by ring
      _ ≤ (4 * K ^ 3) * (C * (W p ^ 4)⁻¹) :=
        mul_le_mul_of_nonneg_left (hnorm le_rfl p) (by positivity)
      _ = _ := by ring
  have hs : Summable (fun p : τ.Positions 0 =>
      (P 0 p).symbol 0 (fun _ => 0) (conservingMomenta (horizontal 0))) := by
    apply Summable.of_norm
    refine ((τ.summable_placementWeight_inv_pow 0).mul_left (2 * K ^ 2 * C)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun p => (norm_treeWords_symbol_le _ _ _ _).trans ?_)
    refine (TreeWords.symbolMass_le_weightMass_of_field_bound _ 0 (K * W p) (mul_nonneg hK₀ (h₀ p).le)
      (fun M hM i => (hF 0 p M hM i).2)).trans ?_
    norm_num
    calc
      _ = (2 * K ^ 2) * ((P 0 p).weightMass * W p ^ 2) := by
        change (P 0 p).weightMass * (2 * (K * W p) ^ 2) = _
        ring
      _ ≤ (2 * K ^ 2) * (C * (W p ^ 4)⁻¹) :=
        mul_le_mul_of_nonneg_left (hnorm (by omega) p) (by positivity)
      _ = _ := by ring
  have hderiv := hasDerivAt_tsum ((τ.summable_placementWeight_inv_pow 0).mul_left (4 * K ^ 3 * C))
    (fun p t => (P 0 p).symbol_horizontal_hasDerivAt t) hb hs (0 : ℝ)
  have hz (p : τ.Positions 0) : (P 0 p).horizontalSlope 0 = 0 :=
    ((P 0 p).symbol_horizontal_hasDerivAt 0).unique (secondUnarySlowWords_horizontal_hasDerivAt a s τ 0 p)
  simpa only [hz, tsum_zero] using hderiv

end TiltedIsing.Impl.Reference.GMT17Printed
