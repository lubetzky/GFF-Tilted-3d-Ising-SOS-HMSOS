-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquettePairSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquettePairSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryDiagonalFormula
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeSplit
import all TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedResolution
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementValence
import Mathlib.Tactic

/-! # The printed subtraction of a diagonal quadratic symbol -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The linear sine term in the two physical momentum coordinates of
GMT17 (6.10). A diagonal two-leg symbol has zero constant term. -/
@[expose] noncomputable def printedQuadraticSineJet (f : Momentum → ℂ) (p : Momentum) : ℂ :=
  deriv (fun t : ℝ => f (t, 0)) 0 * (Real.sin p.1 : ℂ) +
    deriv (fun t : ℝ => f (0, t)) 0 * (Real.sin p.2 : ℂ)

private theorem diagonalWave_stride (p : Momentum) :
    diagonalWave p e₁ = -2 * Complex.I * (Real.sin p.1 : ℂ) ∧
      diagonalWave p e₂ = -2 * Complex.I * (Real.sin p.2 : ℂ) := by
  have h (t : ℝ) : Complex.exp (-(t : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I) =
      -2 * Complex.I * (Real.sin t : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    ring_nf
    simp [Complex.I_sq, sub_eq_add_neg]
  exact ⟨by simpa [diagonalWave, positionCharacter, e₁] using h p.1,
    by simpa [diagonalWave, positionCharacter, e₂] using h p.2⟩

private theorem diagonalWave_hasDerivAt_zero (x : Position) :
    HasDerivAt (fun t : ℝ => diagonalWave (t, 0) x) (-2 * Complex.I * (x.1 : ℂ)) 0 ∧
      HasDerivAt (fun t : ℝ => diagonalWave (0, t) x) (-2 * Complex.I * (x.2 : ℂ)) 0 := by
  have h (m : ℤ) : HasDerivAt (fun t : ℝ =>
      Complex.exp (-(t : ℂ) * (m : ℂ) * Complex.I) -
        Complex.exp ((t : ℂ) * (m : ℂ) * Complex.I)) (-2 * Complex.I * (m : ℂ)) 0 := by
    have hpos := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (m : ℂ)).mul_const Complex.I).cexp
    have hneg := ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.neg).mul_const (m : ℂ)).mul_const Complex.I).cexp
    convert hneg.sub hpos using 1
    · funext t
      rfl
    · simp
      ring
  exact ⟨by simpa [diagonalWave, positionCharacter] using h x.1,
    by simpa [diagonalWave, positionCharacter] using h x.2⟩

private theorem pointWord_diagonal_eq_relative (w : Fin 2 → Leg) (c : Fin 4) (p : Momentum) :
    wordSymbol (fun i => planeFieldAt (w i)) (fun _ => c) ![-p, p] =
      if (w 0).2 = c ∧ (w 1).2 = c then diagonalWave p ((w 1).1 - (w 0).1) else 0 := by
  have h (k : Momentum) (b : Leg) : fieldSymbol c k (planeFieldAt b) =
      if b.2 = c then positionCharacter (-k) b.1 else 0 := by
    simp [fieldSymbol, planeFieldAt, Finsupp.linearCombination]
  simp only [wordSymbol, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, h, neg_neg]
  by_cases h₀ : (w 0).2 = c <;> by_cases h₁ : (w 1).2 = c <;>
    simp only [h₀, h₁, ite_true, ite_false, and_true, and_false, zero_mul, mul_zero, sub_self]
  simp only [diagonalWave, char_sub_position, neg_neg]
  ring

private theorem pointWord_diagonal_hasDerivAt (w : Fin 2 → Leg) (c : Fin 4) :
    let f (p : Momentum) := wordSymbol (fun i => planeFieldAt (w i)) (fun _ => c) ![-p, p]
    DifferentiableAt ℝ (fun t : ℝ => f (t, 0)) 0 ∧
      DifferentiableAt ℝ (fun t : ℝ => f (0, t)) 0 := by
  intro f
  simp_rw [f, pointWord_diagonal_eq_relative]
  split_ifs
  · exact ⟨(diagonalWave_hasDerivAt_zero _).1.differentiableAt,
      (diagonalWave_hasDerivAt_zero _).2.differentiableAt⟩
  · exact ⟨differentiableAt_const _, differentiableAt_const _⟩

/-- The quadratic subtraction holds in each diagonal Majorana colour
on the physical conserving line, retaining the two determinant signs. -/
theorem printedPreparedPointQuadratic_symbol (w : Fin 2 → Leg) (c : Fin 4) (p : Momentum) :
    let f (k : Momentum) := wordSymbol (fun i => planeFieldAt (w i)) (fun _ => c) ![-k, k]
    wordSymbol (quadraticRemainderWord w) (fun _ => c) ![-p, p] =
      f p - printedQuadraticSineJet f p := by
  intro f
  simp_rw [f, pointWord_diagonal_eq_relative, quadraticRemainder_diagonal_eq_relative]
  unfold printedQuadraticSineJet
  by_cases h : (w 0).2 = c ∧ (w 1).2 = c
  · simp only [ite_eq_left h, (diagonalWave_hasDerivAt_zero _).1.deriv,
      (diagonalWave_hasDerivAt_zero _).2.deriv]
    rw [diagonalRemainderWave, (diagonalWave_stride p).1, (diagonalWave_stride p).2]
    ring
  · simp [h]

private theorem quadraticSineJet_sum {ι : Type*} (s : Finset ι) (f : ι → Momentum → ℂ)
    (h : ∀ i ∈ s, DifferentiableAt ℝ (fun t : ℝ => f i (t, 0)) 0 ∧
      DifferentiableAt ℝ (fun t : ℝ => f i (0, t)) 0) (p : Momentum) :
    printedQuadraticSineJet (fun k => ∑ i ∈ s, f i k) p = ∑ i ∈ s, printedQuadraticSineJet (f i) p := by
  unfold printedQuadraticSineJet
  rw [deriv_fun_sum (fun i hi => (h i hi).1), deriv_fun_sum (fun i hi => (h i hi).2),
    Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]

private theorem quadraticSineJet_mul (b : ℂ) (f : Momentum → ℂ)
    (h : DifferentiableAt ℝ (fun t : ℝ => f (t, 0)) 0 ∧
      DifferentiableAt ℝ (fun t : ℝ => f (0, t)) 0) (p : Momentum) :
    printedQuadraticSineJet (fun k => b * f k) p = b * printedQuadraticSineJet f p := by
  unfold printedQuadraticSineJet
  rw [deriv_const_mul b h.1, deriv_const_mul b h.2]
  ring

private theorem word_diagonal_resolve (F : Fin 2 → PlaneField) (c : Fin 4) (p : Momentum) :
    wordSymbol F (fun _ => c) ![-p, p] = ∑ w ∈ Fintype.piFinset (fun i => (F i).support),
      (∏ i, F i (w i)) * wordSymbol (fun i => planeFieldAt (w i)) (fun _ => c) ![-p, p] := by
  exact word_eq_sum_points (wordSymbolMap (fun _ => c) ![-p, p]).toMultilinearMap F

private theorem resolvedWord_diagonal_differentiable (F : Fin 2 → PlaneField) (c : Fin 4) :
    let f (p : Momentum) := wordSymbol F (fun _ => c) ![-p, p]
    DifferentiableAt ℝ (fun t : ℝ => f (t, 0)) 0 ∧
      DifferentiableAt ℝ (fun t : ℝ => f (0, t)) 0 := by
  intro f
  simp_rw [f, word_diagonal_resolve F c]
  constructor
  · exact (HasDerivAt.fun_sum fun w _ =>
      ((pointWord_diagonal_hasDerivAt w c).1.hasDerivAt.const_mul (∏ i, F i (w i)))).differentiableAt
  · exact (HasDerivAt.fun_sum fun w _ =>
      ((pointWord_diagonal_hasDerivAt w c).2.hasDerivAt.const_mul (∏ i, F i (w i)))).differentiableAt

/-- For a finite two-leg word, resolving the slot supports and applying
the printed preparation gives the sine subtraction of the same raw
conserving symbol, followed by field normalization. -/
theorem printedPreparedWordQuadratic_symbol (z : ℝ) (M : PlaneGroupedMonomial 0)
    (c : Fin 4) (p : Momentum) :
    let f (k : Momentum) := wordSymbol M.field (fun _ => c) ![-k, k]
    (prepareWord z ⟨0, M⟩).symbol 0 (fun _ => c) ![-p, p] =
      rescaleEven z 0 * M.weight * (f p - printedQuadraticSineJet f p) := by
  classical
  intro f
  let S := Fintype.piFinset fun i => (M.field i).support
  let b (w : Fin 2 → Leg) := ∏ i, M.field i (w i)
  let g (w : Fin 2 → Leg) (k : Momentum) :=
    wordSymbol (fun i => planeFieldAt (w i)) (fun _ => c) ![-k, k]
  have hf : f = fun k => ∑ w ∈ S, b w * g w k := funext (word_diagonal_resolve M.field c)
  have hd (w : Fin 2 → Leg) : DifferentiableAt ℝ (fun t : ℝ => g w (t, 0)) 0 ∧
      DifferentiableAt ℝ (fun t : ℝ => g w (0, t)) 0 := pointWord_diagonal_hasDerivAt w c
  have hS : printedQuadraticSineJet f p = ∑ w ∈ S, b w * printedQuadraticSineJet (g w) p := by
    rw [hf, quadraticSineJet_sum S (fun w k => b w * g w k)
      (fun w _ => ⟨(hd w).1.const_mul _, (hd w).2.const_mul _⟩)]
    exact Finset.sum_congr rfl fun w _ => quadraticSineJet_mul (b w) (g w) (hd w) p
  have hp (w : Fin 2 → Leg) :
      (remainderAt 0 (rescaleEven z 0 * M.weight * b w) w).symbol 0 (fun _ => c) ![-p, p] =
        rescaleEven z 0 * M.weight * b w * (g w p - printedQuadraticSineJet (g w) p) := by
    simp only [remainderAt, TreeWords.symbol, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, dite_true]
    exact congrArg ((rescaleEven z 0 * M.weight * b w) * ·) (printedPreparedPointQuadratic_symbol w c p)
  change TreeWords.symbol (S.toList.flatMap fun w => remainderAt 0 (rescaleEven z 0 * M.weight * b w) w)
    0 (fun _ => c) ![-p, p] = _
  rw [show TreeWords.symbol (S.toList.flatMap fun w => remainderAt 0 (rescaleEven z 0 * M.weight * b w) w)
      0 (fun _ => c) ![-p, p] = ∑ w ∈ S,
        (remainderAt 0 (rescaleEven z 0 * M.weight * b w) w).symbol 0 (fun _ => c) ![-p, p] by
      unfold TreeWords.symbol
      rw [list_sum_map_flatMap, Finset.sum_map_toList]]
  simp_rw [hp, hS, congrFun hf p, mul_sub, mul_assoc (rescaleEven z 0 * M.weight),
    Finset.sum_sub_distrib, ← Finset.mul_sum]

private theorem quadraticSineJet_add (f g : Momentum → ℂ)
    (hf : DifferentiableAt ℝ (fun t : ℝ => f (t, 0)) 0 ∧
      DifferentiableAt ℝ (fun t : ℝ => f (0, t)) 0)
    (hg : DifferentiableAt ℝ (fun t : ℝ => g (t, 0)) 0 ∧
      DifferentiableAt ℝ (fun t : ℝ => g (0, t)) 0) (p : Momentum) :
    printedQuadraticSineJet (fun k => f k + g k) p =
      printedQuadraticSineJet f p + printedQuadraticSineJet g p := by
  unfold printedQuadraticSineJet
  rw [deriv_fun_add hf.1 hg.1, deriv_fun_add hf.2 hg.2]
  ring

private theorem singletonWord_diagonal_differentiable (M : Σ d : ℕ, PlaneGroupedMonomial d) (c : Fin 4) :
    let f (p : Momentum) := TreeWords.symbol [M] 0 (fun _ => c) ![-p, p]
    DifferentiableAt ℝ (fun t : ℝ => f (t, 0)) 0 ∧
      DifferentiableAt ℝ (fun t : ℝ => f (0, t)) 0 := by
  intro f
  obtain ⟨d, M⟩ := M
  cases d with
  | zero =>
    simp only [f, TreeWords.symbol, List.map_singleton, dite_true, List.sum_singleton]
    have h := resolvedWord_diagonal_differentiable M.field c
    exact ⟨h.1.const_mul _, h.2.const_mul _⟩
  | succ d =>
    simp only [f, TreeWords.symbol, List.map_singleton, Nat.succ_ne_zero, dite_false,
      List.sum_singleton]
    exact ⟨differentiableAt_const _, differentiableAt_const _⟩

private theorem words_diagonal_differentiable (P : TreeWords) (c : Fin 4) :
    let f (p : Momentum) := P.symbol 0 (fun _ => c) ![-p, p]
    DifferentiableAt ℝ (fun t : ℝ => f (t, 0)) 0 ∧
      DifferentiableAt ℝ (fun t : ℝ => f (0, t)) 0 := by
  intro f
  induction P with
  | nil => exact ⟨differentiableAt_const _, differentiableAt_const _⟩
  | cons M P ih =>
    simp_rw [f, show M :: P = [M] ++ P from rfl, TreeWords.symbol_append_eq]
    have hm := singletonWord_diagonal_differentiable M c
    exact ⟨hm.1.add ih.1, hm.2.add ih.2⟩

/-- At opposite physical momenta the whole finite signed quadratic
symbol is prepared by subtracting its two physical sine derivatives.
The derivative is taken after summing the inherited words. -/
theorem printedPreparedWordsQuadratic_symbol (z : ℝ) (P : TreeWords)
    (c : Fin 4) (p : Momentum) :
    let f (k : Momentum) := P.symbol 0 (fun _ => c) ![-k, k]
    TreeWords.symbol (P.flatMap (prepareWord z)) 0 (fun _ => c) ![-p, p] =
      rescaleEven z 0 * (f p - printedQuadraticSineJet f p) := by
  intro f
  induction P with
  | nil => simp [f, TreeWords.symbol, printedQuadraticSineJet]
  | cons M P ih =>
    let g (k : Momentum) := TreeWords.symbol [M] 0 (fun _ => c) ![-k, k]
    let k (v : Momentum) := TreeWords.symbol P 0 (fun _ => c) ![-v, v]
    have hfg : f = fun v => g v + k v := funext fun v => TreeWords.symbol_append_eq [M] P 0 _ _
    have hM : (prepareWord z M).symbol 0 (fun _ => c) ![-p, p] =
        rescaleEven z 0 * (g p - printedQuadraticSineJet g p) := by
      by_cases h : M.1 = 0
      · obtain ⟨d, M⟩ := M
        change d = 0 at h
        subst d
        let v (k : Momentum) := wordSymbol M.field (fun _ => c) ![-k, k]
        have hg : g = fun k => M.weight * v k := by
          funext k
          simp [g, v, TreeWords.symbol]
        rw [hg, quadraticSineJet_mul M.weight v (resolvedWord_diagonal_differentiable M.field c),
          printedPreparedWordQuadratic_symbol]
        ring
      · have hzero : (prepareWord z M).symbol 0 (fun _ => c) ![-p, p] = 0 := by
          unfold TreeWords.symbol
          refine List.sum_eq_zero fun x hx => ?_
          obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hx
          exact dite_eq_right (by rw [prepareWord_mem_degree hN]; exact h)
        rw [hzero]
        simp [g, TreeWords.symbol, h, printedQuadraticSineJet]
    rw [List.flatMap_cons, TreeWords.symbol_append_eq, hM, ih, hfg,
      quadraticSineJet_add g k (singletonWord_diagonal_differentiable M c)
        (words_diagonal_differentiable P c)]
    ring

end TiltedIsing.Impl.Reference.GMT17Printed
