-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedTreeBoundaryReflection
public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchPlacementMass
import all TiltedIsing.Impl.Reference.GMT17PrintedTreeIntegrability
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedTreeBoundaryReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchPlacementMass
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementTest
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Conserving Fourier tests of a guarded placement sum -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory

/-- D4 bounds an integral of the complete signed placement series
at any measurable momentum tuple against an integrable scalar weight.
The tuple need not have independent momenta. -/
theorem treeWords_hasSum_fourierIntegral_of_symbolMass {I X : Type*}
    [Countable I] [MeasurableSpace X] (μ : Measure X) (P : I → TreeWords)
    (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4)
    (K : X → Fin (2 * (d + 1)) → Momentum) (hK : Measurable K)
    (g : X → ℂ) (hg : Integrable g μ) (hP : Summable fun p => (P p).symbolMass d) :
    HasSum (fun p : I => ∫ x, (P p).symbol d c (K x) * g x ∂μ)
      (∫ x, (∑' p : I, (P p).symbol d c (K x)) * g x ∂μ) := by
  let f (p : I) (x : X) := (P p).symbol d c (K x) * g x
  let m (p : I) (x : X) := (P p).symbolMass d * ‖g x‖
  have hm (p : I) : Integrable (m p) μ := hg.norm.const_mul _
  have hpm (p : I) (x : X) : ‖f p x‖ ≤ m p x := by
    rw [show ‖f p x‖ = ‖(P p).symbol d c (K x)‖ * ‖g x‖ from norm_mul _ _]
    exact mul_le_mul_of_nonneg_right (norm_treeWords_symbol_le _ _ _ _) (norm_nonneg _)
  have hf (p : I) : Integrable (f p) μ :=
    (hm p).mono' (((P p).continuous_symbol d c).measurable.comp hK
      |>.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all μ (hpm p))
  have ht (p : I) : (∫ x, ‖f p x‖ ∂μ) ≤ (P p).symbolMass d * ∫ x, ‖g x‖ ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (hf p).norm (hm p) (hpm p)
  have hs : Summable (fun p => ∫ x, ‖f p x‖ ∂μ) :=
    (hP.mul_right _).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ht
  have h := hasSum_integral_of_summable_integral_norm hf hs
  have he (x : X) : (∑' p, f p x) = (∑' p : I, (P p).symbol d c (K x)) * g x := tsum_mul_right
  simpa only [he] using h

/-- The integrated child test can substitute two placement series that
agree on the active conserving tuples. Both exchanges are dominated by
the symbol mass, even for correlated incoming momenta. -/
theorem treeWords_fourierIntegral_hasSum_eq_of_conservingSymbols {I X : Type*}
    [Countable I] [MeasurableSpace X] (μ : Measure X) (P Q : I → TreeWords)
    {J d : ℕ} (c : Fin (2 * (d + 1)) → Fin 4)
    (K : X → FreeMomenta (2 * d + 1)) (hK : Measurable K)
    (g : X → ℂ) (hg : Integrable g μ)
    (hP : Summable fun p => (P p).symbolMass d) (hQ : Summable fun p => (Q p).symbolMass d)
    (hSupport : ∀ x, g x ≠ 0 → ∀ i, torusConservingMomenta c (K x) i ∈ allowedModes J)
    (hEq : ∀ k : FreeMomenta (2 * d + 1), (∀ i, torusConservingMomenta c k i ∈ allowedModes J) →
      (∑' p : I, (P p).symbol d c (torusConservingMomenta c k)) =
      (∑' p : I, (Q p).symbol d c (torusConservingMomenta c k))) :
    ∃ v : ℂ,
      HasSum (fun p : I => ∫ x, (P p).symbol d c (torusConservingMomenta c (K x)) * g x ∂μ) v ∧
      HasSum (fun p : I => ∫ x, (Q p).symbol d c (torusConservingMomenta c (K x)) * g x ∂μ) v := by
  have hMeas := (measurable_torusConservingMomenta c).comp hK
  have hLeft := treeWords_hasSum_fourierIntegral_of_symbolMass μ P d c _ hMeas g hg hP
  have hRight := treeWords_hasSum_fourierIntegral_of_symbolMass μ Q d c _ hMeas g hg hQ
  have he :
      (∫ x, (∑' p : I, (P p).symbol d c (torusConservingMomenta c (K x))) * g x ∂μ) =
      (∫ x, (∑' p : I, (Q p).symbol d c (torusConservingMomenta c (K x))) * g x ∂μ) := by
    refine integral_congr_ae (ae_of_all μ fun x => ?_)
    by_cases h : g x = 0
    · simp only [h, mul_zero]
    · exact congrArg (· * g x) (hEq (K x) (hSupport x h))
  exact ⟨_, hLeft, he.symm ▸ hRight⟩

/-- The initialized top tree has equal reflected and unreflected
placement symbols on every periodic conserving tuple. The reflected
bare anchor is first removed on that tuple, then the internal
placements are reindexed. -/
theorem printedTopTree_conservingSymbol_horizontal (a w : ℝ) {s d : ℕ}
    (E : Fin (s + 1) → BareEndpoint)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : FreeMomenta (2 * d + 1)) :
    let τ : ShellTree 0 := ⟨s, E⟩
    let hist : ShellHistory 0 := fun _ => (w, 0)
    (∑' p : τ.Positions 0, TreeWords.symbol
      ((τ.words a 0 hist 0 p).map printedHorizontalWord) d c (torusConservingMomenta c k)) =
    (∑' p : τ.Positions 0, (τ.words a 0 hist 0 p).symbol d c (torusConservingMomenta c k)) := by
  intro τ hist
  let e := printedHorizontalTopPlacement E
  let δ := (E 0).horizontalShift
  let K := torusConservingMomenta c k
  let T := (wordSymbolMap c K).toMultilinearMap
  change (∑' p : τ.Positions 0, TreeWords.response
    ((τ.words a 0 hist 0 p).map printedHorizontalWord) d T) = _
  calc
    _ = ∑' p : τ.Positions 0, (τ.words a 0 hist δ (e p)).symbol d c K := by
      apply tsum_congr
      intro p
      change TreeWords.response ((τ.words a 0 hist 0 p).map printedHorizontalWord) d T =
        (τ.words a 0 hist δ (e p)).response d T
      simpa only [show reflectY (0 : Position) = 0 from rfl, zero_add] using
        printedTopWords_horizontal_response a w E p 0 (wordSymbolMap c K)
    _ = ∑' p : τ.Positions 0, (τ.words a 0 hist 0 (e p)).symbol d c K := by
      apply tsum_congr
      intro p
      have ht := printedTreeWords_translateFrom_response a 0 hist τ (e p) 0 δ
      rw [zero_add] at ht
      exact (ht d T).trans (treeWords_torusSymbol_translate _ d c k δ)
    _ = _ := e.tsum_eq (fun p => (τ.words a 0 hist 0 p).symbol d c K)

private theorem TreeWords.symbolMass_horizontal (P : TreeWords) (d : ℕ) :
    TreeWords.symbolMass (P.map printedHorizontalWord) d = P.symbolMass d := by
  let f (M : WeightedWord) :=
    if M.1 = d then ‖M.2.weight‖ * ((2 * (M.1 + 1)).factorial : ℝ) *
      ∏ i, fieldMass (M.2.field i) else 0
  have hf : f ∘ printedHorizontalWord = f := by
    funext M
    rcases M with ⟨m, M⟩
    simp [f, printedHorizontalWord, fieldMass_printedHorizontalField]; rfl
  change ((P.map printedHorizontalWord).map f).sum = (P.map f).sum
  rw [List.map_map, hf]

/-- On a guarded inherited child, the two integrated Fourier tests
have identical placement sums once reflection holds on the conserving
symbols in that degree. D4 supplies both symbol masses, including the
mass of the reflected child. -/
theorem printedInheritedConservingTest_horizontal_hasSum_of_symbols {X : Type*}
    [MeasurableSpace X] (μ : Measure X) (a : ℝ) (j d : ℕ)
    (s : ShellHistory j) (τ : ShellTree j)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (s i).2)
    (c : Fin (2 * (d + 1)) → Fin 4) (K : X → FreeMomenta (2 * d + 1)) (hK : Measurable K)
    (g : X → ℂ) (hg : Integrable g μ)
    (hSupport : ∀ x, g x ≠ 0 → ∀ i, torusConservingMomenta c (K x) i ∈ allowedModes (j + 1))
    (hEq : ∀ k : FreeMomenta (2 * d + 1),
      (∀ i, torusConservingMomenta c k i ∈ allowedModes (j + 1)) →
      (∑' p : τ.Positions j, TreeWords.symbol
        ((τ.words a j s 0 p).map printedHorizontalWord) d c (torusConservingMomenta c k)) =
      (∑' p : τ.Positions j, (τ.words a j s 0 p).symbol d c (torusConservingMomenta c k))) :
    let T (W : TreeWords) := ∫ x, W.symbol d c (torusConservingMomenta c (K x)) * g x ∂μ
    ∃ v : ℂ,
      HasSum (fun p : τ.Positions j => T ((τ.words a j s 0 p).map printedHorizontalWord)) v ∧
      HasSum (fun p : τ.Positions j => T (τ.words a j s 0 p)) v := by
  let positionsCountable : Countable (τ.Positions j) := τ.countable_positions j
  obtain ⟨C, _, hC⟩ := τ.symbolMass_placement_bound a j s hZ hD d
  have hM := τ.summable_symbolMass_of_placement_bound a j s 0 d (hC 0)
  have hR : Summable (fun p : τ.Positions j =>
      TreeWords.symbolMass ((τ.words a j s 0 p).map printedHorizontalWord) d) :=
    hM.congr fun p => (TreeWords.symbolMass_horizontal _ _).symm
  exact treeWords_fourierIntegral_hasSum_eq_of_conservingSymbols μ
    (fun p : τ.Positions j => (τ.words a j s 0 p).map printedHorizontalWord)
    (τ.words a j s 0) c K hK g hg hR hM hSupport hEq

/-- The signed slot average of a Fourier product reads the ordinary
determinant symbol. This keeps the full permutation sum, so a normalized
alternating average uses exactly one additional factor `1 / n!`. -/
theorem printedBranchAlternatization_fourierIntegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {n : ℕ} (c : Fin n → Fin 4)
    (K : X → Fin n → Momentum) (hK : Measurable K) (g : X → ℂ) (hg : Integrable g μ)
    (R : MultilinearMap ℂ (fun _ : Fin n => PlaneField) ℂ)
    (hR : ∀ V, R V = ∫ x, (∏ i, fieldSymbol (c i) (K x i) (V i)) * g x ∂μ)
    (V : Fin n → PlaneField) :
    R.alternatization V = ∫ x, wordSymbol V c (K x) * g x ∂μ := by
  classical
  let P (σ : Equiv.Perm (Fin n)) (x : X) :=
    (∏ i, fieldSymbol (c i) (K x i) (V (σ i))) * g x
  have hP (σ : Equiv.Perm (Fin n)) : Integrable (P σ) μ := by
    let M := ∏ i, fieldMass (V (σ i))
    have hMeas (i : Fin n) : Measurable (fun x => fieldSymbol (c i) (K x i) (V (σ i))) :=
      (continuous_fieldSymbol (c i) (V (σ i))).measurable.comp ((measurable_pi_apply i).comp hK)
    have hprod : Measurable (fun x => ∏ i, fieldSymbol (c i) (K x i) (V (σ i))) :=
      Finset.measurable_prod _ fun i _ => hMeas i
    refine (hg.norm.const_mul M).mono' (hprod.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (ae_of_all μ fun x => ?_)
    simp only [P, norm_mul, norm_prod]
    exact mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_fieldSymbol_le _ _ _)
      (norm_nonneg _)
  have hTerm (σ : Equiv.Perm (Fin n)) :
      Equiv.Perm.sign σ • R.domDomCongr σ V =
        ∫ x, (((Equiv.Perm.sign σ : ℤ) : ℂ) * P σ x) ∂μ := by
    rw [MultilinearMap.domDomCongr_apply, hR, integral_const_mul, Units.smul_def, zsmul_eq_mul]
  rw [MultilinearMap.alternatization_apply]
  simp_rw [hTerm]
  rw [← integral_finsetSum _ (fun σ _ => (hP σ).const_mul _)]
  apply integral_congr_ae
  exact ae_of_all μ fun x => by
    simp only [P, wordSymbol, Matrix.det_apply', Matrix.of_apply, Finset.sum_mul, mul_assoc]

/-- Apply the alternating Fourier test to a finite child polynomial,
leaving all placement-dependent coefficients in its ordinary symbol. -/
theorem printedBranchAlternatization_response_eq_fourierIntegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {d : ℕ} (c : Fin (2 * (d + 1)) → Fin 4)
    (K : X → Fin (2 * (d + 1)) → Momentum) (hK : Measurable K)
    (g : X → ℂ) (hg : Integrable g μ)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ)
    (hR : ∀ V, R V = ∫ x, (∏ i, fieldSymbol (c i) (K x i) (V i)) * g x ∂μ)
    (P : TreeWords) :
    P.response d R.alternatization.toMultilinearMap =
      ∫ x, P.symbol d c (K x) * g x ∂μ := by
  classical
  let f (W : TreeWords) (x : X) := W.symbol d c (K x) * g x
  have hf (W : TreeWords) : Integrable (f W) μ :=
    (hg.norm.const_mul (W.symbolMass d)).mono'
      (((W.continuous_symbol d c).measurable.comp hK).aestronglyMeasurable.mul
        hg.aestronglyMeasurable)
      (ae_of_all μ fun x => by
        simp only [f, norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_treeWords_symbol_le _ _ _ _) (norm_nonneg _))
  change P.response d R.alternatization.toMultilinearMap = ∫ x, f P x ∂μ
  induction P with
  | nil => simp [f, TreeWords.response, TreeWords.symbol]
  | cons M P ih =>
    obtain ⟨m, M⟩ := M
    have hsplit (x : X) : f (⟨m, M⟩ :: P) x = f [⟨m, M⟩] x + f P x := by
      simp only [f, TreeWords.symbol, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, add_mul]
    simp_rw [hsplit]
    rw [integral_add (hf _) (hf _), ← ih]
    by_cases hm : m = d
    · subst m
      simp only [TreeWords.response, f, TreeWords.symbol, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, dite_true, AlternatingMap.coe_multilinearMap]
      simp only [mul_assoc]
      rw [integral_const_mul, printedBranchAlternatization_fourierIntegral μ c K hK g hg R hR]
    · simp [TreeWords.response, f, TreeWords.symbol, hm]

end TiltedIsing.Impl.Reference.GMT17Printed
