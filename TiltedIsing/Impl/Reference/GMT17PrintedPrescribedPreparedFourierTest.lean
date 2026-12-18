-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedPreparedSymbols
import TiltedIsing.Impl.Reference.GMT17PrintedMixedModes
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementTest
import all TiltedIsing.Impl.Reference.GMT17PrintedTreeIntegrability
import Mathlib.Tactic

/-! # Integrated tests of the prepared placement series -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory

/-- A positive-shell conserving density contains no mixed quadratic
configuration. The test therefore permits all incoming colour assignments. -/
theorem active_conserving_diagonal {J : ℕ} {c : Fin 2 → Fin 4} {p : FreeMomenta 1}
    (hp : ∀ i, torusConservingMomenta c p i ∈ allowedModes (J + 1)) :
    c 0 = c 1 := by
  by_contra hc
  exact mixed_inner_no_conserving_modes J hc p (hp 1) (hp 0)

/-- A supported conserving Fourier integral cannot distinguish two
prepared families with the same raw conserving symbols. D4 controls
both prepared placement masses. In the two-leg contribution mixed
colours are excluded by the support of the translated Fourier density. -/
theorem printedPreparedFourierTest_hasSum_of_conserving {ι : Type} [Countable ι]
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {w : ι → ℝ}
    {P Q : Position → ι → TreeWords} {N J : ℕ}
    (hP : PlacedWordControl w P N) (hQ : PlacedWordControl w Q N)
    (hw : Summable fun i => (w i ^ 4)⁻¹) (D : TiltedIsing.Impl.RG.InfraredShellData) (z : ℝ)
    (hEq : ∀ (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)),
      let k := torusConservingMomenta c p
      (∀ i, k i ∈ allowedModes (J + 1)) →
      (∑' i, (P 0 i).symbol d c k) = ∑' i, (Q 0 i).symbol d c k)
    (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (K : X → FreeMomenta (2 * d + 1))
    (hK : Measurable K) (g : X → ℂ) (hg : Integrable g μ)
    (hSupport : ∀ x, g x ≠ 0 → ∀ i, torusConservingMomenta c (K x) i ∈ allowedModes (J + 1)) :
    let T (W : TreeWords) := ∫ x, W.symbol d c (torusConservingMomenta c (K x)) * g x ∂μ
    ∃ v : ℂ,
      HasSum (fun i => T ((P 0 i).flatMap (prepareWord z))) v ∧
      HasSum (fun i => T ((Q 0 i).flatMap (prepareWord z))) v := by
  apply treeWords_fourierIntegral_hasSum_eq_of_conservingSymbols μ
    (fun i => (P 0 i).flatMap (prepareWord z)) (fun i => (Q 0 i).flatMap (prepareWord z))
    c K hK g hg ((hP.prepare z).summable_symbolMass hw 0 d)
      ((hQ.prepare z).summable_symbolMass hw 0 d) hSupport
  intro p hp
  apply printedPreparedSymbol_eq_of_conserving hP hQ hw D z hEq d c p _ hp
  cases d with
  | zero => exact Or.inr (active_conserving_diagonal hp)
  | succ d => exact Or.inl (Nat.succ_pos _)

private noncomputable def pointFourierResponse {n : ℕ}
    (c : Fin n → Fin 4) (k : Fin n → Momentum) :
    MultilinearMap ℂ (fun _ : Fin n => PlaneField) ℂ :=
  (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap (fun i => fieldSymbol (c i) (k i))

private theorem integrable_pointFourierResponse {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {n : ℕ} (c : Fin n → Fin 4) (K : X → Fin n → Momentum) (hK : Measurable K)
    (g : X → ℂ) (hg : Integrable g μ) (V : Fin n → PlaneField) :
    Integrable (fun x => pointFourierResponse c (K x) V * g x) μ := by
  classical
  let M := ∏ i, fieldMass (V i)
  have hm (i : Fin n) : Measurable (fun x => fieldSymbol (c i) (K x i) (V i)) :=
    (continuous_fieldSymbol (c i) (V i)).measurable.comp ((measurable_pi_apply i).comp hK)
  have hprod : Measurable (fun x => ∏ i, fieldSymbol (c i) (K x i) (V i)) :=
    Finset.measurable_prod _ fun i _ => hm i
  refine (hg.norm.const_mul M).mono' (hprod.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all μ fun x => ?_)
  simp only [pointFourierResponse, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, norm_mul, norm_prod, M]
  exact mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_fieldSymbol_le _ _ _)
    (norm_nonneg _)

/-- The integrated product of routed, possibly dependent Fourier waves
is multilinear in the complete incoming tuple. -/
noncomputable def printedBranchFourierResponse {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {n : ℕ} (c : Fin n → Fin 4) (K : X → Fin n → Momentum) (hK : Measurable K)
    (g : X → ℂ) (hg : Integrable g μ) :
    MultilinearMap ℂ (fun _ : Fin n => PlaneField) ℂ where
  toFun V := ∫ x, pointFourierResponse c (K x) V * g x ∂μ
  map_update_add' V i u w := by
    simp_rw [MultilinearMap.map_update_add, add_mul]
    exact integral_add (integrable_pointFourierResponse μ c K hK g hg _)
      (integrable_pointFourierResponse μ c K hK g hg _)
  map_update_smul' V i a u := by
    simp_rw [MultilinearMap.map_update_smul, smul_eq_mul, mul_assoc]
    exact integral_const_mul _ _

/-- The map evaluates the plane fields against their routed relative
momenta before integrating the fixed pairing density. -/
theorem printedBranchFourierResponse_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {n : ℕ} (c : Fin n → Fin 4) (K : X → Fin n → Momentum) (hK : Measurable K)
    (g : X → ℂ) (hg : Integrable g μ) (V : Fin n → PlaneField) :
    printedBranchFourierResponse μ c K hK g hg V =
      ∫ x, (∏ i, fieldSymbol (c i) (K x i) (V i)) * g x ∂μ := by
  unfold printedBranchFourierResponse pointFourierResponse
  rfl

/-- A routed vector of free momenta gives a measurable full conserving
tuple, including the wrapped distinguished momentum. -/
theorem printedBranchConservingTuple_measurable {n : ℕ} (c : Fin (n + 1) → Fin 4) :
    Measurable (torusConservingMomenta c) :=
  measurable_torusConservingMomenta c

/-- The signed slot average of one Fourier pairing test
sees only the raw conserving placement symbol after preparation. -/
theorem printedPreparedBranch_fourierResponse_hasSum_of_conserving {ι : Type} [Countable ι]
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {w : ι → ℝ}
    {P Q : Position → ι → TreeWords} {N J : ℕ}
    (hP : PlacedWordControl w P N) (hQ : PlacedWordControl w Q N)
    (hw : Summable fun i => (w i ^ 4)⁻¹) (D : TiltedIsing.Impl.RG.InfraredShellData) (z : ℝ)
    (hEq : ∀ (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)),
      let k := torusConservingMomenta c p
      (∀ i, k i ∈ allowedModes (J + 1)) →
      (∑' i, (P 0 i).symbol d c k) = ∑' i, (Q 0 i).symbol d c k)
    (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (K : X → FreeMomenta (2 * d + 1))
    (hK : Measurable K) (g : X → ℂ) (hg : Integrable g μ)
    (hSupport : ∀ x, g x ≠ 0 → ∀ i, torusConservingMomenta c (K x) i ∈ allowedModes (J + 1)) :
    let K' := torusConservingMomenta c ∘ K
    let R := printedBranchFourierResponse μ c K' ((printedBranchConservingTuple_measurable c).comp hK) g hg
    ∃ v : ℂ,
      HasSum (fun i => TreeWords.response ((P 0 i).flatMap (prepareWord z)) d
        R.alternatization.toMultilinearMap) v ∧
      HasSum (fun i => TreeWords.response ((Q 0 i).flatMap (prepareWord z)) d
        R.alternatization.toMultilinearMap) v := by
  intro K' R
  obtain ⟨v, h₁, h₂⟩ := printedPreparedFourierTest_hasSum_of_conserving μ
    hP hQ hw D z hEq d c K hK g hg hSupport
  have hMeas : Measurable K' := (printedBranchConservingTuple_measurable c).comp hK
  have hR (V) : R V = ∫ x, (∏ i, fieldSymbol (c i) (K' x i) (V i)) * g x ∂μ :=
    printedBranchFourierResponse_apply μ c K' hMeas g hg V
  have hTest (W : TreeWords) := printedBranchAlternatization_response_eq_fourierIntegral
    μ c K' hMeas g hg R hR W
  exact ⟨v, h₁.congr_fun (fun i => hTest _), h₂.congr_fun (fun i => hTest _)⟩

/-- Specialize the prepared Fourier test to the actual signed inherited
tree and its conjugate reflection. The hypothesis compares only the
unprepared placement symbols on the active conserving surface. -/
theorem printedInheritedPreparedFourierTest_horizontal_hasSum_of_symbols
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D : TiltedIsing.Impl.RG.InfraredShellData) (a z : ℝ) (j d : ℕ)
    (s : ShellHistory j) (τ : ShellTree j)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (s i).2)
    (hEq : ∀ (m : ℕ) (c : Fin (2 * (m + 1)) → Fin 4) (p : FreeMomenta (2 * m + 1)),
      let k := torusConservingMomenta c p
      (∀ i, k i ∈ allowedModes (j + 1)) →
      (∑' p : τ.Positions j, TreeWords.symbol
        ((τ.words a j s 0 p).map printedHorizontalWord) m c k) =
        ∑' p : τ.Positions j, (τ.words a j s 0 p).symbol m c k)
    (c : Fin (2 * (d + 1)) → Fin 4) (K : X → FreeMomenta (2 * d + 1))
    (hK : Measurable K) (g : X → ℂ) (hg : Integrable g μ)
    (hSupport : ∀ x, g x ≠ 0 → ∀ i, torusConservingMomenta c (K x) i ∈ allowedModes (j + 1)) :
    let K' := torusConservingMomenta c ∘ K
    let R := printedBranchFourierResponse μ c K' ((printedBranchConservingTuple_measurable c).comp hK) g hg
    ∃ v : ℂ,
      HasSum (fun p : τ.Positions j =>
        TreeWords.response (((τ.words a j s 0 p).map printedHorizontalWord).flatMap (prepareWord z)) d
          R.alternatization.toMultilinearMap) v ∧
      HasSum (fun p : τ.Positions j =>
        TreeWords.response ((τ.words a j s 0 p).flatMap (prepareWord z)) d R.alternatization.toMultilinearMap) v := by
  let positionsCountable : Countable (τ.Positions j) := τ.countable_positions j
  let h := τ.words_placedWordControl a j s hZ hD
  exact printedPreparedBranch_fourierResponse_hasSum_of_conserving μ h.horizontal h
    (τ.summable_placementWeight_inv_pow j) D z hEq d c K hK g hg hSupport

end TiltedIsing.Impl.Reference.GMT17Printed
