-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarHistoryProductMass
public import TiltedIsing.Impl.RG.ReferencePlanarScaledHistoryMass
public import TiltedIsing.Impl.RG.ReferencePlanarRestoredHistoryPair
public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellTreeIntegral
import Mathlib.Tactic

/-! # The common-input square-torus shell history comparison -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem integrate_history_error {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (μ i).variation]
    (T P : (∀ i, X i) → ℂ) (hP : Measurable P)
    (w : ∀ i, X i → ℝ≥0∞) (hw : ∀ i, Measurable (w i))
    (hwfin : ∀ i, (∫⁻ x, w i x ∂(μ i).variation) < ⊤)
    (ρ C : ℝ≥0∞) (hρ₀ : ρ ≠ 0) (hρ : ρ ≠ ∞) (hC : C ≠ ∞) :
    let ν := referenceUV_coefficientProduct μ
    let B := ContinuousLinearMap.mul ℝ ℂ
    ν.Integrable T →
    (∀ x, ρ * ‖T x - P x‖ₑ ≤ C * ∏ i, w i (x i)) →
    ν.Integrable P ∧
      ρ * ‖(∫ᵛ x, T x ∂[B; ν]) - ∫ᵛ x, P x ∂[B; ν]‖ₑ ≤
        C * ∏ i, ∫⁻ x, w i x ∂(μ i).variation := by
  intro ν B hT hcmp
  have hw' : Measurable (fun x : ∀ i, X i => ∏ i, w i (x i)) :=
    Finset.measurable_prod Finset.univ fun i _ => (hw i).comp (measurable_pi_apply i)
  have hfin : (∫⁻ x, ρ * ‖T x - P x‖ₑ ∂ν.variation) < ⊤ := calc
    _ ≤ ∫⁻ x, C * ∏ i, w i (x i) ∂Measure.pi (fun i => (μ i).variation) :=
      (lintegral_mono hcmp).trans (lintegral_mono'
        (referenceUV_coefficientProduct_variation_le μ) le_rfl)
    _ = C * ∏ i, ∫⁻ x, w i x ∂(μ i).variation := by
      rw [lintegral_const_mul _ hw', lintegral_pi_mul _ _ hw]
    _ < ⊤ := ENNReal.mul_lt_top hC.lt_top (ENNReal.prod_lt_top fun i _ => hwfin i)
  rw [lintegral_const_mul' _ _ hρ] at hfin
  have herr : ν.Integrable (fun x => T x - P x) := by
    refine ⟨hT.aestronglyMeasurable.sub hP.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖T x - P x‖ₑ ∂ν.variation) < ⊤
    by_contra! htop
    rw [top_unique htop, ENNReal.mul_top hρ₀] at hfin
    exact (lt_irrefl _) hfin
  have hPi : ν.Integrable P :=
    (hT.sub herr).congr (Filter.Eventually.of_forall fun _ => sub_sub_cancel _ _)
  exact ⟨hPi, referencePlanar_historyProduct_pair_sub_enorm_le_of_majorant
    μ T P w hw ρ C hρ hT hPi (Filter.Eventually.of_forall hcmp)⟩

private theorem bounded_history_integrable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : VectorMeasure X ℂ) [IsFiniteMeasure ν.variation] {η : Measure Y} [IsFiniteMeasure η]
    (E : X × Y → ℂ) (C : ℝ) (hE : Measurable E) (hC : ∀ p, ‖E p‖ ≤ C) :
    ν.Integrable (fun x => ∫ z, E (x,z) ∂η) := by
  apply Integrable.of_bound hE.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (C * η.real Set.univ)
  exact Filter.Eventually.of_forall fun x =>
    norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun z => hC (x,z))

private theorem torusHistory_pinned_integrable
    {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (χ ψ : Fin q → Bool)
    (f g : Fin (r+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (src : Fin q' → Σ i, Fin (g i)) (j : Fin n ⊕ Fin q')
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (hS : S ∈ wickSpanningTrees) (hL₁ : 1 ≤ L) (hF : Measurable F)
    (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B)
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {η : Measure Y} [IsFiniteMeasure η]
    (ν : VectorMeasure X ℂ) [IsFiniteMeasure ν.variation]
    (map : X × Y → ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) (hm : Measurable map) :
    ν.Integrable (fun x => ∫ z, referencePlanar_torusHistoryTest a e u S H L hL M (h-1) 1
      χ ψ f g pick src j F (map (x,z)) ∂η) := by
  let G := referencePlanar_torusHistoryTest a e u S H L hL M (h-1) 1 χ ψ f g pick src j F
  have htest : Measurable G ∧ ∃ C : ℝ, ∀ x, ‖G x‖ ≤ C :=
    referencePlanar_torusHistoryTest_measurable_bounded a e u S H
      L hL M (h-1) 1 χ ψ f g pick src j F hS hL₁ hF B hB
  obtain ⟨ht, C, hCt⟩ := htest
  exact bounded_history_integrable ν (η := η) (fun p : X × Y => G (map p)) C
    (ht.comp hm) (fun p => hCt (map p))

/-- One planar BBF density paired with the signed output test on the
square torus chart. The covariance is the whole-plane shell. -/
@[expose] noncomputable def referencePlanar_planarHistoryTest
    {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (h : ℤ) (χ ψ : Fin q → Bool)
    (f g : Fin (r+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (src : Fin q' → Σ i, Fin (g i)) (j : Fin n ⊕ Fin q')
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (pos : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) : ℂ :=
  let field (k : Fin (q+q+n)) := pos (pick k).1 (.inl (pick k).2)
  let out := Sum.elim (fun i : Fin n => field (Fin.natAdd (q+q) i))
    (fun i => pos (src i).1 (.inr (src i).2))
  let P : Matrix (Fin q) (Fin q) ℂ := fun i l => if χ i = ψ l then
    -shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h (χ i))
      (-(field (Fin.castAdd n (Fin.castAdd q i)) - field (Fin.castAdd n (Fin.natAdd q l)))) else 0
  (referenceUV_liftSign (referenceUV_wrapImages L j out) * F (referenceUV_wrapReanchor L j out)) *
    referenceUV_markedDensity a id id e P u S H

private theorem planarHistoryTest_measurable
    {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (h : ℤ) (χ ψ : Fin q → Bool)
    (f g : Fin (r+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (src : Fin q' → Σ i, Fin (g i)) (j : Fin n ⊕ Fin q')
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (hS : S ∈ wickSpanningTrees) (hF : Measurable F) :
    Measurable (referencePlanar_planarHistoryTest a e u S H L h χ ψ f g pick src j F) := by
  let X := ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ
  let field (x : X) (k : Fin (q+q+n)) := x (pick k).1 (.inl (pick k).2)
  let o (x : X) := Sum.elim (fun i : Fin n => field x (Fin.natAdd (q+q) i))
    (fun i => x (src i).1 (.inr (src i).2))
  let C (x : X) : Matrix (Fin q) (Fin q) ℂ := fun i l => if χ i = ψ l then
    -shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h (χ i))
      (-(field x (Fin.castAdd n (Fin.castAdd q i)) -
        field x (Fin.castAdd n (Fin.natAdd q l)))) else 0
  have hf (k : Fin (q+q+n)) : Continuous (fun x : X => field x k) :=
    (continuous_apply _).comp (continuous_apply _)
  have ho : Measurable o := Measurable.of_eval fun i => by
    cases i with
    | inl i => exact (hf _).measurable
    | inr i => exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hC (i l : Fin q) : Continuous (fun x => C x i l) := by
    by_cases hχ : χ i = ψ l
    · simp only [C, ite_eq_left hχ]
      have hk := Reference.continuous_shellInverseFourierInterpolation
        (referenceDensityShellProfilePropagator_contDiff h (χ i)).continuous
        (referenceDensityShellProfilePropagator_hasCompactSupport h (χ i))
      exact hk.neg.comp (((hf _).sub (hf _)).neg)
    · simp only [C, ite_eq_right hχ]
      exact continuous_const
  exact (((measurable_of_countable referenceUV_liftSign).comp
    ((referenceUV_wrapImages_measurable L j).comp ho)).mul
    (hF.comp ((referenceUV_wrapReanchor_measurable L j).comp ho))).mul
    (referenceUV_markedDensity_continuous a e u C hC S hS H).measurable

private theorem planarHistory_pinned_measurable
    {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (h : ℤ) (χ ψ : Fin q → Bool)
    (f g : Fin (r+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (src : Fin q' → Σ i, Fin (g i)) (j : Fin n ⊕ Fin q')
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (hS : S ∈ wickSpanningTrees) (hF : Measurable F)
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (η : Measure Y) [SFinite η]
    (map : X × Y → ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) (hm : Measurable map) :
    Measurable (fun x => ∫ z, referencePlanar_planarHistoryTest a e u S H L h
      χ ψ f g pick src j F (map (x,z)) ∂η) := by
  exact ((planarHistoryTest_measurable a e u S H L h χ ψ f g pick src j F hS hF).comp
    hm).stronglyMeasurable.integral_prod_right'.measurable

/-- At a fixed finite side, the torus Steiner weight is bounded
uniformly over all lifted configurations of the given slot set. -/
theorem referencePlanar_torusSteinerWeight_bounded {I : Type*} [Fintype I] [Nonempty I]
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : I → ℝ × ℝ, referenceUV_torusSteinerWeight L κ x ≤ ENNReal.ofReal B := by
  classical
  let W := referenceUV_steinerTupleWeight (I := I) (G := ReferenceUVSquareTorus L) κ
  have hCpt : IsCompact (Set.univ : Set (I → ReferenceUVSquareTorus L)) := isCompact_univ
  have hW : Continuous W := referenceUV_steinerTupleWeight_continuous κ
  obtain ⟨C, hC⟩ := hCpt.bddAbove_image hW.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ENNReal.ofReal_le_ofReal ?_⟩
  exact (hC (show W (fun i => referenceUV_toSquareTorus L (x i)) ∈ W '' Set.univ from
    ⟨_, Set.mem_univ _, rfl⟩)).trans (le_max_left _ _)

/-- Integrated over a common family of incoming coefficients.
The three error terms are retained, with the winding charge absorbed
by the incoming exponent. The conclusion also gives integrability of
both readouts against the actual coefficient product. -/
theorem referencePlanar_integratedShellHistory_mass_le_of_scaledWeight
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ κ₀ : ℝ,
      0 < C₁ ∧ 0 < B₁ ∧ 0 < c₁ ∧ 0 < B ∧
      0 < C₂ ∧ 0 < K₂ ∧ 0 < B₂ ∧ 0 < c₂ ∧ 0 < C₃ ∧ 0 < B₃ ∧ 0 < c₃ ∧ 0 < κ₀ ∧
    ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) [Fact (0 < (2 : ℝ)^h * L)],
      1 ≤ L → h ≤ M → cstar ≤ L * (2 : ℝ)^h →
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
    ∀ {r q n q' d degree : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (_ha : ∀ v, Even (a.words v).length) (_hn : Even n)
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (χ ψ : Fin q → Bool)
    (f g : Fin (r+1) → ℕ) [∀ i, Nonempty (Fin (f i) ⊕ Fin (g i))]
    (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (_hOwner : ∀ i, a.owner i = (pick i).1)
    (src : Fin q' → Σ i, Fin (g i))
    (j : Fin n ⊕ Fin q') (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ) (_hF : Measurable F)
    (root : Fin (r+1)) (z₀ : ReferenceUVSquareTorus L) (K : ℝ), 0 ≤ K →
    (∀ x, ‖F x‖ₑ ≤ ENNReal.ofReal K *
      referenceUV_torusSteinerWeight ((2 : ℝ)^h * L) κ (fun i => (2 : ℝ)^h • x i)) →
    ∀ (μ : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) ℂ)
      [∀ i, IsFiniteMeasure (μ i).variation],
    let X := ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ
    let s := (2 : ℝ)^h
    let wgt (i : Fin (r+1)) (x : (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) :=
      referencePlanar_steinerWeight (κ+c₂/2) (fun j => s • x j)
    let mass i := ∫⁻ x, wgt i x ∂(μ i).variation
    let S := H.1.val
    let m := q - S.toList.length
    let A := ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖
    let I := {i : Fin (r+1) // i ≠ root}
    let E₁ := ENNReal.ofReal (A * (B*s)^m) *
      (∑ l : I, ∏ i : I, if i = l then
        ENNReal.ofReal (C₁ * (2 : ℝ)^(-h) * Real.exp (-c₁ * √(s * L)))
        else ENNReal.ofReal (B₁ * (2 : ℝ)^(-h)))
    let E₂ := ENNReal.ofReal A *
      (ENNReal.ofReal ((C₂*s)^m * (K₂ * Real.exp (-c₂ * √(s*(L/4))))) *
        ∏ _ : I, ENNReal.ofReal (B₂ * (2 : ℝ)^(-h)))
    let E₃ := ENNReal.ofReal ((B₃*s)^m * A) *
      (∑ l : I, ∏ i : I, if i = l then
        ENNReal.ofReal (C₃ * (2 : ℝ)^(-h) * Real.exp (-c₃ * √(s * (L/2))))
        else ENNReal.ofReal (C₃ * (2 : ℝ)^(-h)))
    let liftT (z : I → ReferenceUVSquareTorus L) (i : Fin (r+1)) :=
      referenceUV_squareCellLift L (if hi : i ≠ root then z ⟨i, hi⟩ else z₀)
    let liftP (z : I → ℝ × ℝ) (i : Fin (r+1)) :=
      if hi : i ≠ root then z ⟨i, hi⟩ else referenceUV_squareCellLift L z₀
    let shifted (pos : X) (z : Fin (r+1) → ℝ × ℝ) : X :=
      fun i j => pos i j + z i
    let testT := referencePlanar_torusHistoryTest a e u S H.2.val L hL M (h-1) 1 χ ψ f g pick src j F
    let testP := referencePlanar_planarHistoryTest a e u S H.2.val L h χ ψ f g pick src j F
    let T (pos : X) := ∫ z, testT (shifted pos (liftT z)) ∂Measure.pi (fun _ : I =>
      (volume : Measure (ReferenceUVSquareTorus L)))
    let P (pos : X) := ∫ z, testP (shifted pos (liftP z)) ∂Measure.pi (fun _ : I =>
      (volume : Measure (ℝ × ℝ)))
    let ν := referenceUV_coefficientProduct μ
    let mul := ContinuousLinearMap.mul ℝ ℂ
    (∀ i, mass i < ⊤) → m ≤ degree →
    ν.Integrable T ∧ ν.Integrable P ∧
      ENNReal.ofReal ((4 / 5 : ℝ)^degree) *
      ‖(∫ᵛ x, T x ∂[mul; ν]) - ∫ᵛ x, P x ∂[mul; ν]‖ₑ ≤
        ENNReal.ofReal K * (E₁ + E₂ + E₃) * ∏ i, mass i := by
  classical
  obtain ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, C₃, B₃, c₃, κ₀,
    hC₁, hB₁, hc₁, hB, hC₂, hK₂, hB₂, hc₂, hC₃, hB₃, hc₃, hκ₀, hMass⟩ :=
    referencePlanar_testedShellHistory_mass_le_of_scaledWeight cstar hcstar
  refine ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, C₃, B₃, c₃, κ₀,
    hC₁, hB₁, hc₁, hB, hC₂, hK₂, hB₂, hc₂, hC₃, hB₃, hc₃, hκ₀, ?_⟩
  intro L _ hL M h _ hL₁ hM hstop κ hκ hκ₀ r q n q' d degree a ha hn e u H χ ψ
    f g _ pick hOwner src j F hF root z₀ K hK hWeighted μ _
  intro X s wgt mass S m A I E₁ E₂ E₃ liftT liftP shifted testT testP T P ν mul hmass hm
  have hliftT : Measurable liftT := Measurable.of_eval fun i => by
    by_cases hi : i ≠ root
    · exact (referenceUV_squareCellLift_measurable L).comp (by
        simpa only [dite_eq_left hi] using (measurable_pi_apply (⟨i, hi⟩ : I)))
    · exact (referenceUV_squareCellLift_measurable L).comp (by
        simp only [dite_eq_right hi]
        exact measurable_const)
  have hliftP : Measurable liftP := Measurable.of_eval fun i => by
    by_cases hi : i ≠ root
    · simpa only [liftP, dite_eq_left hi] using (measurable_pi_apply (⟨i, hi⟩ : I))
    · simp only [liftP, dite_eq_right hi]
      exact measurable_const
  have hshift {Y : Type} [MeasurableSpace Y] (Z : Y → Fin (r+1) → ℝ × ℝ) (hZ : Measurable Z) :
      Measurable (fun p : X × Y => shifted p.1 (Z p.2)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => by
      change Measurable (fun p : X × Y => p.1 i j + Z p.2 i)
      have h₁ : Measurable (fun p : X × Y => p.1 i j) := by
        have hi : Measurable (fun x : X => x i) := measurable_pi_apply i
        have hj : Measurable (fun x : (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ => x j) :=
          measurable_pi_apply j
        exact (hj.comp hi).comp measurable_fst
      have h₂ : Measurable (fun p : X × Y => Z p.2 i) :=
        ((measurable_pi_apply i).comp hZ).comp measurable_snd
      exact h₁.add h₂
  have : IsFiniteMeasure ν.variation := referenceUV_coefficientProduct_finite _
  have : Nonempty (Fin n ⊕ Fin q') := ⟨j⟩
  obtain ⟨C₀, hC₀, hbound⟩ := referencePlanar_torusSteinerWeight_bounded
    (I := Fin n ⊕ Fin q') ((2 : ℝ)^h * L) κ
  have hFBound (x : (Fin n ⊕ Fin q') → ℝ × ℝ) : ‖F x‖ ≤ K*C₀ := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hC₀)).mp
    rw [ofReal_norm, ENNReal.ofReal_mul hK]
    exact (hWeighted x).trans (mul_le_mul' le_rfl (hbound _))
  have hTi : ν.Integrable T := by
    change ν.Integrable (fun pos => ∫ z, testT (shifted pos (liftT z))
      ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus L))))
    exact torusHistory_pinned_integrable a e u S H.2.val L hL M h χ ψ f g pick src j F
      H.1.property hL₁ hF (K*C₀) hFBound
      (η := Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus L))))
      ν (fun p : X × (I → ReferenceUVSquareTorus L) => shifted p.1 (liftT p.2))
      (hshift (Y := I → ReferenceUVSquareTorus L) liftT hliftT)
  have hPm : Measurable P := by
    change Measurable (fun pos => ∫ z, testP (shifted pos (liftP z))
      ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ))))
    exact planarHistory_pinned_measurable a e u S H.2.val L h χ ψ f g pick src j F
      H.1.property hF (Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ))))
      (fun p : X × (I → ℝ × ℝ) => shifted p.1 (liftP p.2))
      (hshift (Y := I → ℝ × ℝ) liftP hliftP)
  have hwgt (i : Fin (r+1)) : Measurable (wgt i) :=
    (referencePlanar_steinerWeight_measurable _).comp
      (Measurable.of_eval fun j => by
        have hj : Measurable (fun x : (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ => x j) :=
          measurable_pi_apply j
        exact hj.const_smul s)
  let ρ := ENNReal.ofReal ((4 / 5 : ℝ)^degree)
  have hρ : ρ ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hE₁ : E₁ < ⊤ := by
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    apply ENNReal.sum_lt_top.mpr
    intro l _
    exact ENNReal.prod_lt_top fun i _ => by split_ifs <;> exact ENNReal.ofReal_lt_top
  have hE₂ : E₂ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top))
  have hE₃ : E₃ < ⊤ := by
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    apply ENNReal.sum_lt_top.mpr
    intro l _
    exact ENNReal.prod_lt_top fun i _ => by split_ifs <;> exact ENNReal.ofReal_lt_top
  have hE : ENNReal.ofReal K * (E₁ + E₂ + E₃) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨hE₁, hE₂⟩, hE₃⟩)
  refine ⟨hTi, integrate_history_error μ T P hPm wgt hwgt hmass ρ _
    hρ ENNReal.ofReal_ne_top hE.ne hTi ?_⟩
  intro pos
  let W (k : ℝ) (i : Fin (r+1)) := referenceUV_steinerWeight k
    (Finset.univ.image fun j => s • pos i j)
  let field (k : Fin (q+q+n)) := pos (pick k).1 (.inl (pick k).2)
  let blocks := ∑ x, √(s * Metric.diam (Set.range (fun i => field ((a.words x).get i))))
  let Q := ∏ i, W κ i
  let R := Real.exp (c₂*blocks)
  have hW (k : ℝ) (i : Fin (r+1)) : 0 ≤ W k i := by dsimp [W, referenceUV_steinerWeight]; positivity
  have hQ : 0 ≤ Q := Finset.prod_nonneg fun i _ => hW _ _
  have hQR : ENNReal.ofReal Q * ENNReal.ofReal R ≤ ∏ i, wgt i (pos i) := by
    rw [← ENNReal.ofReal_mul hQ, mul_comm Q]
    have hr := referencePlanar_placedHistory_blockReserve_le a f g pick hOwner pos s κ c₂
      (by dsimp [s]; positivity) hc₂.le
    exact (ENNReal.ofReal_le_ofReal hr).trans_eq
      (ENNReal.ofReal_prod_of_nonneg fun i _ => hW (κ+c₂/2) i)
  have hQ' : ENNReal.ofReal Q ≤ ∏ i, wgt i (pos i) := by
    apply le_trans _ hQR
    apply le_mul_of_one_le_right'
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact Real.one_le_exp (mul_nonneg hc₂.le (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
  have hpt := hMass L hL M h hL₁ hM hstop κ hκ hκ₀ a ha hn e u H χ ψ f g pick hOwner
    src pos j F hF root z₀ K hK hWeighted hm
  have hdiff : ρ * ‖T pos - P pos‖ₑ ≤
      ENNReal.ofReal K * (E₁ * ENNReal.ofReal Q +
        E₂ * (ENNReal.ofReal Q * ENNReal.ofReal R) + E₃ * ENNReal.ofReal Q) := by
    have hout (z : Fin (r+1) → ℝ × ℝ) :
        (fun i => Sum.elim (fun i : Fin n => field (Fin.natAdd (q+q) i))
          (fun i : Fin q' => pos (src i).1 (.inr (src i).2)) i +
          z (Sum.elim (fun i : Fin n => (pick (Fin.natAdd (q+q) i)).1)
            (fun i : Fin q' => (src i).1) i)) =
        Sum.elim (fun i : Fin n => field (Fin.natAdd (q+q) i) + z (pick (Fin.natAdd (q+q) i)).1)
          (fun i : Fin q' => pos (src i).1 (.inr (src i).2) + z (src i).1) := by
      funext i
      cases i <;> rfl
    dsimp only at hpt
    simp only [GaussianOccurrenceFamily.blackVertex, GaussianOccurrenceFamily.whiteVertex,
      hOwner] at hpt
    simp only [field] at hout
    refine (le_of_eq_of_le ?_ hpt).trans_eq ?_
    · simp only [ρ, T, P, testT, testP, referencePlanar_torusHistoryTest,
        referencePlanar_planarHistoryTest, shifted]
      simp_rw [← hout]
      rfl
    · let U₂ := (C₂*s)^m
      let V₂ := K₂ * Real.exp (-c₂ * √(s*(L/4)))
      let U₃ := (B₃*s)^m
      let D₂ := U₂ * V₂
      let J₂ := ∏ _ : I, ENNReal.ofReal (B₂ * (2 : ℝ)^(-h))
      let D₃ := U₃ * A
      let J₃ := ∑ l : I, ∏ i : I, if i = l then
        ENNReal.ofReal (C₃ * (2 : ℝ)^(-h) * Real.exp (-c₃ * √(s * (L/2))))
        else ENNReal.ofReal (C₃ * (2 : ℝ)^(-h))
      change ENNReal.ofReal (K * Q) * (E₁ +
        ENNReal.ofReal A * (ENNReal.ofReal (U₂ * (V₂ * R)) * J₂)) +
        ENNReal.ofReal (((K * Q) * U₃) * A) * J₃ = _
      rw [← mul_assoc U₂ V₂ R, mul_assoc (K * Q) U₃ A]
      change ENNReal.ofReal (K * Q) * (E₁ +
        ENNReal.ofReal A * (ENNReal.ofReal (D₂ * R) * J₂)) +
        ENNReal.ofReal ((K * Q) * D₃) * J₃ = _
      have hD₂ : 0 ≤ D₂ := by dsimp [D₂, U₂, V₂, s]; positivity
      rw [show E₂ = ENNReal.ofReal A * (ENNReal.ofReal D₂ * J₂) by rfl,
        show E₃ = ENNReal.ofReal D₃ * J₃ by rfl]
      simp only [ENNReal.ofReal_mul (mul_nonneg hK hQ), ENNReal.ofReal_mul hK,
        ENNReal.ofReal_mul hD₂]
      ring
  refine hdiff.trans ?_
  change ENNReal.ofReal K * (E₁ * ENNReal.ofReal Q +
    E₂ * (ENNReal.ofReal Q * ENNReal.ofReal R) + E₃ * ENNReal.ofReal Q) ≤ _
  rw [mul_assoc (ENNReal.ofReal K), add_mul (E₁+E₂) E₃, add_mul E₁ E₂]
  exact mul_le_mul' le_rfl (add_le_add (add_le_add
    (mul_le_mul' le_rfl hQ') (mul_le_mul' le_rfl hQR)) (mul_le_mul' le_rfl hQ'))

end TiltedIsing.Impl.RG
