-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
public import TiltedIsing.Impl.Reference.PositionPlaneOneVertex
import TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSubsetEngineering
public import TiltedIsing.Impl.RG.SelectedPlaneSeedAndStep
import TiltedIsing.Impl.RG.SelectedFiniteWindowAtomicCarry
import all TiltedIsing.Impl.Reference.C3QuarticOccupiedUnaryBudget
import TiltedIsing.Impl.Reference.PositionTorusUnaryReadout
import all TiltedIsing.Impl.Reference.PositionTorusDiracTrim

/-! # Signed one-vertex carry at the auxiliary torus -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

private theorem pinnedHistoryPushforward_probability_fst
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (m : Measure Y) [IsProbabilityMeasure m] (d : X → ℂ) (hd : Measurable d)
    (hInt : μ.Integrable d) (k : X → Z) (hk : Measurable k) :
    pinnedHistoryPushforward μ m (d ∘ Prod.fst) (k ∘ Prod.fst) =
      (μ.withDensity d (ContinuousLinearMap.mul ℝ ℂ)).map k := by
  have hI : Integrable (d ∘ Prod.fst) (μ.variation.prod m) := hInt.comp_fst m
  have hs := pinnedHistoryPushforward_spec μ m _ (hd.comp measurable_fst) hI _
    (hk.comp measurable_fst)
  let : IsFiniteMeasure (pinnedHistoryPushforward μ m (d ∘ Prod.fst) (k ∘ Prod.fst)).variation := hs.1
  ext s hS : 1
  have ht := hs.2.2 (s.indicator (fun _ => (1 : ℂ))) (measurable_const.indicator hS)
    1 (fun z => by by_cases h : z ∈ s <;> simp [h])
  rw [VectorMeasure.integral_indicator_const _ hS] at ht
  simp only [Function.comp_apply, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
    one_smul, ContinuousLinearMap.mul_apply', one_mul] at ht
  simp only [VectorMeasure.map_apply _ hk hS, VectorMeasure.withDensity_apply hInt]
  rw [ht, ← VectorMeasure.integral_indicator (hk hS)]
  congr 1
  funext x
  by_cases h : k x ∈ s <;> simp [h, show x ∈ k ⁻¹' s ↔ k x ∈ s from Iff.rfl]

private theorem oneVertexTorus_uncontractedHistory_eq
    {t : ℕ} {f src : Fin 1 → ℕ} {m : ℕ}
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin 1) (0+0+t))
    (pick : Fin 0 ⊕ (Fin 0 ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (keep : Fin m → Σ i, Fin (src i))
    (p : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let T := packet7InitialRadius D / 2 * L
    let output (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) : (Fin t ⊕ Fin m) → ℝ × ℝ :=
      Sum.elim (fun l => y (pick (.inr (.inr l))).1 (.inl (pick (.inr (.inr l))).2))
        (fun l => y (keep l).1 (.inr (keep l).2))
    nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D z j L) A pick H 0
      Fin.elim0 Fin.elim0 dirs keep p U 1 =
      ((referenceUV_coefficientProduct U).withDensity
        (fun y => referenceUV_liftSign (referenceUV_wrapImages T p (output y)) * A.wickSign)
        (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_wrapReanchor T p ∘ output) := by
  intro T output
  let μ := referenceUV_coefficientProduct U
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  let d y := referenceUV_liftSign (referenceUV_wrapImages T p (output y)) * A.wickSign
  let w := referenceUV_wrapReanchor T p ∘ output
  have hOut : Measurable output := by
    refine Measurable.of_eval fun k => ?_
    cases k <;> exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hd : Measurable d :=
    ((measurable_of_countable referenceUV_liftSign).comp
      ((referenceUV_wrapImages_measurable T p).comp hOut)).mul_const _
  have hi : μ.Integrable d := by
    apply Integrable.of_bound hd.aestronglyMeasurable ‖A.wickSign‖
    refine Filter.Eventually.of_forall fun y => ?_
    change ‖referenceUV_liftSign (referenceUV_wrapImages T p (output y)) * A.wickSign‖ ≤ _
    rw [norm_mul]
    rcases referenceUV_wrapSign_one_or_neg_one (referenceUV_wrapImages T p (output y)) with h | h <;> simp [h]
  have hw : Measurable w := (referenceUV_wrapReanchor_measurable T p).comp hOut
  let n := H.1.val.toList.length
  let : IsEmpty (Fin n) := Fin.isEmpty_iff.mpr (nativePositionOneVertex_history_length H)
  let m₀ := (selectedTorusGeometryAtRatio D z j L).translations n
  let : IsProbabilityMeasure m₀ := ⟨Measure.pi_empty_univ _⟩
  unfold nativePositionPlacedHistoryRow nativePositionConnectedHistoryRow
  have hDensity (C : Matrix (Fin 0) (Fin 0) ℂ) :
      nativePositionHistoryDensity A C H.1.val H.2.val = A.wickSign :=
    nativePositionOneVertex_emptyHistory_density A C H
  simp only [nativePositionOneVertex_historyPlacement, hDensity, one_mul]
  exact pinnedHistoryPushforward_probability_fst μ m₀ d hd hi w hw

/-- The uncontracted torus cut has exactly the empty-tree Wick sign and
the output image character. All field and source slots use the original
incoming signed measure. -/
theorem NativePositionRetainedSubset.coefficient_torus_oneVertex_of_pairs_eq_zero
    {f src : Fin 1 → ℕ} {m : ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset (r := 0) f β) (hK : K.pairs = 0)
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (keep : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let T := packet7InitialRadius D / 2 * L
    let p : Fin K.degree ⊕ Fin m := .inl ⟨0,K.degree_pos⟩
    let output (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) : (Fin K.degree ⊕ Fin m) → ℝ × ℝ :=
      Sum.elim (fun l => y (K.pick (.inr (.inr l))).1 (.inl (K.pick (.inr (.inr l))).2))
        (fun l => y (keep l).1 (.inr (keep l).2))
    K.coefficient (selectedTorusGeometryAtRatio D z j L) 0 dirs keep U (fun _ => 1) 1 =
      ((referenceUV_coefficientProduct U).withDensity
        (fun y => referenceUV_liftSign (referenceUV_wrapImages T p (output y)) * K.occurrences.wickSign)
        (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_wrapReanchor T p ∘ output) := by
  classical
  intro T p output
  let F : VectorMeasure ((Fin K.degree ⊕ Fin m) → ℝ × ℝ) ℂ :=
    ((referenceUV_coefficientProduct U).withDensity
      (fun y => referenceUV_liftSign (referenceUV_wrapImages T p (output y)) * K.occurrences.wickSign)
      (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_wrapReanchor T p ∘ output)
  have hEach {q : ℕ} (hq : q = 0)
      (A : GaussianOccurrenceFamily (Fin 1) (q+q+K.degree))
      (pick : Fin q ⊕ (Fin q ⊕ Fin K.degree) ≃ Σ i, Fin (f i))
      (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (χ ψ : Fin q → Bool) :
      let out (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :=
        Sum.elim (fun l : Fin K.degree => y (pick (.inr (.inr l))).1 (.inl (pick (.inr (.inr l))).2))
          (fun l => y (keep l).1 (.inr (keep l).2))
      nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D z j L) A pick H 0 χ ψ dirs keep p U 1 =
        ((referenceUV_coefficientProduct U).withDensity
          (fun y => referenceUV_liftSign (referenceUV_wrapImages T p (out y)) * A.wickSign)
          (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_wrapReanchor T p ∘ out) := by
    subst q
    have hχ : χ = Fin.elim0 := funext fun l => l.elim0
    have hψ : ψ = Fin.elim0 := funext fun l => l.elim0
    subst χ
    subst ψ
    exact oneVertexTorus_uncontractedHistory_eq D z j L A pick H dirs keep p U
  have hCard {q : ℕ} (hq : q = 0) (A : GaussianOccurrenceFamily (Fin 1) (q+q+K.degree)) :
      Fintype.card (JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) = 1 := by
    subst q
    exact nativePositionOneVertex_emptyHistory_card _ _
  change _ = F
  unfold NativePositionRetainedSubset.coefficient
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, mul_one, one_mul, one_pow, Finset.prod_const_one]
  rw [Finset.sum_congr rfl (fun H _ => hEach hK K.occurrences K.pick H _ _)]
  rw [Finset.sum_const, Finset.card_univ, hCard hK K.occurrences, one_nsmul]

/-- An uncontracted cut of an incoming contact remains a contact on the
same ordered slots and retains its Wick permutation sign. -/
theorem NativePositionRetainedSubset.coefficient_torus_oneVertex_dirac
    {f src : Fin 1 → ℕ} {m : ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset (r := 0) f β) (hK : K.pairs = 0)
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (keep : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (v : ℂ) (hU : U 0 = VectorMeasure.dirac 0 v) :
    K.coefficient (selectedTorusGeometryAtRatio D z j L) 0 dirs keep U (fun _ => 1) 1 =
      VectorMeasure.dirac 0 (K.occurrences.wickSign * v) := by
  let Y := ∀ i : Fin 1, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let μ := referenceUV_coefficientProduct U
  let e : Y ≃ᵐ ((Fin (f 0) ⊕ Fin (src 0)) → ℝ × ℝ) := MeasurableEquiv.piUnique _
  have he : (e : Y → _) = fun y => y 0 := rfl
  have hμmap : μ.map e = VectorMeasure.dirac 0 v := by
    rw [he, nativePositionOneVertex_coefficientProduct_map_eval U, hU]
  have hμ : μ = VectorMeasure.dirac 0 v := by
    ext S hS
    have ht := congrArg (fun A => A (e '' S)) hμmap
    rw [VectorMeasure.map_apply μ e.measurable (e.measurableSet_image.mpr hS),
      Set.preimage_image_eq S e.injective] at ht
    have h0 : e (0 : Y) = 0 := rfl
    by_cases hs : (0 : Y) ∈ S
    · rw [VectorMeasure.dirac_apply_of_mem hS hs]
      rw [VectorMeasure.dirac_apply_of_mem (e.measurableSet_image.mpr hS) ⟨0,hs,h0⟩] at ht
      exact ht
    · rw [VectorMeasure.dirac_apply_of_notMem hs]
      have hn : (0 : (Fin (f 0) ⊕ Fin (src 0)) → ℝ × ℝ) ∉ e '' S := by
        rintro ⟨y,hy,hy0⟩
        exact hs ((e.injective (hy0.trans h0.symm)) ▸ hy)
      rwa [VectorMeasure.dirac_apply_of_notMem hn] at ht
  rw [K.coefficient_torus_oneVertex_of_pairs_eq_zero hK D z j L dirs keep U]
  let T := packet7InitialRadius D / 2 * L
  let p : Fin K.degree ⊕ Fin m := .inl ⟨0,K.degree_pos⟩
  let output (y : Y) : (Fin K.degree ⊕ Fin m) → ℝ × ℝ :=
    Sum.elim (fun l => y (K.pick (.inr (.inr l))).1 (.inl (K.pick (.inr (.inr l))).2))
      (fun l => y (keep l).1 (.inr (keep l).2))
  let d (y : Y) := referenceUV_liftSign (referenceUV_wrapImages T p (output y)) * K.occurrences.wickSign
  let w := referenceUV_wrapReanchor T p ∘ output
  change (μ.withDensity d (ContinuousLinearMap.mul ℝ ℂ)).map w = _
  rw [hμ]
  have hOut : Measurable output := by
    refine Measurable.of_eval fun k => ?_
    cases k <;> exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hd : Measurable d :=
    ((measurable_of_countable referenceUV_liftSign).comp
      ((referenceUV_wrapImages_measurable T p).comp hOut)).mul_const _
  have hw : Measurable w := (referenceUV_wrapReanchor_measurable T p).comp hOut
  have hOut0 : output 0 = 0 := by funext i; cases i <;> rfl
  have hw0 : w 0 = 0 := by
    unfold w
    rw [Function.comp_apply, hOut0, referenceUV_wrapReanchor_zero]
  have hd0 : d 0 = K.occurrences.wickSign := by
    unfold d
    rw [hOut0]
    have h : referenceUV_wrapImages T p 0 = fun _ => ((0 : ℤ), (0 : ℤ)) := by
      funext i
      simp only [referenceUV_wrapImages, referenceUV_wrapReanchor_zero, Pi.zero_apply, sub_self]
      exact liftImageIndex_zero T
    rw [h, liftSign_const_zero, one_mul]
  have hi : (VectorMeasure.dirac (0 : Y) v).Integrable d := by
    apply Integrable.of_bound hd.aestronglyMeasurable ‖K.occurrences.wickSign‖
    refine Filter.Eventually.of_forall fun y => ?_
    change ‖referenceUV_liftSign (referenceUV_wrapImages T p (output y)) * K.occurrences.wickSign‖ ≤ _
    rw [norm_mul]
    rcases referenceUV_wrapSign_one_or_neg_one (referenceUV_wrapImages T p (output y)) with h | h <;> simp [h]
  ext S hS : 1
  rw [VectorMeasure.map_apply _ hw hS, VectorMeasure.withDensity_apply hi,
    ← VectorMeasure.integral_indicator (hw hS), VectorMeasure.integral_dirac]
  by_cases hs : (0 : (Fin K.degree ⊕ Fin m) → ℝ × ℝ) ∈ S
  · rw [VectorMeasure.dirac_apply_of_mem hS hs, Set.indicator_of_mem (show (0 : Y) ∈ w ⁻¹' S by
      change w 0 ∈ S; simpa only [hw0] using hs), hd0]
    rfl
  · rw [VectorMeasure.dirac_apply_of_notMem hs, Set.indicator_of_notMem (show (0 : Y) ∉ w ⁻¹' S by
      change w 0 ∉ S; simpa only [hw0] using hs)]
    simp

end TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The untrimmed uncontracted cut preserves the incoming engineering
budget at a singleton allocation, with no contraction cost. -/
theorem selectedFiniteWindowUncontractedCut_mass_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ)
      (L : ℝ) (hL : 0 < L) (κ a : ℝ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T := packet7InitialRadius D / 2 * L
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      0 ≤ κ → κ ≤ κ₀ → ‖z‖ ≤ 1/2 → 1 ≤ R*L → 0 ≤ a →
      ∀ {m : ℕ} {f src : Fin 1 → ℕ} {β : ∀ k, Fin (f k) → Bool × Bool}
        (K : NativePositionRetainedSubset (r := 0) f β), K.pairs = 0 →
        ∀ (dirs : ∀ k, Fin (f k) → List (Fin 2)),
          (∀ k l, (dirs k l).length ≤ 2) →
          (∀ k, 0 < f k) → src 0 = m →
          ∀ (keep : Fin m → Σ k, Fin (src k)) (U : ∀ k, VM (f k) (src k)),
          (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U 0).variation) < ⊤ →
          nativeJetMass T κ a R R (K.directions dirs)
            (K.coefficient (selectedTorusGeometryAtRatio D z j L) 0 dirs keep U (fun _ => 1) 1) ≤
            nativeJetMass T κ a R R (dirs 0) (U 0) := by
  obtain ⟨C,Γ,κ₀,_,_,hκ₀,H⟩ := selectedFiniteWindowSubset_engineeringMass_of_inputMass_atRatio P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i z j L hL κ a D R T hκ hcap hz hside ha m f src β K hK dirs hd hf hsrc keep U hU
  have hR : 0 < R := by dsimp only [R]; positivity
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  let ν := K.coefficient (selectedTorusGeometryAtRatio D z j L) 0 dirs keep U (fun _ => 1) 1
  have hfK : K.degree = f 0 := by
    rw [K.degree_eq, Fin.sum_univ_one, K.slots_eq_univ_of_pairs_eq_zero hK, Finset.card_univ, Fintype.card_fin]
  have hOrder : ordinaryJetOrder (K.directions dirs) = ordinaryJetOrder (dirs 0) := by
    letI : IsEmpty (Fin K.pairs) := Fin.isEmpty_iff.mpr hK
    have h := K.pick.sum_comp (fun k : Σ k : Fin 1, Fin (f k) => (dirs k.1 k.2).length)
    simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
      Fintype.sum_sigma, Fin.sum_univ_one] at h
    exact h
  have hTree : (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun k : Fin 1 => f k - (K.slots k).card)) : ℝ≥0∞) ≤ 1 := by
    exact_mod_cast assignedWickTrees_one_card_le (fun k : Fin 1 => f k - (K.slots k).card)
  have hh := (H i z κ j L hL hκ hcap hz hside K 0 dirs hd keep U 1 a ha hf
    (fun k => by rw [Fin.eq_zero k]; exact hU)).2
  rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.prod_univ_one] at hh
  simp only [hK, hfK, hOrder, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    enorm_one, Nat.mul_zero, pow_zero, div_one, Nat.sub_zero, mul_one] at hh
  let M := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U 0).variation
  let W := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂ν.variation
  let S := ENNReal.ofReal (R^m / R^2)
  let E := ENNReal.ofReal ((a * Real.sqrt R)^(f 0) * R^(ordinaryJetOrder (dirs 0)))
  have hBound : E * W ≤ M * E := by
    refine hh.trans ?_
    change M * (ENNReal.ofReal ((Real.sqrt R)^(f 0) * R^(ordinaryJetOrder (dirs 0))) *
      (_ * ENNReal.ofReal (a^(f 0)))) ≤ _
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hTree le_rfl))).trans_eq ?_
    rw [one_mul, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold E
    congr 1
    rw [mul_pow]
    ring
  have hScale : S * E = ENNReal.ofReal
      (a^(f 0) * (Real.sqrt R)^(f 0) * R^(ordinaryJetOrder (dirs 0) + m) / R^2) := by
    unfold S E
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, pow_add]
    ring
  calc
    _ = S * (E * W) := by
      change ENNReal.ofReal (a^K.degree * (Real.sqrt R)^K.degree *
        R^(ordinaryJetOrder (K.directions dirs) + m) / R^2) * W = _
      rw [← mul_assoc, hScale, hOrder, hfK]
    _ ≤ S * (M * E) := mul_le_mul' le_rfl hBound
    _ = _ := by
      change _ = ENNReal.ofReal (a^(f 0) * (Real.sqrt R)^(f 0) *
        R^(ordinaryJetOrder (dirs 0) + src 0) / R^2) * M
      rw [mul_comm M E, ← mul_assoc, hScale, hsrc]

/-- The exact uncontracted cut contributes a contracting Taylor remainder
once every relevant incoming singleton row is a contact atom. Restored
contacts are priced separately in the prepared step. -/
theorem selectedFiniteWindowUncontractedCut_trimMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L) (N : ℕ) (κ ρ : ℝ),
      let D := packet7C3SelectedChart P i
      let w : Window := ⟨D,L,hL,N⟩
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let T := packet7InitialRadius D / 2 * L
      let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) hL
      letI : Fact (0 < T) := ⟨hT⟩
      letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
      letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
      let ζ := 1 + zAt w g (j+1)
      0 ≤ κ → κ ≤ κ₀ → ‖zAt w g j‖ ≤ 1/2 → 1 ≤ R*L → 0 ≤ ρ →
      1 < R*T → ‖ζ⁻¹‖ ≤ 201/200 →
      ∀ {m : ℕ}, ∀ hm : m ≤ 2, ∀ {f src : Fin 1 → ℕ} {β : ∀ k, Fin (f k) → Bool × Bool}
        (K : NativePositionRetainedSubset (r := 0) f β), K.pairs = 0 →
        ∀ (dirs : ∀ k, Fin (f k) → List (Fin 2)),
          (∀ k l, (dirs k l).length ≤ 2) → (∀ k, 0 < f k) → src 0 = m →
          ∀ (keep : Fin m → Σ k, Fin (src k)) (U : ∀ k, VM (f k) (src k))
          [∀ k, IsFiniteMeasure (U k).variation],
          (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U 0).variation) < ⊤ →
          (¬ 3 ≤ f 0/2 + (ordinaryJetOrder (dirs 0) + m) →
            ∃ v, U 0 = VectorMeasure.dirac 0 v) →
          let d := K.directions dirs
          let trim := nativePositionTrimOfPositiveAtMostTwo d K.degree_even K.degree_pos hm
          let ν := K.coefficient (selectedTorusGeometryAtRatio D (zAt w g j) j L)
            0 dirs keep U (fun _ => 1) 1
          (∑' l : trim.Branch, nativeJetMass T κ ρ (R/2) (R/2) (trim.directions l)
            (ζ⁻¹^(K.degree/2) • trim.measure (nativePositionTrimGeometryT T R hR) ν l)) ≤
            (51/100 : ℝ≥0∞) * nativeJetMass T κ ρ R R (dirs 0) (U 0) := by
  obtain ⟨κ₀,hκ₀,H⟩ := selectedFiniteWindowUncontractedCut_mass_le_atRatio P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j L hL N κ ρ D w R hR T hT ζ hκ hcap hz hside hρ hRT hζ
    m hm f src β K hK dirs hd hf hsrc keep U _ hU hAtom d trim ν
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  have hν : nativeJetMass T κ ρ R R d ν ≤ nativeJetMass T κ ρ R R (dirs 0) (U 0) :=
    H i (zAt w g j) j L hL κ ρ hκ hcap hz hside hρ K hK dirs hd hf hsrc keep U hU
  have hAtomν (h : ¬ 3 ≤ K.degree/2 + (ordinaryJetOrder d + m)) :
      ∃ v, ν = VectorMeasure.dirac 0 v := by
    have hfK : K.degree = f 0 := by
      rw [K.degree_eq, Fin.sum_univ_one, K.slots_eq_univ_of_pairs_eq_zero hK, Finset.card_univ, Fintype.card_fin]
    have hOrder : ordinaryJetOrder d = ordinaryJetOrder (dirs 0) := by
      let : IsEmpty (Fin K.pairs) := Fin.isEmpty_iff.mpr hK
      have hh := K.pick.sum_comp (fun k : Σ k : Fin 1, Fin (f k) => (dirs k.1 k.2).length)
      simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
        Fintype.sum_sigma, Fin.sum_univ_one] at hh
      exact hh
    obtain ⟨v,hv⟩ := hAtom (by simpa only [hfK,hOrder] using h)
    exact ⟨_, K.coefficient_torus_oneVertex_dirac hK D (zAt w g j) j L dirs keep U v hv⟩
  have hCarry := selectedFiniteWindowLocalizedCarry_mass_le_of_atomicContacts w g κ ρ j hκ hρ
    (fun _ : Unit => K.degree) hm (fun _ => K.degree_pos) (fun _ => K.degree_even)
    (fun _ => d) (fun _ => ν) (fun _ => hAtomν) hRT hζ
  let price (b : trim.Branch) := nativeJetMass T κ ρ (R/2) (R/2) (trim.directions b)
    (ζ⁻¹^(K.degree/2) • trim.measure (nativePositionTrimGeometryT T R hR) ν b)
  change (∑' l : Σ _ : Unit, trim.Branch, price l.2) ≤
    (51/100 : ℝ≥0∞) * (∑' _ : Unit, nativeJetMass T κ ρ R R d ν) at hCarry
  rw [ENNReal.tsum_sigma', tsum_fintype (fun _ : Unit => nativeJetMass T κ ρ R R d ν),
    Fintype.sum_unique, tsum_fintype (fun _ : Unit => ∑' l, price l), Fintype.sum_unique] at hCarry
  exact hCarry.trans (mul_le_mul' le_rfl hν)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
