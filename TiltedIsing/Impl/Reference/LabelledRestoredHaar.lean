-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledRestoredWord
public import TiltedIsing.Impl.Reference.ContinuumOrientedPlacement
public import TiltedIsing.Impl.RG.JetKernelOneStepParentLines
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledSpanningMass
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedPin
import Mathlib.Tactic

/-! # Haar pinning and central coordinates for labelled shell histories -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem labelledRestoredWordTest_translate
    {r q t d : ℕ} {f : Fin (r+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (anchor : Fin t ⊕ Fin 0)
    (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (v : ℝ × ℝ) :
    let word := nativeOrdinaryLabelledRestoredWordTest D g j L A e u S H pick χ ψ dirs anchor F
    word (fun i l => y i l + v) = word y := by
  intro word
  let T := packet7InitialRadius D / 2 * L
  let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let pos (k : Fin q ⊕ (Fin q ⊕ Fin t)) (y : Y) := y (pick k).1 (.inl (pick k).2)
  let out (y : Y) := Sum.elim (fun i => pos (.inr (.inr i)) y) Fin.elim0
  let C y := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
    (fun i => pos (.inl i) y) (fun i => pos (.inr (.inl i)) y)
    (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
    (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2)
  have hO : out (fun i l => y i l + v) = fun l => out y l + v := by
    funext l
    rcases l with l | l
    · rfl
    · exact Fin.elim0 l
  have hCv : C (fun i l => y i l + v) = C y := by
    ext i l : 1
    simp only [C, pos, nativeOrdinaryLabelledPlacementCovariance, Matrix.of_apply,
      nativeOrdinaryOccurrenceJet_contract_units D g hL j, add_sub_add_right_eq_sub]
  let J z := referenceUV_liftSign (referenceUV_wrapImages T anchor z) *
    F (referenceUV_wrapReanchor T anchor z)
  change J (out (fun i l => y i l + v)) *
    referenceUV_markedDensity A id id e (C (fun i l => y i l + v)) u S H =
    J (out y) * referenceUV_markedDensity A id id e (C y) u S H
  rw [hO, hCv]
  exact congrArg (· * referenceUV_markedDensity A id id e (C y) u S H)
    (projectedWrap_translate T anchor F (out y) v)

private theorem torusProbeKernel_bounded_fixed_band (c L : ℝ) (m : ℝ × ℝ → ℂ) :
    ∃ B : ℝ, ∀ x, ‖torusProbeKernel c L m x‖ ≤ B := by
  refine ⟨‖(((L ^ 2)⁻¹ : ℝ) : ℂ)‖ * ∑ n ∈ irModes c L, ‖m (adaptedMode L n)‖, ?_⟩
  intro x
  unfold torusProbeKernel
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  simp [norm_mul, Complex.norm_exp, Complex.mul_re]

private theorem labelledCovariance_entry_bounded
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    {q : ℕ} (χ ψ : Fin q → Bool) (du dv : Fin q → List (Fin 2)) (i l : Fin q) :
    ∃ K : ℝ, ∀ u v, ‖nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v du dv i l‖ ≤ K := by
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let s := c/2
  let m (p : ℝ × ℝ) := infraredMomentumPower
    ((du i).count 0+(dv l).count 0) ((du i).count 1+(dv l).count 1) p *
      P.shellMultiplier c j (nativeStepRatio D g j) (if χ i then 1 else -1) p
  let a := (-(P.sqrtDisc : ℂ)/(s : ℂ)) *
    (((s : ℂ)⁻¹)^((du i).length+(dv l).length) * (-1 : ℂ)^(du i).length)
  obtain ⟨K, hK⟩ := torusProbeKernel_bounded_fixed_band c L m
  refine ⟨‖a‖ * K, fun u v => ?_⟩
  simp only [nativeOrdinaryLabelledPlacementCovariance, Matrix.of_apply,
    nativeOrdinaryOccurrenceJet_contract_units D g hL j]
  split
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)
  · rw [norm_zero]
    exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hK 0))

private theorem exists_norm_bound_of_matrix_entries {Y : Type*} {q : ℕ}
    (C : Y → Fin q → Fin q → ℂ)
    (hEntry : ∀ i l, ∃ Γ : ℝ, ∀ y : Y, ‖C y i l‖ ≤ Γ)
    (F : (Fin q → Fin q → ℂ) → ℂ) (hF : Continuous F) :
    ∃ B : ℝ, ∀ y, ‖F (C y)‖ ≤ B := by
  choose Γ hΓ using hEntry
  let K : ℝ := ∑ i, ∑ l, max 0 (Γ i l)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin q → Fin q → ℂ) K).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨B, fun y => hB (C y) ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hK : 0 ≤ K := by positivity
  refine (pi_norm_le_iff_of_nonneg hK).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hK).mpr fun l => (hΓ i l y).trans ?_
  calc
    Γ i l ≤ max 0 (Γ i l) := le_max_right _ _
    _ ≤ ∑ k, max 0 (Γ i k) :=
      Finset.single_le_sum (fun k _ => le_max_left _ _) (Finset.mem_univ l)
    _ ≤ K := Finset.single_le_sum
      (f := fun a : Fin q => ∑ k, max 0 (Γ a k)) (fun _ _ => by positivity) (Finset.mem_univ i)

private theorem labelledRestoredWordTest_measurable_bounded
    {r q t d : ℕ} {f : Fin (r+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (anchor : Fin t ⊕ Fin 0)
    (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B) :
    let word := nativeOrdinaryLabelledRestoredWordTest D g j L A e u S H pick χ ψ dirs anchor F
    Measurable word ∧ ∃ M, ∀ y, ‖word y‖ ≤ M := by
  intro word
  let T := packet7InitialRadius D/2*L
  let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let pos (k : Fin q ⊕ (Fin q ⊕ Fin t)) (y : Y) := y (pick k).1 (.inl (pick k).2)
  let out (y : Y) := Sum.elim (fun i => pos (.inr (.inr i)) y) Fin.elim0
  let du (i : Fin q) := dirs (pick (.inl i)).1 (pick (.inl i)).2
  let dv (i : Fin q) := dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2
  let bs (y : Y) (i : Fin q) := pos (.inl i) y
  let ws (y : Y) (i : Fin q) := pos (.inr (.inl i)) y
  let bw (y : Y) := (bs y, ws y)
  let K (p : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) :=
    nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ p.1 p.2 du dv
  let C := K ∘ bw
  let H₀ (C : Fin q → Fin q → ℂ) := referenceUV_markedDensity A id id e (Matrix.of C) u S H
  let test y := referenceUV_liftSign (referenceUV_wrapImages T anchor y) *
    F (referenceUV_wrapReanchor T anchor y)
  have hpos (i : Fin q ⊕ (Fin q ⊕ Fin t)) : Continuous (pos i) :=
    (continuous_apply _).comp (continuous_apply _)
  have hbw : Continuous bw :=
    (continuous_pi fun i => hpos (.inl i)).prodMk (continuous_pi fun i => hpos (.inr (.inl i)))
  have hK (i l : Fin q) : Continuous (fun p => K p i l) :=
    continuous_nativeOrdinaryLabelledPlacementCovariance D g j hL χ ψ du dv i l
  have hC (i l : Fin q) : Continuous (fun y : Y => C y i l) := (hK i l).comp hbw
  have hH₀ : Continuous H₀ := referenceUV_markedDensity_continuous A e u Matrix.of
    (fun i l => (continuous_apply l).comp (continuous_apply i)) S hS H
  have hCont : Continuous (fun y : Y => H₀ (C y)) :=
    hH₀.comp (continuous_pi fun i => continuous_pi (hC i))
  have hOut : Measurable out := Measurable.of_eval fun i => by
    rcases i with i | i
    · exact (hpos _).measurable
    · exact Fin.elim0 i
  have hTest : Measurable test :=
    ((measurable_of_countable referenceUV_liftSign).comp (referenceUV_wrapImages_measurable _ _)).mul
      (hF.comp (referenceUV_wrapReanchor_measurable _ _))
  have hMeas : Measurable (fun y : Y => test (out y) * H₀ (C y)) :=
    (hTest.comp hOut).mul hCont.measurable
  have hEntry (i l : Fin q) : ∃ Γ : ℝ, ∀ y : Y, ‖C y i l‖ ≤ Γ := by
    obtain ⟨K, hK⟩ := labelledCovariance_entry_bounded D g j hL χ ψ du dv i l
    exact ⟨K, fun y => hK (bs y) (ws y)⟩
  obtain ⟨B₀, hh⟩ := exists_norm_bound_of_matrix_entries C hEntry H₀ hH₀
  have hnorm (y : (Fin t ⊕ Fin 0) → ℝ × ℝ) : ‖test y‖ ≤ B := by
    have hsign : ‖referenceUV_liftSign (referenceUV_wrapImages T anchor y)‖ = 1 := by
      simpa only [toReal_enorm, ENNReal.toReal_one] using
        congrArg ENNReal.toReal (referenceUV_liftSign_enorm (referenceUV_wrapImages T anchor y))
    simpa only [test, norm_mul, hsign, one_mul] using hB (referenceUV_wrapReanchor T anchor y)
  refine ⟨hMeas, B * B₀, fun y => ?_⟩
  change ‖test (out y) * H₀ (C y)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (hnorm _) (hh y) (norm_nonneg _) ((norm_nonneg _).trans (hnorm (out y)))

/-- The common Haar translation can be removed for the actual restored
covariance and every bounded measurable even-degree retained test.
The original signed input measures remain in the pairing. -/
theorem nativeOrdinaryLabelledRestoredWordTest_pair_eq_pinned
    {r q t d : ℕ} {f : Fin (r+1) → ℕ} (hEven : ∀ i, Even (f i)) (ht : Even t)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (anchor : Fin t ⊕ Fin 0)
    (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B)
    (root : Fin (r+1))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let T := packet7InitialRadius D / 2 * L
    let word := nativeOrdinaryLabelledRestoredWordTest D g j L A e u S H pick χ ψ dirs anchor F
    let I := {i : Fin (r+1) // i ≠ root}
    let Z (z : I → ReferenceUVSquareTorus T) (i : Fin (r+1)) :=
      referenceUV_squareCellLift T (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
    let M := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ y, word y ∂[M; referenceUV_coefficientProduct
      (fun i => referenceUV_restoreCoefficient T (U i))]) =
      ∫ᵛ y, (∫ z, (T : ℂ)^2 * word (fun i l => y i l + Z z i)
        ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus T))))
        ∂[M; referenceUV_coefficientProduct U] := by
  intro T word I Z M
  have hT : 0 < T := mul_pos (half_pos (packet7Radius_pos D)) hL
  obtain ⟨hMeas, B₀, hBound⟩ := labelledRestoredWordTest_measurable_bounded
    D g j L hL A e u S hS H pick χ ψ dirs anchor F hF B hB
  exact centeredHistory_pair_eq_pinned hEven T hT root U word hMeas B₀ hBound
    (nativeOrdinaryLabelledRestoredWordTest_add_images ht D g j L hL A e u S H pick χ ψ dirs anchor F)
    (labelledRestoredWordTest_translate D g j L hL A e u S H pick χ ψ dirs anchor F)

private theorem labelledRestoredWordTest_add_vertex_images
    {r q t d : ℕ} {f : Fin (r+1) → ℕ} (hEven : ∀ i, Even (f i)) (ht : Even t)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (anchor : Fin t ⊕ Fin 0)
    (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (z : Fin (r+1) → ℝ × ℝ)
    (k : Fin (r+1) → ℤ × ℤ) :
    let T := packet7InitialRadius D / 2 * L
    let word := nativeOrdinaryLabelledRestoredWordTest D g j L A e u S H pick χ ψ dirs anchor F
    word (fun i l => y i l + (z i + referenceUV_imageDisplacement T (k i))) =
      word (fun i l => y i l + z i) := by
  intro T word
  have h := nativeOrdinaryLabelledRestoredWordTest_add_images ht D g j L hL A e u S H
    pick χ ψ dirs anchor F (fun i l => y i l + z i) (fun i _ => k i)
  dsimp only at h
  rw [Finset.prod_eq_one (fun i _ => even_image_product (hEven i) (k i)), one_mul] at h
  have hy : (fun i l => y i l + (z i + referenceUV_imageDisplacement T (k i))) =
      fun i l => match l with
      | .inl l => (y i (.inl l) + z i) + referenceUV_imageDisplacement T (k i)
      | .inr l => Fin.elim0 l := by
    funext i l
    cases l with
    | inl l => exact (add_assoc _ _ _).symm
    | inr l => exact Fin.elim0 l
  rw [hy]
  exact h

/-- The pinned restored test is the same signed history in coherent
central tree coordinates. This holds for every positive even retained
degree and uses the actual black and white offsets of the selected
lines. -/
theorem nativeOrdinaryLabelledRestoredWordTest_pinned_eq_central
    {r q t d : ℕ} {f : Fin (r+1) → ℕ} (hEven : ∀ i, Even (f i)) (ht : Even t)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (anchor : Fin t ⊕ Fin 0)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B)
    (root : Fin (r+1)) (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let T := packet7InitialRadius D/2*L
    let G := ReferenceUVSquareTorus T
    let S := H.1.val
    let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let hJ := (wickSpanningTrees_isTree H.1.property).connected
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent J hJ root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let b (i : I) := pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))
    let w (i : I) := pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))
    let off (i : I) := y (b i).1 (.inl (b i).2) - y (w i).1 (.inl (w i).2)
    let fwd (i : I) : Bool := decide ((b i).1 = i.val)
    let Z (z : I → G) (v : Fin (r+1)) := if hv : v ≠ root then z ⟨v,hv⟩ else 0
    let P (z : I → ℝ × ℝ) :=
      continuumTreeTranslation root (fun i => J.dist i root) p
        (renormalizedAnchorParent_decreases J hJ root) fwd 0 z off
    let central := Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (T/2))
    let word := nativeOrdinaryLabelledRestoredWordTest D g j L A e u S H.2.val pick χ ψ dirs anchor F
    let test (z : Fin (r+1) → ℝ × ℝ) := word (fun i l => y i l + z i)
    (∫ z : I → G, test (fun i => referenceUV_squareCellLift T (Z z i))
      ∂Measure.pi (fun _ : I => (volume : Measure G))) =
      ∫ z : I → ℝ × ℝ in central, test (P z) ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ))) := by
  intro T G S J hJ I p k b w off fwd Z P central word test
  let rank (i : Fin (r+1)) := J.dist i root
  have hr (i : Fin (r+1)) (hi : i ≠ root) : rank root < rank i := by
    simp only [rank, SimpleGraph.dist_self]
    exact hJ.pos_dist_of_ne hi
  have hp := renormalizedAnchorParent_decreases J hJ root
  have hWord : Measurable word := (labelledRestoredWordTest_measurable_bounded
    D g j L hL A e u S H.1.property H.2.val pick χ ψ dirs anchor F hF B hB).1
  let shift (z : Fin (r+1) → ℝ × ℝ) (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin 0) :=
    y i l + z i
  have hSlot (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin 0) : Measurable (fun z => shift z i l) :=
    measurable_const.add (measurable_pi_apply i)
  have hShift : Measurable shift :=
    Measurable.of_eval fun i => Measurable.of_eval (hSlot i)
  have hTest : Measurable (word ∘ shift) :=
    Measurable.comp (g := word) (f := shift) hWord hShift
  have hImage (z : Fin (r+1) → ℝ × ℝ) (k : Fin (r+1) → ℤ × ℤ) :
      (word ∘ shift) (fun i => z i + referenceUV_imageDisplacement T (k i)) = (word ∘ shift) z :=
    labelledRestoredWordTest_add_vertex_images hEven ht D g j L hL A e u S H.2.val
      pick χ ψ dirs anchor F y z k
  exact integral_projectedTest_central T root rank hr p hp off fwd (word ∘ shift) hTest hImage

/-- The product of the central Haar cells can be indexed by the selected
lines, with white-minus-black displacements as its coordinates. -/
theorem integral_central_reindex_neg {I J : Type*} [Fintype I] [Fintype J]
    (k : I ≃ J) (T : ℝ) (F : (I → ℝ × ℝ) → ℂ) :
    (∫ v in Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (T/2)),
        F v ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))) =
      ∫ x, F (fun i => -x (k i))
        ∂Measure.pi (fun _ : J => (volume : Measure (ℝ × ℝ)).restrict
          (Metric.closedBall 0 (T/2))) := by
  let B := Metric.closedBall (0 : ℝ × ℝ) (T/2)
  let μ := (volume : Measure (ℝ × ℝ)).restrict B
  let E := MeasurableEquiv.piCongrLeft (fun _ : I => ℝ × ℝ) k.symm
  let N := MeasurableEquiv.piCongrRight (fun _ : J => MeasurableEquiv.neg (ℝ × ℝ))
  have hE : MeasurePreserving E (Measure.pi fun _ : J => μ) (Measure.pi fun _ : I => μ) :=
    measurePreserving_piCongrLeft (fun _ : I => μ) k.symm
  have hneg : MeasurePreserving (fun x : ℝ × ℝ => -x) μ μ := by
    have h := (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).restrict_preimage
      (measurableSet_closedBall : MeasurableSet B)
    have hp : (fun x : ℝ × ℝ => -x) ⁻¹' B = B := by ext x; simp [B, dist_zero_right]
    change MeasurePreserving (fun x : ℝ × ℝ => -x)
      ((volume : Measure (ℝ × ℝ)).restrict ((fun x : ℝ × ℝ => -x) ⁻¹' B)) μ at h
    rwa [hp] at h
  have hN : MeasurePreserving N (Measure.pi fun _ : J => μ) (Measure.pi fun _ : J => μ) :=
    measurePreserving_pi _ _ (fun _ => hneg)
  have hEN : MeasurePreserving (N.trans E)
      (Measure.pi fun _ : J => μ) (Measure.pi fun _ : I => μ) := hE.comp hN
  rw [Measure.restrict_pi_pi, ← hEN.integral_comp']
  congr 1
  funext x
  congr 1
  funext i
  obtain ⟨l, rfl⟩ := k.symm.surjective i
  change E (N x) (k.symm l) = -x (k (k.symm l))
  rw [MeasurableEquiv.piCongrLeft_apply_apply, k.apply_symm_apply]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
