-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryWeightedHistory
public import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedPin
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.SelectedCenteredProjectedPinnedMass
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellTreeIntegral
import Mathlib.Tactic

/-! # Weighted signed position coefficients of the native ordinary shell -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The weighted coefficient measure of one restored ordinary history
tests exactly the signed, area-normalized finite-period history. Both
its Wick density and its output map use the central representatives of
the same selected lines (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem selectedOrdinaryProjectedHistory_weightedCoefficient
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let d := c/2
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L → ‖adaptedMode L (0,0)‖ ≤ c*R →
      ∀ [Fact (0 < d*L)] [Fact (0 < R * (d*L))] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r q t m : ℕ} {f : Fin (r+1) → ℕ}
      (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
      (e : Fin t → GeneratorSpace m) (u : Finset (Fin (2*m)))
      (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
      (χ ψ : Fin q → ℤˣ) (anchor : Fin t ⊕ Fin 0)
      (hb : A.blackVertex = fun i => (pick (.inl i)).1)
      (hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
      (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
      (_hEven : ∀ i, Even (f i)) (_ht : Even t)
      (root : Fin (r+1))
      (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
      [∀ i, IsFiniteMeasure (U i).variation],
      let T := d*L
      let S := H.1.val
      let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
      let hJ := (wickSpanningTrees_isTree H.1.property).connected
      let I := {i : Fin (r+1) // i ≠ root}
      let p := renormalizedAnchorParent J hJ root
      let k := jetKernelOneStepParentLineIndex S H.1.property root
      let b (i : I) := pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))
      let w (i : I) := pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))
      let fwd (i : I) : Bool := decide ((b i).1 = i.val)
      let C := Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (T/2))
      let Ω := (Fin t ⊕ Fin 0) → ℝ × ℝ
      let W (x : Ω) := referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l)
      let M i := ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U i).variation
      let word := nativeCenteredProjectedRestoredWordTest D g j L A e u S H.2.val pick χ ψ anchor
      let τ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
      ∃ ν : VectorMeasure Ω ℂ, IsFiniteMeasure ν.variation ∧
        (∫⁻ o, W o ∂ν.variation) ≤
          (∏ i, M i) * (‖(monomialBasis m).coord u (ExteriorAlgebra.ιMulti ℂ t e)‖ₑ *
            (ENNReal.ofReal (B/R)^r * ENNReal.ofReal ((384/Real.pi^2)*R)^(q-r))) ∧
        ∀ (F : Ω → ℂ), Measurable F → ∀ K : ℝ, (∀ y, ‖F y‖ ≤ K) →
          (∫ᵛ o, F o ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) =
            ((T : ℂ)^2)⁻¹ * ∫ᵛ y, word F y ∂[ContinuousLinearMap.mul ℝ ℂ; τ] := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hWeighted⟩ := selectedOrdinaryProjectedHistory_weightedSection_le P
  obtain ⟨B₁, _, hPlain⟩ := selectedCenteredProjectedRestoredWordTest_centralMass_le P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D c d R hz L hL hp _ _ κ hκ hk r q t m f A e u pick χ ψ anchor hb hw H
    hEven ht root U _ T S J hJ I p k b w fwd C Ω W M word τ
  let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let X := I → ℝ × ℝ
  let μ := referenceUV_coefficientProduct U
  let vol := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
  let mC := vol.restrict C
  let off (y : Y) (i : I) := y (b i).1 (.inl (b i).2) - y (w i).1 (.inl (w i).2)
  let Z (p₀ : Y × X) := continuumTreeTranslation root (fun i => J.dist i root) p
    (renormalizedAnchorParent_decreases J hJ root) fwd 0 p₀.2 (off p₀.1)
  let shifted (p₀ : Y × X) (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin 0) := p₀.1 i l + Z p₀ i
  let out (y : Y) : Ω :=
    let pos k := y (pick k).1 (.inl (pick k).2)
    Sum.elim (pos ∘ Sum.inr ∘ Sum.inr) Fin.elim0
  let keep (p₀ : Y × X) := referenceUV_wrapReanchor T anchor (out (shifted p₀))
  let G (p₀ : Y × X) := word (fun _ => 1) (shifted p₀)
  let ν := pinnedHistoryPushforward μ mC G keep
  have : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  have hY (a : Fin (r+1)) (l : Fin (f a) ⊕ Fin 0) : Measurable (fun x : Y => x a l) := by
    have h : Measurable (fun x : Y => x a) := measurable_pi_apply a
    exact (measurable_pi_apply l).comp h
  have hZ (a : Fin (r+1)) : Measurable (fun x : Y × X => Z x a) := by
    apply continuumTreeTranslation_measurable _ _ _ _ _ _ measurable_const
    · intro k
      exact (measurable_pi_apply k).comp measurable_snd
    · intro k
      exact ((hY (b k).1 (.inl (b k).2)).comp measurable_fst).sub
        ((hY (w k).1 (.inl (w k).2)).comp measurable_fst)
  have hShift : Measurable shifted := Measurable.of_eval fun a => Measurable.of_eval fun l =>
    ((hY a l).comp measurable_fst).add (hZ a)
  have hout : Measurable out := by
    apply Measurable.of_eval
    intro l
    cases l with
    | inl l => exact hY (pick (.inr (.inr l))).1 (.inl (pick (.inr (.inr l))).2)
    | inr l => exact Fin.elim0 l
  have hkeep : Measurable keep :=
    (referenceUV_wrapReanchor_measurable T anchor).comp (hout.comp hShift)
  have hG : Measurable G := (projectedRestoredWordTest_measurable_bounded
    D g j L hL hz A e u S H.1.property H.2.val pick χ ψ anchor
    (fun _ => 1) measurable_const 1 (fun _ => norm_one.le)).1.comp hShift
  let A₀ := ‖(monomialBasis m).coord u (ExteriorAlgebra.ιMulti ℂ t e)‖ₑ
  let Q₀ := ENNReal.ofReal ((384/Real.pi^2)*R)^(q-r)
  have hGi : Integrable G (μ.variation.prod mC) := by
    refine ⟨hG.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    rw [lintegral_prod _ hG.enorm.aemeasurable]
    refine (lintegral_mono (g := fun _ => 1 * A₀ * (ENNReal.ofReal (B₁/R)^r * Q₀))
      (fun y => ?_)).trans_lt ?_
    · exact hPlain i g j hz hL hp A e u pick χ ψ anchor hb hw H (fun _ => 1) 1
        (fun _ => enorm_one.le) root y
    · rw [lintegral_const]
      dsimp only [A₀, Q₀]
      finiteness
  have hFactor (F : Ω → ℂ) (v : Y × X) :
      F (keep v) * G v = word F (shifted v) := by
    dsimp only [keep, G, word, nativeCenteredProjectedRestoredWordTest, out, T, d, c]
    simp only [mul_one]
    ring
  let : Nonempty (Fin t ⊕ Fin 0) := ⟨anchor⟩
  have hW : Measurable W := (referenceUV_torusSteinerWeight_measurable (R*T) κ).comp
    (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hWfinite (y : Ω) : W y ≠ ⊤ := ENNReal.ofReal_ne_top
  let F₀ (y : Ω) : ℂ := ((W y).toReal : ℂ)
  have hF₀ (y : Ω) : ‖F₀ y‖ₑ = W y := by
    rw [← ofReal_norm, Complex.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hWfinite y)]
  have hTest (v : Y × X) : ‖G v‖ₑ * W (keep v) = ‖word F₀ (shifted v)‖ₑ := by
    rw [← hFactor, enorm_mul, hF₀, mul_comm]
  have hInWeight (a : Fin (r+1)) :
      Measurable (fun y : (Fin (f a) ⊕ Fin 0) → ℝ × ℝ =>
        referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l)) := by
    cases isEmpty_or_nonempty (Fin (f a) ⊕ Fin 0)
    · have heq (y : (Fin (f a) ⊕ Fin 0) → ℝ × ℝ) : y = 0 := Subsingleton.elim _ _
      simp_rw [heq, measurable_const]
    · exact (referenceUV_torusSteinerWeight_measurable (R*T) κ).comp
        (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hSpec := pinnedHistoryPushforward_spec μ mC G hG hGi keep hkeep
  refine ⟨ν, hSpec.1, (hSpec.2.1 W hW).trans ?_, ?_⟩
  · let N (y : Y) := ∏ a, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y a l)
    let Q := A₀ * (ENNReal.ofReal (B/R)^r * Q₀)
    have hN : Measurable N :=
      Finset.measurable_prod _ fun a _ => (hInWeight a).comp (measurable_pi_apply a)
    rw [lintegral_prod (fun p : Y × X => ‖G p‖ₑ * W (keep p))
      (hG.enorm.mul (hW.comp hkeep)).aemeasurable]
    calc
      _ ≤ ∫⁻ y, N y * Q ∂μ.variation := by
        apply lintegral_mono
        intro y
        simp_rw [hTest]
        have h := hWeighted i g j hz hL hp κ hκ hk A e u pick χ ψ anchor hb hw H F₀ 1
          zero_le_one (fun y => by rw [hF₀, ENNReal.ofReal_one, one_mul]) root y
        simpa only [Q, Q₀, A₀, N, ENNReal.ofReal_one, one_mul, mul_assoc] using h
      _ ≤ ∫⁻ y, N y * Q ∂Measure.pi (fun a => (U a).variation) :=
        lintegral_mono' (referenceUV_coefficientProduct_variation_le U) le_rfl
      _ = _ := by
        rw [lintegral_mul_const _ hN]
        change (∫⁻ y, ∏ a, _ ∂Measure.pi (fun a => (U a).variation)) * Q = _
        rw [lintegral_pi_mul _ _ hInWeight]
  · intro F hF K hK
    rw [hSpec.2.2 F hF K hK]
    have hPin := nativeCenteredProjectedRestoredWordTest_pair_eq_pinned hEven ht D g j L hL hz A e u
      S H.1.property H.2.val pick χ ψ anchor F hF K hK root U
    rw [hPin]
    let L₀ : ℂ := (T : ℂ)^2
    let it := ContinuousLinearMap.mul ℝ ℂ
    let torus := ReferenceUVSquareTorus T
    let ZT (z : I → torus) (a : Fin (r+1)) :=
      referenceUV_squareCellLift T (if ha : a ≠ root then z ⟨a,ha⟩ else 0)
    let volT := Measure.pi (fun _ : I => (volume : Measure torus))
    let Fint (y : Y) := ∫ z, word F (fun a l => y a l + ZT z a) ∂volT
    have hcentral (y : Y) : Fint y = ∫ z, word F (shifted (y,z)) ∂mC :=
      nativeCenteredProjectedRestoredWordTest_pinned_eq_central hEven ht D g j L hL
        hz A e u pick χ ψ anchor H F hF K hK root y
    have hcoeff : μ.Integrable Fint := by
      have hWord := (projectedRestoredWordTest_measurable_bounded D g j L hL hz A e u S
        H.1.property H.2.val pick χ ψ anchor F hF K hK)
      obtain ⟨C₁, hC₁⟩ := hWord.2
      have hZT (a : Fin (r+1)) : Measurable (fun z => ZT z a) := by
        unfold ZT
        split_ifs with ha
        · exact (referenceUV_squareCellLift_measurable T).comp (measurable_pi_apply _)
        · exact measurable_const
      have hFs : Measurable (fun p : Y × (I → torus) => word F (fun a l => p.1 a l + ZT p.2 a)) :=
        hWord.1.comp (Measurable.of_eval fun a => Measurable.of_eval fun l =>
          ((hY a l).comp measurable_fst).add ((hZT a).comp measurable_snd))
      have hBound : ∀ y, ‖Fint y‖ ≤ C₁ * (volT univ).toReal := by
        intro y
        exact norm_integral_le_of_norm_le_const (ae_of_all _ fun _ => hC₁ _)
      exact Integrable.of_bound hFs.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
        _ (ae_of_all _ hBound)
    have hL₀ : L₀ ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (mul_pos (half_pos (packet7Radius_pos D)) hL).ne')
    have heq (y : Y) : (∫ z, F (keep (y,z)) * G (y,z) ∂mC) = Fint y := by
      simp_rw [hFactor]
      exact (hcentral y).symm
    simp_rw [heq, integral_const_mul]
    change _ = L₀⁻¹ * ∫ᵛ y, L₀ * Fint y ∂[it; μ]
    rw [referenceUV_pair_const_mul μ Fint hcoeff L₀, ← mul_assoc, inv_mul_cancel₀ hL₀, one_mul]

end TiltedIsing.Impl.Reference.Packet7R1
