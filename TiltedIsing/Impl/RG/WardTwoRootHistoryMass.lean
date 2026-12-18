-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTwoRootHistoryReadout
import all TiltedIsing.Impl.RG.WardTwoRootHistoryReadout
public import TiltedIsing.Impl.RG.WardTwoRootPlacedSection
import TiltedIsing.Impl.RG.WardTwoRootHaarReindex
import TiltedIsing.Impl.Reference.LabelledHistoryMass
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann Packet7R1

/-- Total variation of the signed two-root coefficient in the
incoming-radius spatial weight. The two marked measures carry their
full retained positions and pay no Haar translation. -/
theorem selectedWardTwoRootAbsoluteHistory_weightedMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ {L : ℝ}, 1 ≤ R*L → let T := (packet7InitialRadius D/2)*L
        ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        ∀ {n q t d s : ℕ} {f src : Fin (n+2) → ℕ}
          (A : GaussianOccurrenceFamily (Fin (n+2)) (q+q+t))
          (e : Fin t → GeneratorSpace d) (a : Finset (Fin (2*d)))
          (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
          (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
          (∀ i l, (dirs i l).length ≤ 2) →
          A.blackVertex = (fun l => (pick (.inl l)).1) →
          A.whiteVertex = (fun l => (pick (.inr (.inl l))).1) →
          ∀ (keepSource : Fin s → Σ i, Fin (src i)) (_anchor : Fin t ⊕ Fin s)
            (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
            (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
            [∀ i, IsFiniteMeasure (U i).variation],
          let row := wardTwoRootAbsoluteHistoryRow D g j L A e a pick χ ψ dirs keepSource H U
          let k := (∑ l : Fin q, (dirs (pick (.inl l)).1 (pick (.inl l)).2).length) +
            ∑ l : Fin q, (dirs (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).length
          IsFiniteMeasure row.variation ∧
            (∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • z l) ∂row.variation) ≤
              (∏ i, ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U i).variation) *
              (‖(monomialBasis d).coord a (ExteriorAlgebra.ιMulti ℂ t e)‖ₑ *
                (ENNReal.ofReal (R^2) * ENNReal.ofReal (B/R)^(n+1) *
                  ENNReal.ofReal (((384/Real.pi^2)*R)^(q-H.1.val.toList.length)) *
                  ENNReal.ofReal ((2*R)^k))) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hSection⟩ := selectedWardTwoRootPlacedSection_le P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D R hz L hrL T _ _ κ hκ hcap n q t d s f src A e a pick χ ψ dirs hDirs
    hb hw keepSource anchor H U _ row k
  have hR : 0 < R := by dsimp only [R]; positivity
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  let G := ReferenceUVSquareTorus T
  let J (i : Fin (n+2)) := Fin (f i) ⊕ Fin (src i)
  let Y := ∀ i, J i → ℝ × ℝ
  let O := Fin t ⊕ Fin s
  let : Nonempty O := ⟨anchor⟩
  let ν := Measure.pi (fun _ : Fin n => (volume : Measure G))
  let bk (l : Fin q) : Σ i, J i := ⟨(pick (.inl l)).1, .inl (pick (.inl l)).2⟩
  let wk (l : Fin q) : Σ i, J i := ⟨(pick (.inr (.inl l))).1, .inl (pick (.inr (.inl l))).2⟩
  let d₀ (l : Fin q) := dirs (pick (.inl l)).1 (pick (.inl l)).2
  let d₁ (l : Fin q) := dirs (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2
  let outSlots : O → Σ i, J i := Sum.elim
    (fun l => ⟨(pick (.inr (.inr l))).1, .inl (pick (.inr (.inr l))).2⟩)
    (fun l => ⟨(keepSource l).1, .inr (keepSource l).2⟩)
  let out (y : Y) : O → ℝ × ℝ := Sum.elim
    (fun l => y (pick (.inr (.inr l))).1 (.inl (pick (.inr (.inr l))).2))
    (fun l => y (keepSource l).1 (.inr (keepSource l).2))
  let raw := wardAbsoluteHistoryWordTest D g j L A e a H.1.val H.2.val pick χ ψ dirs keepSource (fun _ => 1)
  let place (p : Y × (Fin n → G)) := wardTwoRootPlacement T p.1 p.2
  let Wgt (z : O → ℝ × ℝ) := referenceUV_torusSteinerWeight (R*T) κ (fun l => R • z l)
  let price := ‖(monomialBasis d).coord a (ExteriorAlgebra.ιMulti ℂ t e)‖ₑ *
    (ENNReal.ofReal (R^2) * ENNReal.ofReal (B/R)^(n+1) *
      ENNReal.ofReal (((384/Real.pi^2)*R)^(q-H.1.val.toList.length)) *
      ENNReal.ofReal ((2*R)^k))
  have hWgt : Measurable Wgt := (referenceUV_torusSteinerWeight_measurable _ _).comp
    (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hIn (i : Fin (n+2)) : Measurable (fun y : J i → ℝ × ℝ =>
      referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l)) := by
    cases isEmpty_or_nonempty (J i)
    · have he (y : J i → ℝ × ℝ) : y = 0 := Subsingleton.elim _ _
      simp_rw [he, measurable_const]
    · exact (referenceUV_torusSteinerWeight_measurable _ _).comp
        (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  obtain ⟨hRaw, C, hRawB⟩ := wardAbsoluteHistoryWordTest_measurable_bounded
    D g j L hL A e a pick χ ψ dirs keepSource anchor H (fun _ => 1) measurable_const 1
      (fun _ => norm_one.le)
  have hOut : Measurable out := by
    apply Measurable.of_eval
    rintro (l | l)
    · exact (measurable_pi_apply _).comp (measurable_pi_apply _)
    · exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hPlace : Measurable place := wardTwoRootPlacement_measurable T
  haveI : IsFiniteMeasure (referenceUV_coefficientProduct U).variation := referenceUV_coefficientProduct_finite U
  have hInt : Integrable (raw ∘ place) ((referenceUV_coefficientProduct U).variation.prod ν) :=
    Integrable.of_bound (hRaw.comp hPlace).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => hRawB (place p))
  have hSec (y : Y) : (∫⁻ z : Fin n → G, ‖raw (place (y,z))‖ₑ * Wgt (out (place (y,z))) ∂ν) ≤
      (∏ i, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y i l)) * price := by
    obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := hSection i g j hz hrL κ hκ hcap A e a H.1.val H.1.property H.2
      bk wk hb hw χ ψ d₀ d₁ (fun l => hDirs _ _) (fun l => hDirs _ _) y outSlots
    let pos (z : Fin (n+2) → G) (i : Fin (n+2)) (k : J i) :=
      y i k + referenceUV_squareCellLift T (z i)
    have hPos : Measurable pos := Measurable.of_eval fun i => Measurable.of_eval fun l =>
      measurable_const.add ((referenceUV_squareCellLift_measurable T).comp (measurable_pi_apply i))
    let test (z : Fin (n+2) → G) := ‖raw (pos z)‖ₑ * Wgt (out (pos z))
    have hTest : Measurable test := ((hRaw.comp hPos).enorm).mul (hWgt.comp (hOut.comp hPos))
    have hre := wardTwoRoot_lintegral_reindex (volume : Measure G) 0 0 σ hσ₀ hσ₁ test hTest
    change (∫⁻ z : Fin n → G, test (Fin.cons (α := fun _ => G) 0
      (Fin.cons (α := fun _ => G) 0 z)) ∂ν) ≤ _
    rw [← hre]
    change _ ≤ _
    have hout : out = fun y l => y (outSlots l).1 (outSlots l).2 := by
      funext y l
      cases l <;> rfl
    unfold test raw wardAbsoluteHistoryWordTest
    rw [hout]
    simpa only [one_mul, Wgt, pos, Function.comp_def, d₀, d₁, bk, wk, price, mul_assoc, D, R, T, G, k] using hσ
  rw [show row = pinnedHistoryPushforward (referenceUV_coefficientProduct U) ν
    (raw ∘ place) (out ∘ place) from rfl]
  refine ⟨(pinnedHistoryPushforward_spec _ ν _ (hRaw.comp hPlace) hInt _ (hOut.comp hPlace)).1, ?_⟩
  exact pinnedHistoryPushforward_weightedMass_le_of_section U ν (raw ∘ place) (hRaw.comp hPlace) hInt
    (out ∘ place) (hOut.comp hPlace) _ hIn Wgt hWgt price hSec

end TiltedIsing.Impl.RG.Weak51.WardMerger
