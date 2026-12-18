-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeMixedCoefficients
public import TiltedIsing.Impl.Reference.LabelledRetentionBudget
import TiltedIsing.Impl.RG.ReferenceUVTorusShellVariation
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

/-! # Wick-history budget for a placement with retained source slots -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann

/-- Sum the actual coefficient maps for all Wick histories of one
balanced placement, including the retained sources in the spatial weight.
The displayed engineering factors are for the fermion slots. The difference of two signed inputs is charged
before summing over histories, using the same output addresses. -/
theorem selectedMixedLabelledPlacement_countedCoefficient
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let T (L : ℝ) := packet7InitialRadius D/2*L
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r q t m s : ℕ} {f src : Fin (r+1) → ℕ}
      (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
      (e : Fin t → GeneratorSpace m) (u : Finset (Fin (2*m)))
      (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
      (χ ψ : Fin q → Bool) (keepSource : Fin s → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin s)
      (dirs : ∀ i, Fin (f i) → List (Fin 2)), (∀ i l, (dirs i l).length ≤ 2) →
      (A.blackVertex = fun i => (pick (.inl i)).1) →
      (A.whiteVertex = fun i => (pick (.inr (.inl i))).1) →
      (∀ i, Even (f i)) → Even t → ∀ (root : Fin (r+1)),
      let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
      let Ω := (Fin t ⊕ Fin s) → ℝ × ℝ
      let Inputs := ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ
      let W (x : Ω) := referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • x l)
      let M (i : Fin (r+1)) (U : VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂U.variation
      let kRet := ordinaryJetOrder (fun i => dirs (pick (.inr (.inr i))).1 (pick (.inr (.inr i))).2)
      let massFactor (a : ℝ) :=
        ENNReal.ofReal ((a*Real.sqrt R)^t * R^kRet)
      let Γ := (384 / Real.pi^2 : ℝ)
      let budget (a : ℝ) :=
        (Fintype.card Hist : ℝ≥0∞) * ‖(monomialBasis m).coord u (ExteriorAlgebra.ιMulti ℂ t e)‖ₑ *
          ENNReal.ofReal ((a^t * (16*B)^r * (16*Γ)^(q-r)) *
            (R^2 * ∏ i, (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i)) / R^2))
      ∃ coeff : Inputs → VectorMeasure Ω ℂ,
        (∀ (U : Inputs) [∀ i, IsFiniteMeasure (U i).variation],
          let ν := coeff U
          let τ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient (T L) (U i))
          IsFiniteMeasure ν.variation ∧
          (∀ a : ℝ, 0 ≤ a → massFactor a * (∫⁻ o, W o ∂ν.variation) ≤
            (∏ i, M i (U i)) * budget a) ∧
          ∀ (F : Ω → ℂ), Measurable F → ∀ K : ℝ, (∀ y, ‖F y‖ ≤ K) →
            (∫ᵛ o, F o ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) =
              ∑ H : Hist, ((T L : ℂ)^2)⁻¹ * ∫ᵛ y,
                nativeMixedLabelledRestoredWordTest D g j L A e u H.1.val H.2.val
                  pick χ ψ dirs keepSource anchor F y ∂[ContinuousLinearMap.mul ℝ ℂ; τ]) ∧
        ∀ (U V : Inputs) [∀ i, IsFiniteMeasure (U i).variation]
          [∀ i, IsFiniteMeasure (V i).variation] (a : ℝ), 0 ≤ a →
          massFactor a * (∫⁻ o, W o ∂(coeff U - coeff V).variation) ≤
            (∑ i, ∏ k, M k (if k = i then U k - V k else if k < i then U k else V k)) * budget a := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, H⟩ := selectedMixedLabelledHistory_weightedCoefficient P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D T R hz L hL _ _ κ hκ hκcap r q t m s f src A e u pick χ ψ keepSource anchor dirs hd hb hw hf ht
    root Hist Ω Inputs W M kRet massFactor Γ budget
  have hR : 0 < R := by dsimp only [R]; positivity
  have hΓ : 0 ≤ Γ := by dsimp only [Γ]; positivity
  let kCon := ordinaryJetOrder (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2) +
    ordinaryJetOrder (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2)
  let unit := ‖(monomialBasis m).coord u (ExteriorAlgebra.ιMulti ℂ t e)‖ₑ
  let B₀ := unit * (ENNReal.ofReal (B/R)^r * ENNReal.ofReal ((Γ*R)^(q-r)) *
    ENNReal.ofReal ((2*R)^kCon))
  have hHistory (h : Hist) := H i g j hz hL κ hκ hκcap A e u pick χ ψ keepSource anchor dirs hd hb hw h hf ht root
  choose C hC hDiff using hHistory
  let coeff (U : Inputs) := ∑ h : Hist, C h U
  have hFactor (h : Hist) (a : ℝ) (ha : 0 ≤ a) :
      massFactor a * B₀ ≤ unit * ENNReal.ofReal ((a^t * (16*B)^r * (16*Γ)^(q-r)) *
        (R^2 * ∏ i, (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i)) / R^2)) := by
    have hqr : r ≤ q := (wickSpanningTrees_toList_length h.1.val h.1.property) ▸
      contractionHistory_le h.2.val
    unfold massFactor B₀
    rw [mul_left_comm, ← ENNReal.ofReal_pow (div_nonneg hB.le hR.le)]
    refine mul_le_mul' le_rfl ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he := labelledConnected_slot_engineering_le pick dirs hd hqr R B Γ a hR hB.le hΓ ha
    simpa only [kRet, kCon, mul_assoc] using he
  have hSum (U V : Hist → VectorMeasure Ω ℂ) (D₀ : ℝ≥0∞) (a : ℝ) (ha : 0 ≤ a)
      (h : ∀ k, (∫⁻ o, W o ∂(U k - V k).variation) ≤ D₀ * B₀) :
      massFactor a * (∫⁻ o, W o ∂((∑ k, U k) - (∑ k, V k)).variation) ≤ D₀ * budget a := by
    rw [← Finset.sum_sub_distrib]
    refine (mul_le_mul' le_rfl
      (referenceUV_weightedVariation_finsetSum_le Finset.univ (fun k => U k - V k) W)).trans ?_
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ k : Hist, D₀ * (unit * ENNReal.ofReal ((a^t * (16*B)^r * (16*Γ)^(q-r)) *
          (R^2 * ∏ i, (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i)) / R^2))) := by
        refine Finset.sum_le_sum fun k _ => (mul_le_mul' le_rfl (h k)).trans ?_
        rw [mul_left_comm]
        exact mul_le_mul' le_rfl (hFactor k a ha)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        let E := ENNReal.ofReal ((a^t * (16*B)^r * (16*Γ)^(q-r)) *
          (R^2 * ∏ i, (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i)) / R^2))
        change (Fintype.card Hist : ℝ≥0∞) * (D₀ * (unit * E)) =
          D₀ * ((Fintype.card Hist : ℝ≥0∞) * unit * E)
        ac_rfl
  refine ⟨coeff, ?_, ?_⟩
  · intro U _ ν τ
    haveI (h : Hist) : IsFiniteMeasure (C h U).variation := (hC h U).1
    refine ⟨isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _), ?_, ?_⟩
    · intro a ha
      have h := hSum (fun k => C k U) 0 (∏ i, M i (U i)) a ha
        (fun k => by
          rw [Pi.zero_apply, sub_zero]
          exact (hC k U).2.1)
      simpa only [Pi.zero_apply, Finset.sum_const_zero, sub_zero] using h
    · intro F hF K hK
      change (∫ᵛ o, F o ∂[ContinuousLinearMap.mul ℝ ℂ; ∑ h, C h U]) = _
      rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun h _ =>
        Integrable.of_bound hF.aestronglyMeasurable K (Filter.Eventually.of_forall hK))]
      exact Finset.sum_congr rfl fun k _ => (hC k U).2.2 F hF K hK
  · intro U V _ _ a ha
    exact hSum (fun k => C k U) (fun k => C k V) _ a ha (fun k => hDiff k U V)

end TiltedIsing.Impl.Reference.Packet7R1
