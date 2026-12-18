-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTaylorDilation
public import TiltedIsing.Impl.Reference.SquareChartQuadraticTrim
import all TiltedIsing.Impl.Reference.PositionPlaneQuadraticMass
import all TiltedIsing.Impl.Reference.PositionTrimLiftAgreement
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Tactic

/-! # Dyadic transport of the plane quadratic Taylor branches -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.RG
open scoped BigOperators

local notation "Quad" => ((Fin 2 ⊕ Fin 0) → ℝ × ℝ)
local notation "pin" => (Sum.inl 0 : Fin 2 ⊕ Fin 0)
local notation "moving" => (Sum.inl 1 : Fin 2 ⊕ Fin 0)

/-- The single moving field of a quadratic plane branch gives the same
signed measure as the Taylor segment in the full pinned tuple. -/
private theorem quadraticTaylorRowP_eq_pinned
    (k : ℕ) (moment : (ℝ × ℝ) → ℝ) (hm : Measurable moment)
    (U : VectorMeasure Quad ℂ) [IsFiniteMeasure U.variation]
    (hInt : Integrable (fun x => moment (referenceUV_reanchor pin x moving)) U.variation) :
    nativePositionQuadraticTaylorRowP k moment U =
      referencePlanar_p115_taylorJetMeasure k U (referenceUV_reanchor pin)
        (fun x => moment (referenceUV_reanchor pin x moving)) := by
  let u : Quad → Quad := referenceUV_reanchor pin
  let d (x : Quad) := x moving
  have hu : Measurable u := referenceUV_reanchor_measurable pin
  have hd : Measurable d := measurable_pi_apply _
  let η := U.map u
  let a := moment ∘ d
  have hη : η.variation ≤ U.variation.map u := VectorMeasure.variation_map_le
  let : IsFiniteMeasure η.variation := isFiniteMeasure_of_le _ hη
  have ha : Measurable a := hm.comp hd
  have hA : Integrable a η.variation :=
    (VectorMeasure.Integrable.map (μ := U) ha.aestronglyMeasurable hInt)
  let ν := referencePlanar_p115_taylorJetMeasure k η d a
  let ν' := referencePlanar_p115_taylorJetMeasure k U u (a ∘ u)
  let : IsFiniteMeasure ν.variation := finiteVariation_taylorJetMeasure k η d hd a hA ha
  let : IsFiniteMeasure ν'.variation :=
    finiteVariation_taylorJetMeasure k U u hu (a ∘ u) hInt (ha.comp hu)
  change ν.map nativeQuadraticJetPin = ν'
  ext S hS
  let B := ContinuousLinearMap.mul ℝ ℂ
  let G := S.indicator (fun _ : Quad => (1 : ℂ))
  have hG : Measurable G := measurable_const.indicator hS
  have hBound (y : Quad) : ‖G y‖ ≤ 1 := by by_cases hy : y ∈ S <;> simp [G, hy]
  let pinJet := nativeQuadraticJetPin
  have hPin : Measurable pinJet := measurable_quadraticJetPin
  let J := Set.Ioc (0 : ℝ) 1
  let F (x : Quad) := a x • ∫ t in J, (1 - t)^k • G (pinJet (t • d x))
  have hF : Measurable F := by
    have hq : Measurable (fun p : Quad × ℝ => (1 - p.2)^k • G (pinJet (p.2 • d p.1))) :=
      ((measurable_const.sub measurable_snd).pow_const k).smul
        (hG.comp (hPin.comp (measurable_snd.smul (hd.comp measurable_fst))))
    exact ha.smul (hq.stronglyMeasurable.integral_prod_right').measurable
  have hFI : Integrable (F ∘ u) U.variation := by
    apply hInt.norm.mono' (hF.comp hu).aestronglyMeasurable
    filter_upwards [] with x
    change ‖F (u x)‖ ≤ ‖a (u x)‖
    rw [show ‖F (u x)‖ = ‖a (u x)‖ *
      ‖∫ t in J, (1 - t)^k • G (pinJet (t • d (u x)))‖ by exact norm_smul _ _]
    apply mul_le_of_le_one_right (norm_nonneg _)
    refine norm_setIntegral_le_of_norm_le_const (C := 1) (by simp [J]) ?_ |>.trans ?_
    · intro t ht
      have ht' : 0 ≤ 1 - t ∧ 1 - t ≤ 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht'.1 _)]
      simpa only [one_mul] using
        (mul_le_mul (pow_le_one₀ ht'.1 ht'.2) (hBound _) (norm_nonneg _) (zero_le_one' ℝ))
    · simp [J, Measure.real, Real.volume_Ioc]
  have hEq :
      (∫ᵛ y, G (pinJet y) ∂[B; ν]) = (∫ᵛ y, G y ∂[B; ν']) := by
    dsimp only [ν, ν', B]
    rw [referencePlanar_p115_taylorJetMeasure_pair k η d hd a ha hA (fun y => G (pinJet y)) (hG.comp hPin) 1
        (fun y => hBound (pinJet y)),
      referencePlanar_p115_taylorJetMeasure_pair k U u hu _ (ha.comp hu) hInt G hG 1 hBound]
    change (∫ᵛ x, F x ∂[B; U.map u]) = _
    rw [VectorMeasure.integral_map hu hF.aestronglyMeasurable hFI]
    congr 1
    funext x
    dsimp only [F]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    change (1 - t)^k • G (nativeQuadraticJetPin (t • d (u x))) =
      (1 - t)^k • G (t • u x)
    rw [quadraticJetPin_smul, quadraticJetPin_displacement]
  have hgpre : (fun y => G (pinJet y)) = (pinJet ⁻¹' S).indicator (fun _ => (1 : ℂ)) := by
    funext y
    by_cases hy : pinJet y ∈ S <;> simp [G, hy]
  rw [hgpre] at hEq
  rw [VectorMeasure.map_apply _ hPin hS]
  simpa only [G, B, VectorMeasure.integral_indicator_const _ hS,
    VectorMeasure.integral_indicator_const _ (hPin hS),
    ContinuousLinearMap.mul_apply', one_mul] using hEq

/-- When all the displacement components use the moving field, their
homogeneity gives the dilation factors for the slope and quadratic branches. -/
theorem nativePositionQuadraticTaylorRowP_half
    {p : ℕ} (dirs : Fin p → Fin 2) (k : ℕ)
    (U : VectorMeasure Quad ℂ) [IsFiniteMeasure U.variation]
    (hInt : Integrable (fun x => ∏ i : Fin p,
      nativePositionQuadraticComponent (x moving - x pin) (dirs i)) U.variation) :
    let half := fun x : Quad => (1/2 : ℝ) • x
    let moment := fun v => ∏ i : Fin p, nativePositionQuadraticComponent v (dirs i)
    nativePositionQuadraticTaylorRowP k moment (U.map half) =
      (1/2 : ℝ)^p • (nativePositionQuadraticTaylorRowP k moment U).map half := by
  intro half moment
  let E : Quad ≃ᵐ Quad :=
    (Homeomorph.smulOfNeZero (1/2 : ℝ) (by norm_num)).toMeasurableEquiv
  let : IsFiniteMeasure (U.map half).variation := by
    change IsFiniteMeasure (U.map E).variation
    rw [E.measurableEmbedding.variation_map]
    infer_instance
  have hm : Measurable moment := Finset.measurable_prod _ fun i _ => by
    generalize dirs i = a
    fin_cases a
    · exact measurable_fst
    · exact measurable_snd
  have hInt' : Integrable (fun x => moment (referenceUV_reanchor pin x moving))
      (U.map half).variation := by
    change Integrable _ (U.map E).variation
    rw [E.measurableEmbedding.variation_map, integrable_map_equiv]
    convert hInt.const_mul ((1/2 : ℝ)^p) using 1
    funext x
    change (∏ i : Fin p, nativePositionQuadraticComponent
      ((1/2 : ℝ) • x moving - (1/2 : ℝ) • x pin) (dirs i)) =
        (1/2 : ℝ)^p * ∏ i : Fin p, nativePositionQuadraticComponent (x moving - x pin) (dirs i)
    rw [← smul_sub]
    have hcoord (v : ℝ × ℝ) (a : Fin 2) :
        nativePositionQuadraticComponent ((1/2 : ℝ) • v) a =
          (1/2 : ℝ) * nativePositionQuadraticComponent v a := by
      fin_cases a <;> rfl
    simp only [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [quadraticTaylorRowP_eq_pinned k moment hm _ hInt',
    quadraticTaylorRowP_eq_pinned k moment hm U hInt]
  exact referencePlanar_taylorJetMeasure_half pin (fun i => (moving, dirs i)) k U hInt

end TiltedIsing.Impl.Reference.Packet7R1
