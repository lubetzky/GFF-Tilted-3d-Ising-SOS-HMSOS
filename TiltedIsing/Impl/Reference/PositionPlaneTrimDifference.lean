-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneSizeStep
import all TiltedIsing.Impl.Reference.PositionQuadraticTrimVariation
import TiltedIsing.Impl.Reference.LabelledTrimDifference
import TiltedIsing.Impl.Reference.SmallDiscCarry
import Mathlib.Tactic

/-! # The plane Taylor trim of a signed difference -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

private theorem positionPlaneFirstTaylorRow_sub {f m : ℕ}
    (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ) (pin : Fin f ⊕ Fin m)
    (U V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂U.variation) < ⊤)
    (hV : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂V.variation) < ⊤)
    (b : Fin f × Fin 2) :
    nativePositionFirstTaylorRow (referenceUV_reanchor pin) (U - V) b =
      nativePositionFirstTaylorRow (referenceUV_reanchor pin) U b -
      nativePositionFirstTaylorRow (referenceUV_reanchor pin) V b := by
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  let v : X → X := referenceUV_reanchor pin
  let d (x : X) := nativePositionQuadraticComponent (v x (.inl b.1)) b.2
  have hv : Measurable v := referenceUV_reanchor_measurable pin
  have hd : Measurable d := by
    have h := (measurable_pi_apply (Sum.inl b.1 : Fin f ⊕ Fin m)).comp hv
    obtain ⟨_, a⟩ := b
    fin_cases a
    · exact h.fst
    · exact h.snd
  letI : Nonempty (Fin f ⊕ Fin m) := ⟨pin⟩
  have hint (Z : VectorMeasure X ℂ)
      (hZ : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂Z.variation) < ⊤) :
      Integrable d Z.variation := by
    let weight (x : X) := referencePlanar_steinerWeight κ (R • x)
    let C := ENNReal.ofReal (R⁻¹ * nativePositionPlaneTrimCost κ 1)
    have hw : Measurable weight :=
      (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul R)
    have hD (x : X) : ‖d x‖ₑ ≤ C * weight x := by
      have hcoord : ‖d x‖ ≤ ‖v x (.inl b.1)‖ := by
        obtain ⟨_, a⟩ := b
        fin_cases a
        · exact norm_fst_le _
        · exact norm_snd_le _
      have hOne := referencePlanar_steinerWeight_one_le κ hκ.le ((R/2) • v x)
      have hDisp := nativePositionPlaneDisplacement_weight_le R κ hR hκ pin (.inl b.1) 1 x
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal hcoord).trans
        ((le_mul_of_one_le_right' hOne).trans (by
          simpa only [C, weight, v, nativePositionPlaneTrimCost, if_neg (by decide : (1 : ℕ) ≠ 0),
            pow_one] using hDisp))
    refine ⟨hd.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    refine (lintegral_mono hD).trans_lt ?_
    rw [lintegral_const_mul _ hw]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZ
  unfold nativePositionFirstTaylorRow
  exact nativeLabelledTaylorJetMeasure_sub 0 U V v hv d hd (hint U hU) (hint V hV)

private theorem norm_positionPlaneComponent_le (i : Fin 2) (v : ℝ × ℝ) :
    ‖nativePositionQuadraticComponent v i‖ ≤ ‖v‖ := by
  fin_cases i
  · exact norm_fst_le _
  · exact norm_snd_le _

private theorem measurable_positionPlaneComponent (i : Fin 2) :
    Measurable (fun v => nativePositionQuadraticComponent v i) := by
  fin_cases i
  · exact measurable_fst
  · exact measurable_snd

/-- Taking the plane Taylor branch commutes with a signed difference
on inputs with finite weighted spatial variation. -/
theorem NativePositionTrim.plane_measure_sub_of_weighted
    {f m : ℕ} {dirs : Fin f → List (Fin 2)} (tr : NativePositionTrim f m dirs)
    (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ)
    (U V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂U.variation) < ⊤)
    (hV : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂V.variation) < ⊤)
    (branch : tr.Branch) :
    tr.measure nativePositionTrimGeometryP (U - V) branch =
      tr.measure nativePositionTrimGeometryP U branch - tr.measure nativePositionTrimGeometryP V branch := by
  cases tr with
  | keep => rfl
  | quadratic hf hm _ =>
    subst f m
    refine quadraticRow_plane_sub R κ hR hκ 1 2
      (fun v => nativePositionQuadraticComponent v branch.1 * nativePositionQuadraticComponent v branch.2)
      ((measurable_positionPlaneComponent branch.1).mul (measurable_positionPlaneComponent branch.2))
      (fun v => ?_) U V hU hV
    rw [norm_mul, pow_two]
    exact mul_le_mul (norm_positionPlaneComponent_le _ _) (norm_positionPlaneComponent_le _ _)
      (norm_nonneg _) (norm_nonneg _)
  | slope hf hm _ =>
    subst f m
    exact quadraticRow_plane_sub R κ hR hκ 0 1 _ (measurable_positionPlaneComponent branch)
      (fun v => by simpa only [pow_one] using norm_positionPlaneComponent_le branch v) U V hU hV
  | quartic hf _ _ =>
    subst f
    exact positionPlaneFirstTaylorRow_sub R κ hR hκ (.inl (0 : Fin 4)) U V hU hV branch
  | marked _ hm _ =>
    subst m
    exact positionPlaneFirstTaylorRow_sub R κ hR hκ (.inr (0 : Fin 1)) U V hU hV branch

/-- When the relevant incoming words agree, the small-disc plane carry
costs at most `51/100` of the signed irrelevant difference mass.
The field divisor and the scale are common to both inputs. -/
theorem nativePositionShellRowsP_ordinaryCarry_difference_le
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I) (contacts : NativePositionWordLabels C)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (U V : NativePositionWords labels) (a : ∀ m, C m → ℂ) :
    let R := ((2 : ℝ)^j)⁻¹
    let new := nativePositionShellWordLabels labels contacts
    let rows := nativePositionShellRowsP labels contacts D g j
    ‖((packet7C3NativeOrdinaryHistory D g).normalization j)⁻¹‖ ≤ 201/200 →
    (∀ l, ¬ NativePositionIrrelevantLabel labels 0 l → U 0 l = V 0 l) →
    (∑' l : I 0, ∑' b, nativePositionPlaneLabelMass κ ρ (R/2)
      (new.directions 0 (.carry l b)) (rows U a 0 (.carry l b) - rows V a 0 (.carry l b))) ≤
        (51/100 : ℝ≥0∞) * nativePositionPlaneIrrelevantMass labels κ ρ R 0 (U - V) := by
  intro R new rows hDiv hRelevant
  have hR : 0 < R := by dsimp [R]; positivity
  unfold nativePositionPlaneIrrelevantMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro l
  let tr := nativePositionCarryTrim labels l
  let ζ := (packet7C3NativeOrdinaryHistory D g).normalization j
  let c := ζ⁻¹ ^ (labels.degree 0 l / 2)
  change (∑' b : tr.Branch, nativePositionPlaneLabelMass κ ρ (R/2) (tr.directions b)
    (c • tr.measure nativePositionTrimGeometryP (1 ^ (labels.degree 0 l / 2) • U 0 l) b -
      c • tr.measure nativePositionTrimGeometryP (1 ^ (labels.degree 0 l / 2) • V 0 l) b)) ≤ _
  simp only [one_pow, one_smul, ← smul_sub]
  by_cases hl : NativePositionIrrelevantLabel labels 0 l
  · simp only [if_pos hl]
    have hKeep : tr = .keep hl := by
      cases tr <;> first | rfl | (unfold NativePositionIrrelevantLabel at hl; omega)
    have h := nativePositionPlaneIrrelevantCarry_mass_le_of_smallDisc
      (I := Unit) (f := fun _ => labels.degree 0 l) (m := (0 : Fin 2).val) (dirs := fun _ => labels.directions 0 l)
      (fun _ => labels.positive 0 l) (fun _ => labels.even 0 l) (fun _ => hl)
      κ ρ R hκ hρ hR 1 ζ (by simpa only [mul_one] using hDiv)
      (fun _ => U 0 l - V 0 l)
    dsimp only at h
    unfold nativeJetPlaneFamilyMass at h
    rw [ENNReal.tsum_sigma', tsum_fintype (f := fun _ : Unit => _), Fintype.sum_unique] at h
    rw [tsum_fintype (f := fun _ : Unit => _), Fintype.sum_unique] at h
    rw [hKeep]
    simpa only [c, NativePositionTrim.measure, one_pow, one_smul, nativePositionTrimFamily,
      nativePositionPlaneLabelMass, Pi.sub_apply] using h
  · simp [hl, hRelevant l hl, nativePositionPlaneLabelMass, VectorMeasure.variation_zero]

end TiltedIsing.Impl.Reference.Packet7R1
