-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarTaylorJetTransport
public import TiltedIsing.Impl.Reference.SquareChartFirstTrim
import all TiltedIsing.Impl.Reference.PositionTrimLiftAgreement
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Tactic

/-! # Dyadic transport of tested pinned plane Taylor branches -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory Set TiltedIsing.Impl.RG
open scoped BigOperators

/-- The dilation law of a pinned Taylor branch as a signed measure.
The power of one half counts the displacement factors consumed by the
new derivative labels. -/
theorem referencePlanar_taylorJetMeasure_half
    {I : Type*} [Fintype I] (pin : I) {p : ℕ} (derivative : Fin p → I × Fin 2)
    (k : ℕ) (μ : VectorMeasure (I → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let u (x : I → ℝ × ℝ) := fun i => x i - x pin
    let m (x : I → ℝ × ℝ) := ∏ i : Fin p,
      (![ (u x (derivative i).1).1, (u x (derivative i).1).2 ] : Fin 2 → ℝ) (derivative i).2
    Integrable m μ.variation →
    let half := fun x : I → ℝ × ℝ => (1/2 : ℝ) • x
    referencePlanar_p115_taylorJetMeasure k (μ.map half) u m =
      (1/2 : ℝ)^p • (referencePlanar_p115_taylorJetMeasure k μ u m).map half := by
  classical
  intro u m hmInt half
  let E : (I → ℝ × ℝ) ≃ᵐ (I → ℝ × ℝ) :=
    (Homeomorph.smulOfNeZero (1/2 : ℝ) (by norm_num)).toMeasurableEquiv
  have hu : Measurable u :=
    measurable_pi_iff.mpr fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hcoord (i : I) (l : Fin 2) (y : I → ℝ × ℝ) :
      (![ (half y i).1, (half y i).2 ] : Fin 2 → ℝ) l =
        (1/2 : ℝ) * (![ (y i).1, (y i).2 ] : Fin 2 → ℝ) l := by
    fin_cases l <;> rfl
  have hmeas (i : I) (l : Fin 2) :
      Measurable (fun x => (![ (u x i).1, (u x i).2 ] : Fin 2 → ℝ) l) := by
    have h := (measurable_pi_apply i).comp hu
    fin_cases l
    · exact h.fst
    · exact h.snd
  have hm : Measurable m := Finset.measurable_prod _ fun i _ =>
    hmeas (derivative i).1 (derivative i).2
  have hmE (x : I → ℝ × ℝ) : m (E x) = (1/2 : ℝ)^p * m x := by
    have huE : u (E x) = half (u x) := by
      funext i
      exact (smul_sub (1/2 : ℝ) (x i) (x pin)).symm
    dsimp only [m]
    simp only [huE, hcoord, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  let : IsFiniteMeasure (μ.map E).variation := by
    rw [E.measurableEmbedding.variation_map]
    infer_instance
  have hmMap : Integrable m (μ.map E).variation := by
    rw [E.measurableEmbedding.variation_map, integrable_map_equiv]
    change Integrable (fun x => m (E x)) μ.variation
    simpa only [hmE] using hmInt.const_mul ((1/2 : ℝ)^p)
  let : IsFiniteMeasure (referencePlanar_p115_taylorJetMeasure k (μ.map E) u m).variation :=
    finiteVariation_taylorJetMeasure k (μ.map E) u hu m hmMap hm
  let : IsFiniteMeasure (referencePlanar_p115_taylorJetMeasure k μ u m).variation :=
    finiteVariation_taylorJetMeasure k μ u hu m hmInt hm
  ext S hS
  let G := S.indicator (fun _ : I → ℝ × ℝ => (1 : ℂ))
  have hG : Measurable G := measurable_const.indicator hS
  have hB (y : I → ℝ × ℝ) : ‖G y‖ ≤ 1 := by by_cases hy : y ∈ S <;> simp [G, hy]
  have hGhalf : Measurable (fun y => G (half y)) := hG.comp E.measurable
  let B := ContinuousLinearMap.mul ℝ ℂ
  have h : (∫ᵛ y, G y ∂[B; referencePlanar_p115_taylorJetMeasure k (μ.map E) u m]) =
      (1/2 : ℝ)^p • (∫ᵛ y, G (half y) ∂[B; referencePlanar_p115_taylorJetMeasure k μ u m]) := by
    rw [referencePlanar_p115_taylorJetMeasure_pair k (μ.map E) u hu m hm hmMap G hG 1 hB,
      referencePlanar_p115_taylorJetMeasure_pair k μ u hu m hm hmInt _ hGhalf 1 (fun y => hB (half y)),
      VectorMeasure.integral_map_equiv, ← VectorMeasure.integral_fun_smul]
    congr 1
    funext x
    have huE : u (E x) = half (u x) := by
      funext i
      exact (smul_sub (1/2 : ℝ) (x i) (x pin)).symm
    rw [hmE, huE, mul_smul]
    congr 2
    apply integral_congr_ae
    filter_upwards [] with t
    rw [show t • half (u x) = half (t • u x) from smul_comm _ _ _]
  have hfun : (fun y => G (half y)) = (half ⁻¹' S).indicator (fun _ => (1 : ℂ)) := by
    funext x
    by_cases hx : half x ∈ S <;> simp [G, hx]
  rw [hfun] at h
  have hpre : MeasurableSet (half ⁻¹' S) := E.measurable hS
  have hhalf : Measurable half := E.measurable
  rw [VectorMeasure.smul_apply, VectorMeasure.map_apply _ hhalf hS]
  change referencePlanar_p115_taylorJetMeasure k (μ.map E) u m S = _
  simpa only [G, B, VectorMeasure.integral_indicator_const _ hS,
    VectorMeasure.integral_indicator_const _ hpre, ContinuousLinearMap.mul_apply', one_mul] using h

/-- The ordinary quartic and the marked bilinear use this same first
Taylor branch, with a field pin or a source pin respectively. -/
theorem nativePositionFirstTaylorRow_plane_half
    {f m : ℕ} (pin : Fin f ⊕ Fin m) (i : Fin f × Fin 2)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hInt : Integrable (fun x =>
      (![ (x (.inl i.1) - x pin).1, (x (.inl i.1) - x pin).2 ] : Fin 2 → ℝ) i.2)
      U.variation) :
    let half := fun x : (Fin f ⊕ Fin m) → ℝ × ℝ => (1/2 : ℝ) • x
    nativePositionFirstTaylorRow (referenceUV_reanchor pin) (U.map half) i =
      (1/2 : ℝ) • (nativePositionFirstTaylorRow (referenceUV_reanchor pin) U i).map half := by
  have h := referencePlanar_taylorJetMeasure_half pin
    (fun _ : Fin 1 => (Sum.inl i.1, i.2)) 0 U (by simpa only [Fin.prod_univ_one] using hInt)
  simp only [nativePositionFirstTaylorRow]
  unfold referenceUV_reanchor
  simpa only [Fin.prod_univ_one, pow_one] using h

end TiltedIsing.Impl.Reference.Packet7R1
