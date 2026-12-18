-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellTrim
import TiltedIsing.Impl.Reference.PlaneTrimEngineering
import all TiltedIsing.Impl.Reference.PlaneQuadraticDilation
import all TiltedIsing.Impl.Reference.PositionTrimLiftAgreement
import Mathlib.Tactic

/-! # Spatial inversion of signed plane Taylor branches -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory Set TiltedIsing.Impl.RG
open scoped BigOperators

local notation "Quad" => ((Fin 2 ⊕ Fin 0) → ℝ × ℝ)
local notation "pin" => (Sum.inl 0 : Fin 2 ⊕ Fin 0)
local notation "moving" => (Sum.inl 1 : Fin 2 ⊕ Fin 0)

private theorem taylorJetMeasure_scale (a : ℝ) (ha : a ≠ 0)
    {I : Type*} [Fintype I] (anchor : I) {p : ℕ} (derivative : Fin p → I × Fin 2)
    (k : ℕ) (μ : VectorMeasure (I → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let u (x : I → ℝ × ℝ) := fun i => x i - x anchor
    let m (x : I → ℝ × ℝ) := ∏ i : Fin p,
      (![ (u x (derivative i).1).1, (u x (derivative i).1).2 ] : Fin 2 → ℝ) (derivative i).2
    Integrable m μ.variation →
    let scale := fun x : I → ℝ × ℝ => a • x
    referencePlanar_p115_taylorJetMeasure k (μ.map scale) u m =
      a^p • (referencePlanar_p115_taylorJetMeasure k μ u m).map scale := by
  classical
  intro u m hmInt scale
  let E : (I → ℝ × ℝ) ≃ᵐ (I → ℝ × ℝ) :=
    (Homeomorph.smulOfNeZero a ha).toMeasurableEquiv
  have hu : Measurable u :=
    measurable_pi_iff.mpr fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hcoord (i : I) (l : Fin 2) (y : I → ℝ × ℝ) :
      (![ (scale y i).1, (scale y i).2 ] : Fin 2 → ℝ) l =
        a * (![ (y i).1, (y i).2 ] : Fin 2 → ℝ) l := by
    fin_cases l <;> rfl
  have hmeas (i : I) (l : Fin 2) :
      Measurable (fun x => (![ (u x i).1, (u x i).2 ] : Fin 2 → ℝ) l) := by
    have h := (measurable_pi_apply i).comp hu
    fin_cases l
    · exact h.fst
    · exact h.snd
  have hm : Measurable m := Finset.measurable_prod _ fun i _ =>
    hmeas (derivative i).1 (derivative i).2
  have hmE (x : I → ℝ × ℝ) : m (E x) = a^p * m x := by
    have huE : u (E x) = scale (u x) := by
      funext i
      exact (smul_sub a (x i) (x anchor)).symm
    dsimp only [m]
    simp only [huE, hcoord, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  let : IsFiniteMeasure (μ.map E).variation := by
    rw [E.measurableEmbedding.variation_map]
    infer_instance
  have hmMap : Integrable m (μ.map E).variation := by
    rw [E.measurableEmbedding.variation_map, integrable_map_equiv]
    change Integrable (fun x => m (E x)) μ.variation
    simpa only [hmE] using hmInt.const_mul (a^p)
  let : IsFiniteMeasure (referencePlanar_p115_taylorJetMeasure k (μ.map E) u m).variation :=
    finiteVariation_taylorJetMeasure k (μ.map E) u hu m hmMap hm
  let : IsFiniteMeasure (referencePlanar_p115_taylorJetMeasure k μ u m).variation :=
    finiteVariation_taylorJetMeasure k μ u hu m hmInt hm
  ext S hS
  let G := S.indicator (fun _ : I → ℝ × ℝ => (1 : ℂ))
  have hG : Measurable G := measurable_const.indicator hS
  have hB (y : I → ℝ × ℝ) : ‖G y‖ ≤ 1 := by by_cases hy : y ∈ S <;> simp [G, hy]
  have hGscale : Measurable (fun y => G (scale y)) := hG.comp E.measurable
  let B := ContinuousLinearMap.mul ℝ ℂ
  have h : (∫ᵛ y, G y ∂[B; referencePlanar_p115_taylorJetMeasure k (μ.map E) u m]) =
      a^p • (∫ᵛ y, G (scale y) ∂[B; referencePlanar_p115_taylorJetMeasure k μ u m]) := by
    rw [referencePlanar_p115_taylorJetMeasure_pair k (μ.map E) u hu m hm hmMap G hG 1 hB,
      referencePlanar_p115_taylorJetMeasure_pair k μ u hu m hm hmInt _ hGscale 1 (fun y => hB (scale y)),
      VectorMeasure.integral_map_equiv, ← VectorMeasure.integral_fun_smul]
    congr 1
    funext x
    have huE : u (E x) = scale (u x) := by
      funext i
      exact (smul_sub a (x i) (x anchor)).symm
    rw [hmE, huE, mul_smul]
    congr 2
    apply integral_congr_ae
    filter_upwards [] with t
    rw [show t • scale (u x) = scale (t • u x) from smul_comm _ _ _]
  have hfun : (fun y => G (scale y)) = (scale ⁻¹' S).indicator (fun _ => (1 : ℂ)) := by
    funext x
    by_cases hx : scale x ∈ S <;> simp [G, hx]
  rw [hfun] at h
  have hpre : MeasurableSet (scale ⁻¹' S) := E.measurable hS
  have hscale : Measurable scale := E.measurable
  rw [smul_apply, VectorMeasure.map_apply _ hscale hS]
  change referencePlanar_p115_taylorJetMeasure k (μ.map E) u m S = _
  simpa only [G, B, VectorMeasure.integral_indicator_const _ hS,
    VectorMeasure.integral_indicator_const _ hpre, ContinuousLinearMap.mul_apply', one_mul] using h

/-- The ordinary quartic and the marked bilinear use this same first
Taylor branch, with a field anchor or a source anchor respectively. -/
private theorem firstTaylorRow_plane_scale (a : ℝ) (ha : a ≠ 0)
    {f m : ℕ} (anchor : Fin f ⊕ Fin m) (i : Fin f × Fin 2)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hInt : Integrable (fun x =>
      (![ (x (.inl i.1) - x anchor).1, (x (.inl i.1) - x anchor).2 ] : Fin 2 → ℝ) i.2)
      U.variation) :
    let scale := fun x : (Fin f ⊕ Fin m) → ℝ × ℝ => a • x
    nativePositionFirstTaylorRow (referenceUV_reanchor anchor) (U.map scale) i =
      a • (nativePositionFirstTaylorRow (referenceUV_reanchor anchor) U i).map scale := by
  have h := taylorJetMeasure_scale a ha anchor
    (fun _ : Fin 1 => (Sum.inl i.1, i.2)) 0 U (by simpa only [Fin.prod_univ_one] using hInt)
  simp only [nativePositionFirstTaylorRow]
  unfold referenceUV_reanchor
  simpa only [Fin.prod_univ_one, pow_one] using h

private theorem quadraticTaylorRowP_scale (a : ℝ) (ha : a ≠ 0)
    {p : ℕ} (dirs : Fin p → Fin 2) (k : ℕ)
    (U : VectorMeasure Quad ℂ) [IsFiniteMeasure U.variation]
    (hInt : Integrable (fun x => ∏ i : Fin p,
      nativePositionQuadraticComponent (x moving - x pin) (dirs i)) U.variation) :
    let scale := fun x : Quad => a • x
    let moment := fun v => ∏ i : Fin p, nativePositionQuadraticComponent v (dirs i)
    nativePositionQuadraticTaylorRowP k moment (U.map scale) =
      a^p • (nativePositionQuadraticTaylorRowP k moment U).map scale := by
  intro scale moment
  let E : Quad ≃ᵐ Quad :=
    (Homeomorph.smulOfNeZero a ha).toMeasurableEquiv
  let : IsFiniteMeasure (U.map scale).variation := by
    change IsFiniteMeasure (U.map E).variation
    rw [E.measurableEmbedding.variation_map]
    infer_instance
  have hm : Measurable moment := Finset.measurable_prod _ fun i _ => by
    generalize dirs i = c
    fin_cases c
    · exact measurable_fst
    · exact measurable_snd
  have hInt' : Integrable (fun x => moment (referenceUV_reanchor pin x moving))
      (U.map scale).variation := by
    change Integrable _ (U.map E).variation
    rw [E.measurableEmbedding.variation_map, integrable_map_equiv]
    convert hInt.const_mul (a^p) using 1
    funext x
    change (∏ i : Fin p, nativePositionQuadraticComponent
      (a • x moving - a • x pin) (dirs i)) =
        a^p * ∏ i : Fin p, nativePositionQuadraticComponent (x moving - x pin) (dirs i)
    rw [← smul_sub]
    have hcoord (v : ℝ × ℝ) (c : Fin 2) :
        nativePositionQuadraticComponent (a • v) c =
          a * nativePositionQuadraticComponent v c := by
      fin_cases c <;> rfl
    simp only [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [quadraticTaylorRowP_eq_pinned k moment hm _ hInt',
    quadraticTaylorRowP_eq_pinned k moment hm U hInt]
  exact taylorJetMeasure_scale a ha pin (fun i => (moving, dirs i)) k U hInt

private theorem trimMeasure_scale (a : ℝ) (ha : a ≠ 0) {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hLin : ∀ (anchor : Fin f ⊕ Fin m) (i : Fin f) (a : Fin 2),
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x anchor) a) U.variation)
    (hQuad : ∀ (anchor : Fin f ⊕ Fin m) (i : Fin f) (a b : Fin 2),
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x anchor) a *
        nativePositionQuadraticComponent (x (.inl i) - x anchor) b) U.variation)
    (branch : trim.Branch) :
    let scale := fun x : (Fin f ⊕ Fin m) → ℝ × ℝ => a • x
    trim.measure nativePositionTrimGeometryP (U.map scale) branch =
      a^(ordinaryJetOrder (trim.directions branch) - ordinaryJetOrder dirs) •
        (trim.measure nativePositionTrimGeometryP U branch).map scale := by
  intro scale
  cases trim with
  | keep h =>
    simp [NativePositionTrim.measure, NativePositionTrim.directions]
  | quadratic hf hm h =>
    subst f m
    let b : Fin 2 × Fin 2 := branch
    have hOrder : ordinaryJetOrder (nativeSquareQuadraticDirs b) - ordinaryJetOrder dirs = 2 := by
      rw [h]
      simp [ordinaryJetOrder, Fin.sum_univ_two, nativeSquareQuadraticDirs]
    let mom (v : ℝ × ℝ) := nativePositionQuadraticComponent v b.1 *
      nativePositionQuadraticComponent v b.2
    change nativePositionQuadraticTaylorRowP 1 mom (U.map scale) =
      a^(ordinaryJetOrder (nativeSquareQuadraticDirs b) - ordinaryJetOrder dirs) •
        (nativePositionQuadraticTaylorRowP 1 mom U).map scale
    rw [hOrder]
    have hInt := hQuad (.inl 0) 1 b.1 b.2
    simpa only [mom, scale, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      quadraticTaylorRowP_scale a ha (![b.1,b.2]) 1 U
        (by simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hInt)
  | slope hf hm h =>
    subst f m
    let b : Fin 2 := branch
    have hOrder :
        ordinaryJetOrder (nativeSquareQuadraticSlopeDirs (dirs 0) (dirs 1) b) -
          ordinaryJetOrder dirs = 1 := by
      simp [ordinaryJetOrder, Fin.sum_univ_two, nativeSquareQuadraticSlopeDirs]
      omega
    let mom (v : ℝ × ℝ) := nativePositionQuadraticComponent v b
    change nativePositionQuadraticTaylorRowP 0 mom (U.map scale) =
      a^(ordinaryJetOrder (nativeSquareQuadraticSlopeDirs (dirs 0) (dirs 1) b) -
        ordinaryJetOrder dirs) • (nativePositionQuadraticTaylorRowP 0 mom U).map scale
    rw [hOrder]
    simpa only [mom, scale, Fin.prod_univ_one] using quadraticTaylorRowP_scale a ha
      (fun _ : Fin 1 => b) 0 U (by simpa only [Fin.prod_univ_one] using hLin (.inl 0) 1 b)
  | quartic hf _ h =>
    let anchor : Fin f ⊕ Fin m := .inl (Fin.cast hf.symm 0)
    let b : Fin f × Fin 2 := branch
    have hOrder : ordinaryJetOrder (nativeSquareFirstTrimDirs b) - ordinaryJetOrder dirs = 1 := by
      classical
      rw [h]
      simp [ordinaryJetOrder, nativeSquareFirstTrimDirs, apply_ite]
    change nativePositionFirstTaylorRow (referenceUV_reanchor anchor) (U.map scale) b =
      a^(ordinaryJetOrder (nativeSquareFirstTrimDirs b) - ordinaryJetOrder dirs) •
        (nativePositionFirstTaylorRow (referenceUV_reanchor anchor) U b).map scale
    rw [hOrder, pow_one]
    exact firstTaylorRow_plane_scale a ha anchor b U (hLin anchor b.1 b.2)
  | marked _ hm h =>
    let anchor : Fin f ⊕ Fin m := .inr (Fin.cast hm.symm 0)
    let b : Fin f × Fin 2 := branch
    have hOrder : ordinaryJetOrder (nativeSquareFirstTrimDirs b) - ordinaryJetOrder dirs = 1 := by
      classical
      rw [h]
      simp [ordinaryJetOrder, nativeSquareFirstTrimDirs, apply_ite]
    change nativePositionFirstTaylorRow (referenceUV_reanchor anchor) (U.map scale) b =
      a^(ordinaryJetOrder (nativeSquareFirstTrimDirs b) - ordinaryJetOrder dirs) •
        (nativePositionFirstTaylorRow (referenceUV_reanchor anchor) U b).map scale
    rw [hOrder, pow_one]
    exact firstTaylorRow_plane_scale a ha anchor b U (hLin anchor b.1 b.2)

/-- Inverting the plane positions in a Taylor branch spends one sign
for each derivative added by the trim. -/
theorem NativePositionTrim.measure_plane_map_inversion
    {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hLin : ∀ (p : Fin f ⊕ Fin m) (i : Fin f) (c : Fin 2),
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x p) c) U.variation)
    (hQuad : ∀ (p : Fin f ⊕ Fin m) (i : Fin f) (c d : Fin 2),
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x p) c *
        nativePositionQuadraticComponent (x (.inl i) - x p) d) U.variation)
    (b : trim.Branch) :
    trim.measure nativePositionTrimGeometryP (U.map Neg.neg) b =
      (-1 : ℝ)^(ordinaryJetOrder (trim.directions b) - ordinaryJetOrder dirs) •
        (trim.measure nativePositionTrimGeometryP U b).map Neg.neg := by
  simpa only [neg_one_smul] using trimMeasure_scale (-1) (by norm_num) trim U hLin hQuad b

/-- An inversion phase on the incoming plane measure passes to each
trimmed branch with the sign of the derivatives added on that branch. -/
theorem NativePositionTrim.measure_plane_inversion_of_phase
    {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hLin : ∀ (p : Fin f ⊕ Fin m) (i : Fin f) (c : Fin 2),
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x p) c) U.variation)
    (hQuad : ∀ (p : Fin f ⊕ Fin m) (i : Fin f) (c d : Fin 2),
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x p) c *
        nativePositionQuadraticComponent (x (.inl i) - x p) d) U.variation)
    (b : trim.Branch) {a : ℝ} (hU : U.map Neg.neg = a • U) :
    (trim.measure nativePositionTrimGeometryP U b).map Neg.neg =
      (a * (-1 : ℝ)^(ordinaryJetOrder (trim.directions b) - ordinaryJetOrder dirs)) •
        trim.measure nativePositionTrimGeometryP U b := by
  let n := ordinaryJetOrder (trim.directions b) - ordinaryJetOrder dirs
  have h := trim.measure_plane_map_inversion U hLin hQuad b
  rw [hU, trim.measure_plane_real_smul U hLin hQuad b] at h
  change a • _ = (-1 : ℝ)^n • _ at h
  have hn : (-1 : ℝ)^n * (-1 : ℝ)^n = 1 := by
    rw [← mul_pow]
    norm_num
  have h' := congrArg (fun V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ => (-1 : ℝ)^n • V) h
  simpa only [smul_smul, hn, one_smul, mul_comm ((-1 : ℝ)^n) a] using h'.symm

end TiltedIsing.Impl.Reference.Packet7R1
