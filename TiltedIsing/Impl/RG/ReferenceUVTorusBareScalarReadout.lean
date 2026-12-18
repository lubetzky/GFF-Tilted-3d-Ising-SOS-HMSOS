-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVBareTwoSourceCumulant
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarDisplacement
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareIntegratedFourier
import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedSourcePotential
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea
import TiltedIsing.Impl.RG.ReferenceUVTorusBaseChart
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic

/-! # The free scalar coefficient is the actual signed bubble -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

/-- The connected two-density scalar on the quotient torus. -/
@[expose] noncomputable def referenceUV_torusBareDensityPair
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (χ : Fin 2 → Bool) (z w : ReferenceUVSquareTorus L) : ℂ :=
  let E := gaussianCovarianceFunctional (-referenceUV_bandCovariance L hL h (h+(n : ℤ)) M)
  let X := referenceUV_densityOnTorus L hL M (χ 0) z
  let Y := referenceUV_densityOnTorus L hL M (χ 1) w
  E (X*Y) - E X * E Y

private theorem densityPair_on_lift
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (χ : Fin 2 → Bool) (x y : ℝ × ℝ) :
    referenceUV_torusBareDensityPair L hL M h n χ
      (referenceUV_toSquareTorus L x) (referenceUV_toSquareTorus L y) =
      if χ 0 = χ 1 then referenceUV_spatialBubble L hL M h n (χ 0) (y-x) else 0 := by
  have hD (ω : Bool) (x : ℝ × ℝ) :
      referenceUV_densityOnTorus L hL M ω (referenceUV_toSquareTorus L x) =
        referenceUV_positionDensity L hL M ω x := by
    rw [referenceUV_densityOnTorus_lift_eq_positionProbes]
    simp [referenceUV_positionDensity, referenceUV_colourLinear, Module.Basis.constr_apply_fintype,
      psiB, psiW, blackVector, whiteVector]
  unfold referenceUV_torusBareDensityPair
  rw [hD, hD]
  by_cases he : χ 0 = χ 1
  · rw [if_pos he, ← he, referenceUV_connected_positionDensity_eq_spatialBubble,
      ← neg_sub, referenceUV_spatialBubble_even]
  · rw [if_neg he]
    exact referenceUV_freeConnectedDensity_oppositeChiralities L hL M h n (χ 0) (χ 1) he x y

/-- The free density pair depends only on the source displacement. -/
theorem referenceUV_torusBareDensityPair_eq_displacement
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (χ : Fin 2 → Bool) (z w : ReferenceUVSquareTorus L) :
    referenceUV_torusBareDensityPair L hL M h n χ z w =
      referenceUV_torusBareDensityPair L hL M h n χ 0 (w-z) := by
  let x := referenceUV_squareCellLift L z
  let y := referenceUV_squareCellLift L w
  have hx : referenceUV_toSquareTorus L x = z := referenceUV_squareCellLift_quotient L z
  have hy : referenceUV_toSquareTorus L y = w := referenceUV_squareCellLift_quotient L w
  have hd : referenceUV_toSquareTorus L (y-x) = w-z := by
    change referenceUV_toSquareTorus L y - referenceUV_toSquareTorus L x = _
    rw [hx,hy]
  rw [← hx, ← hy, densityPair_on_lift]
  rw [hx,hy,← hd]
  change _ = referenceUV_torusBareDensityPair L hL M h n χ (referenceUV_toSquareTorus L 0)
    (referenceUV_toSquareTorus L (y-x))
  rw [densityPair_on_lift, sub_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The exact normalized readout of the actual pinned (W_{0,2;0}).
The same-chirality contribution is one half of the Wick bubble; the
opposite-chirality free coefficient vanishes. -/
theorem referenceUV_torusBareScalar_displacement_pair
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin 2 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 2)
    (F : ReferenceUVSquareTorus L → ℂ) (hF : Continuous F) :
    let D := referenceUV_torusScalarDisplacement L
    let μ := referenceUV_torusCoefficient (r := 0) L hL v χ α M h n j
    (∫ᵛ z, F z ∂[ContinuousLinearMap.mul ℝ ℂ; μ.map D]) =
      if χ 0 = χ 1 then (2 : ℂ)⁻¹ * referenceUV_spatialBubblePairing L hL M h n (χ 0)
        (F ∘ referenceUV_toSquareTorus L) else 0 := by
  classical
  intro D μ
  let T := ReferenceUVSquareTorus L
  let B := ContinuousLinearMap.mul ℝ ℂ
  haveI : (volume : Measure T).IsAddLeftInvariant := by
    change ((volume : Measure (AddCircle L)).prod volume).IsAddLeftInvariant
    infer_instance
  let R := referenceUV_torusRestoredCoefficient (r := 0) L hL v χ α M h n j
  let u : Finset (Fin (2*0)) := ∅
  let P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace 0 := 0
  let w (z : T × T) := F (z.2-z.1)
  have hw : Continuous w := hF.comp (continuous_snd.sub continuous_fst)
  have H := referenceUV_torusRestoredCoefficient_pair_markedSourcePotential_of_colors (r := 0)
    L hL M h n v hv hev (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) u j P χ w hw
  let χ' : Fin (0+2) → Bool := fun i => Fin.addCases (Fin.elim0 : Fin 0 → Bool) χ i
  have hχ : (fun i : Fin (0+2) => Fin.addCases (Fin.elim0 : Fin 0 → Bool) χ i) = χ := by
    funext i
    fin_cases i <;> rfl
  let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
  let X (z : T × T) (i : Fin 2) := Fin.addCases (motive := fun _ => Algebra
    (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (fun _ : Fin 1 => referenceUV_densityOnTorus L hL M (χ 0) z.1)
    (fun _ : Fin 1 => referenceUV_densityOnTorus L hL M (χ 1) z.2) i
  let K (z : T × T) := gaussianCovarianceJointCumulant C
    (fun i => referenceUV_externalSubstitution P (X z i))
  let c := ((0 : ℕ).factorial : ℂ) * ((0+2 : ℕ).factorial : ℂ)
  let read := ((monomialBasis 0).coord u).toContinuousLinearMap
  have hCoordOne : (monomialBasis 0).coord u (1 : Algebra 0) = 1 := by
    change (monomialBasis 0).coord ∅ (1 : Algebra 0) = 1
    rw [← monomialBasis_empty 0]
    simp
  have htest (a : Fin 0 → Bool × Bool) (z : (Fin 0 ⊕ Fin 0) → ℝ × ℝ) :
      referenceUV_exteriorCoefficientTest u a
        (fun (a : Bool × Bool) y => P (referenceUV_positionFieldVector L hL M a.1 a.2 y))
        (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) z = 1 := by
    simp only [referenceUV_exteriorCoefficientTest, Fintype.prod_empty, one_mul,
      ExteriorAlgebra.ιMulti_zero_apply, hCoordOne]
  have ha (a : Fin 0 → Bool × Bool) : a = α := funext fun i => Fin.elim0 i
  have hWeights (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :
      w (referenceUV_appendedSourcePositions (f := 0) (q := 0) (k := 2) L x 0,
        referenceUV_appendedSourcePositions (f := 0) (q := 0) (k := 2) L x 1) = F (D x) := by
    unfold w D referenceUV_appendedSourcePositions referenceUV_torusScalarDisplacement
    rfl
  have hR : (∫ᵛ x, F (D x) ∂[B; R]) = c⁻¹ * read (∫ z : T × T, w z • K z) := by
    dsimp only at H
    simp only [htest, mul_one, hWeights] at H
    rw [hχ] at H
    change (∑ a : Fin 0 → Bool × Bool, ∫ᵛ x, F (D x) ∂[B;
      referenceUV_torusRestoredCoefficient (r := 0) L hL v χ a M h n j]) = _ at H
    rw [Fintype.sum_eq_single α (fun a h => (h (ha a)).elim)] at H
    refine H.trans ?_
    apply congrArg (fun X : Algebra 0 => c⁻¹ * read X)
    apply integral_congr_ae
    filter_upwards [] with z
    apply congrArg (w z • ·)
    apply congrArg (gaussianCovarianceJointCumulant C)
    funext i
    fin_cases i <;>
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
        X, Fin.addCases_left, Fin.addCases_right] <;> rfl
  have hK : Continuous K := by
    unfold K
    apply referenceUV_gaussianCumulant_continuous_of_words
    intro i
    have hD (ω : Bool) := (referenceUV_externalSubstitution P).toLinearMap.continuous_of_finiteDimensional.comp
      (referenceUV_densityOnTorus_continuous L hL M ω)
    fin_cases i
    · exact (hD (χ 0)).comp continuous_fst
    · exact (hD (χ 1)).comp continuous_snd
  have hKin : Integrable (fun z : T × T => w z • K z) :=
    (hw.smul hK).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpair (z : T × T) : read (K z) = referenceUV_torusBareDensityPair L hL M h n χ z.1 z.2 := by
    change (monomialBasis 0).coord ∅
      (gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution P (X z i))) = _
    rw [referenceUV_bareTwoSourceCumulant_scalar C (X z)]
    rfl
  let G (z : T) := F z * referenceUV_torusBareDensityPair L hL M h n χ 0 z
  have hG : Continuous G :=
    hF.mul ((read.continuous.comp hK).comp (continuous_const.prodMk continuous_id) |>.congr
      (fun z => hpair (0,z)))
  have hzIntegrable : Integrable (fun z : T × T => G (z.2-z.1)) :=
    (hG.comp (continuous_snd.sub continuous_fst)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hCompute : read (∫ z : T × T, w z • K z) = (L : ℂ)^2 * ∫ z, G z := by
    rw [← read.integral_comp_comm hKin]
    change (∫ z : T × T, read (w z • K z)) = _
    have hDraw (z : T × T) : read (K z) = referenceUV_torusBareDensityPair L hL M h n χ 0 (z.2-z.1) :=
      (hpair z).trans (referenceUV_torusBareDensityPair_eq_displacement L hL M h n χ z.1 z.2)
    simp only [map_smul, smul_eq_mul, hDraw, w]
    change (∫ z : T × T, G (z.2-z.1) ∂((volume : Measure T).prod volume)) = _
    rw [integral_prod _ hzIntegrable]
    have hconst (x : T) : (∫ y : T, G (y-x)) = ∫ z, G z := by
      calc
        _ = ∫ y : T, G ((-x)+y) := by
          apply integral_congr_ae
          filter_upwards [] with y
          rw [sub_eq_add_neg, add_comm]
        _ = _ := integral_add_left_eq_self G (-x)
    simp_rw [hconst]
    rw [integral_const, measureReal_def, referenceUV_squareTorus_haarArea L hL,
      ENNReal.toReal_ofReal (by positivity), Complex.real_smul, Complex.ofReal_pow]
  have hMu : IsFiniteMeasure μ.variation :=
    referenceUV_torusCoefficient_finiteVariation (r := 0) L hL v χ α M h n j
  have hRF : IsFiniteMeasure R.variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation (r := 0) L hL v hv χ α M h n j
  have hD : Measurable D := referenceUV_torusScalarDisplacement_measurable L
  obtain ⟨J,hJ⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hInt : μ.Integrable (F ∘ D) :=
    Integrable.of_bound (hF.measurable.comp hD).aestronglyMeasurable J
      (Filter.Eventually.of_forall fun x => hJ _ (Set.mem_univ _))
  have hρ := referenceUV_torusRestoredCoefficient_wrapped_eq_pinned (r := 0) L hL v hv χ α M h n j j
  have hp : R.map D = (L : ℂ)^2 • μ.map D := by
    have hh := congrArg (VectorMeasure.mapGm D) hρ
    change (referenceUV_wrappedCoefficientReanchor L j R).map D = ((L : ℂ)^2 • μ).map D at hh
    rw [referenceUV_torusScalarDisplacement_map_reanchor, VectorMeasure.map_smul] at hh
    exact hh
  have hI : R.Integrable (F ∘ D) :=
    Integrable.of_bound (hF.measurable.comp hD).aestronglyMeasurable J
      (Filter.Eventually.of_forall fun x => hJ _ (Set.mem_univ _))
  rw [← VectorMeasure.integral_map hD hF.measurable.aestronglyMeasurable hI, hp,
    ← Complex.ofReal_pow, referenceUV_pair_real_smul_vectorMeasure, Complex.ofReal_pow, hCompute,
    mul_left_comm c⁻¹] at hR
  have hf : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hL.ne')
  have hmain := mul_left_cancel₀ hf hR
  rw [hmain]
  have hc : c = (2 : ℂ) := by norm_num [c, Nat.factorial]
  rw [hc]
  have hG' : (∫ z : T, G z) = ∫ x in Metric.closedBall (0 : ℝ × ℝ) (L/2),
      F (referenceUV_toSquareTorus L x) * (if χ 0 = χ 1 then referenceUV_spatialBubble L hL M h n (χ 0) x else 0) := by
    have hmp := referenceUV_squareCell_measurePreserving L
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hG.measurable.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [] with x
    change F (referenceUV_toSquareTorus L x) * referenceUV_torusBareDensityPair L hL M h n χ
      (referenceUV_toSquareTorus L 0) (referenceUV_toSquareTorus L x) = _
    rw [densityPair_on_lift, sub_zero]
  rw [hG']
  split_ifs <;> simp [referenceUV_spatialBubblePairing]

end TiltedIsing.Impl.RG
