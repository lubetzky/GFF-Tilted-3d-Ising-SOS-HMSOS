-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopBubble
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopMarkedTrace
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarDisplacement
import all TiltedIsing.Impl.Reference.NativeUVInputC3BareIntegratedLog
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.Reference.NativeUVInputC3TopPinnedReadout
import TiltedIsing.Impl.RG.ReferenceUVBareTwoSourceCumulant
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea
import TiltedIsing.Impl.RG.ReferenceUVTorusBaseChart
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic

/-! # The transported free scalar coefficient is the signed bubble -/

public section

open MeasureTheory
open scoped BigOperators ENNReal TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The free connected pairing of opposite chiralities vanishes on
the entire displacement chart, including the coincidence point. -/
private theorem nativeUVC3TopConnectedDensity_oppositeChiralities
    (L : ℝ) (hL : 0 < L) (t : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (ω ν : Bool) (hων : ω ≠ ν) (x y : ℝ × ℝ) :
    let E := gaussianCovarianceFunctional
      (-nativeUVC3TopBandCovariance L hL t h M)
    let X := referenceUV_positionDensity L hL (M+1) ω x
    let Y := referenceUV_positionDensity L hL (M+1) ν y
    E (X*Y) - E X * E Y = 0 := by
  dsimp only
  let K := nativeUVC3TopBandCovariance L hL t h M
  let E := gaussianCovarianceFunctional (-K)
  let p := referenceUV_positionProbe L hL (M+1)
  let X := referenceUV_positionDensity L hL (M+1) ω x
  let Y := referenceUV_positionDensity L hL (M+1) ν y
  let Q := fun a b z z' => ∑ i, ∑ j, p a z i * (-K) i j * p b (-z') j
  have hdiag (a b : Bool) (z z' : ℝ × ℝ) (hab : a ≠ b) : Q a b z z' = 0 := by
    unfold Q
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : i = j
    · subst j
      by_cases hi : (referenceDensityTorusDecode L hL (M+1) i).1 = a
      · have hne : (referenceDensityTorusDecode L hL (M+1) i).1 ≠ b := hi ▸ hab
        simp [p, referenceUV_positionProbe, hne]
      · simp [p, referenceUV_positionProbe, hi]
    · simp [K, nativeUVC3TopBandCovariance, Matrix.diagonal_apply_ne _ hij]
  have hsingle (a : Bool) (z : ℝ × ℝ) :
      E (referenceUV_positionDensity L hL (M+1) a z) = Q a a z z := by
    simpa only [E, Q, p, referenceUV_positionDensity, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one, Matrix.det_fin_one, Matrix.of_apply] using
      referenceUV_wick_densityProbes (-K) (fun _ : Fin 1 => p a z) (fun _ : Fin 1 => p a (-z))
  have htwo : E (X*Y) = Q ω ω x x * Q ν ν y y - Q ω ν x y * Q ν ω y x := by
    simpa only [E, Q, p, X, Y, referenceUV_positionDensity, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ] using
      referenceUV_wick_densityProbes (-K) (![p ω x, p ν y]) (![p ω (-x), p ν (-y)])
  change E (X*Y) - E X * E Y = _
  rw [htwo, hdiag ω ν x y hων, zero_mul, sub_zero, hsingle, hsingle, sub_self]

/-- The connected two-density scalar on the quotient torus. -/
@[expose] noncomputable def nativeUVC3TopBareDensityPair
    (L : ℝ) (hL : 0 < L) (t : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (χ : Fin 2 → Bool) (z w : ReferenceUVSquareTorus L) : ℂ :=
  let E := gaussianCovarianceFunctional (-nativeUVC3TopBandCovariance L hL t h M)
  let X := referenceUV_densityOnTorus L hL (M+1) (χ 0) z
  let Y := referenceUV_densityOnTorus L hL (M+1) (χ 1) w
  E (X*Y) - E X * E Y

private theorem topBareDensityPair_on_lift
    (L : ℝ) (hL : 0 < L) (t : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (χ : Fin 2 → Bool) (x y : ℝ × ℝ) :
    nativeUVC3TopBareDensityPair L hL t h M χ
      (referenceUV_toSquareTorus L x) (referenceUV_toSquareTorus L y) =
      if χ 0 = χ 1 then nativeUVC3TopBubble L hL t h M (χ 0) (y-x) else 0 := by
  have hD (ω : Bool) (x : ℝ × ℝ) :
      referenceUV_densityOnTorus L hL (M+1) ω (referenceUV_toSquareTorus L x) =
        referenceUV_positionDensity L hL (M+1) ω x := by
    rw [referenceUV_densityOnTorus_lift_eq_positionProbes]
    simp [referenceUV_positionDensity, referenceUV_colourLinear, Module.Basis.constr_apply_fintype,
      psiB, psiW, blackVector, whiteVector]
  unfold nativeUVC3TopBareDensityPair
  rw [hD, hD]
  by_cases he : χ 0 = χ 1
  · rw [if_pos he, ← he, nativeUVC3TopConnectedPositionDensity_eq_signedBubble,
      ← neg_sub]
    simp only [nativeUVC3TopBubble, neg_neg, mul_comm]
  · rw [if_neg he]
    exact nativeUVC3TopConnectedDensity_oppositeChiralities L hL t h M (χ 0) (χ 1) he x y

/-- The free density pair depends only on the source displacement. -/
theorem nativeUVC3TopBareDensityPair_eq_displacement
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (t : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (χ : Fin 2 → Bool) (z w : ReferenceUVSquareTorus L) :
    nativeUVC3TopBareDensityPair L hL t h M χ z w =
      nativeUVC3TopBareDensityPair L hL t h M χ 0 (w-z) := by
  let x := referenceUV_squareCellLift L z
  let y := referenceUV_squareCellLift L w
  have hx : referenceUV_toSquareTorus L x = z := referenceUV_squareCellLift_quotient L z
  have hy : referenceUV_toSquareTorus L y = w := referenceUV_squareCellLift_quotient L w
  have hd : referenceUV_toSquareTorus L (y-x) = w-z := by
    change referenceUV_toSquareTorus L y - referenceUV_toSquareTorus L x = _
    rw [hx,hy]
  rw [← hx, ← hy, topBareDensityPair_on_lift]
  rw [hx,hy,← hd]
  change _ = nativeUVC3TopBareDensityPair L hL t h M χ (referenceUV_toSquareTorus L 0)
    (referenceUV_toSquareTorus L (y-x))
  rw [topBareDensityPair_on_lift, sub_zero]

/-- The exact normalized readout of the actual pinned (W_{0,2;0}).
The same-chirality contribution is one half of the Wick bubble; the
opposite-chirality free coefficient vanishes. -/
theorem nativeUVC3TopBareScalar_displacement_pair
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (t : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M+1)
    (width : ℝ) (hw : 0 < width)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (χ : Fin 2 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 2)
    (F : ReferenceUVSquareTorus L → ℂ) (hF : Continuous F) :
    let D := referenceUV_torusScalarDisplacement L
    let μ := nativeUVC3TopCoefficient L width hL hw t h M 0 χ α j
    (∫ᵛ z, F z ∂[ContinuousLinearMap.mul ℝ ℂ; μ.map D]) =
      if χ 0 = χ 1 then (2 : ℂ)⁻¹ * (∫ x in Metric.closedBall (0 : ℝ × ℝ) (L/2),
        F (referenceUV_toSquareTorus L x) * nativeUVC3TopBubble L hL t h M (χ 0) x) else 0 := by
  classical
  intro D μ
  let v := nativeUVTorusPotential L width hL hw
  have hhZ : (h : ℤ) ≤ (M+1 : ℕ) := by exact_mod_cast hh
  let T := ReferenceUVSquareTorus L
  let B := ContinuousLinearMap.mul ℝ ℂ
  letI volumeInvariant : (volume : Measure T).IsAddLeftInvariant := by
    change ((volume : Measure (AddCircle L)).prod volume).IsAddLeftInvariant
    infer_instance
  let R := nativeUVC3TopFullCoefficient (r := 0) L hL v t h M χ α j
  let u : Finset (Fin (2*0)) := ∅
  let P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))) →ₗ[ℂ]
      GeneratorSpace 0 := 0
  let test (z : T × T) := F (z.2-z.1)
  have htestCont : Continuous test := hF.comp (continuous_snd.sub continuous_fst)
  have H := nativeUVC3TopFullCoefficient_pair_markedSourcePotential_of_colors (r := 0)
    L hL t h M hhZ v hv hev (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) u j P χ test htestCont
  have hχ : (fun i : Fin (0+2) => Fin.addCases (Fin.elim0 : Fin 0 → Bool) χ i) = χ := by
    funext i
    fin_cases i <;> rfl
  let C := -nativeUVC3TopBandCovarianceOn L hL t h M (M+1)
  let X (z : T × T) (i : Fin 2) := Fin.addCases (motive := fun _ => Algebra
    (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))))
    (fun _ : Fin 1 => referenceUV_densityOnTorus L hL (M+1) (χ 0) z.1)
    (fun _ : Fin 1 => referenceUV_densityOnTorus L hL (M+1) (χ 1) z.2) i
  let K (z : T × T) := gaussianCovarianceJointCumulant C
    (fun i => referenceUV_externalSubstitution P (X z i))
  let d := Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))
  letI domainAddGroup : IsTopologicalAddGroup (Algebra d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI domainSMul : ContinuousSMul ℂ (Algebra d) := algebraContinuousSMul _
  letI jointAddGroup : IsTopologicalAddGroup (GaussianExternalAlgebra d 0) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI jointSMul : ContinuousSMul ℂ (GaussianExternalAlgebra d 0) := algebraContinuousSMul _
  letI outputAddGroup : IsTopologicalAddGroup (Algebra 0) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI outputSMul : ContinuousSMul ℂ (Algebra 0) := algebraContinuousSMul _
  let c := ((0 : ℕ).factorial : ℂ) * ((0+2 : ℕ).factorial : ℂ)
  let read := ((monomialBasis 0).coord u).toContinuousLinearMap
  have hCoordOne : (monomialBasis 0).coord u (1 : Algebra 0) = 1 := by
    change (monomialBasis 0).coord ∅ (1 : Algebra 0) = 1
    rw [← monomialBasis_empty 0]
    simp
  have htest (a : Fin 0 → Bool × Bool) (z : (Fin 0 ⊕ Fin 0) → ℝ × ℝ) :
      referenceUV_exteriorCoefficientTest u a
        (fun (a : Bool × Bool) y => P (referenceUV_positionFieldVector L hL (M+1) a.1 a.2 y))
        (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) z = 1 := by
    simp only [referenceUV_exteriorCoefficientTest, Fintype.prod_empty, one_mul,
      ExteriorAlgebra.ιMulti_zero_apply, hCoordOne]
  have ha (a : Fin 0 → Bool × Bool) : a = α := funext fun i => Fin.elim0 i
  have hWeights (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :
      test (referenceUV_appendedSourcePositions (f := 0) (q := 0) (k := 2) L x 0,
        referenceUV_appendedSourcePositions (f := 0) (q := 0) (k := 2) L x 1) = F (D x) := by
    unfold test D referenceUV_appendedSourcePositions referenceUV_torusScalarDisplacement
    rfl
  have hR : (∫ᵛ x, F (D x) ∂[B; R]) = c⁻¹ * read (∫ z : T × T, test z • K z) := by
    let Q := fun (a : Bool × Bool) y => P (referenceUV_positionFieldVector L hL (M+1) a.1 a.2 y)
    let J (a : Fin 0 → Bool × Bool) (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :=
      test (referenceUV_appendedSourcePositions (f := 0) (q := 0) (k := 2) L x 0,
        referenceUV_appendedSourcePositions (f := 0) (q := 0) (k := 2) L x 1) *
      referenceUV_exteriorCoefficientTest u a Q (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
        (fun i : Fin 0 ⊕ Fin 0 => x (i.map id (Fin.castAdd 2)))
    have hJ (a : Fin 0 → Bool × Bool) (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) : J a x = F (D x) := by
      unfold J Q
      rw [htest, mul_one, hWeights]
    change (∑ a : Fin 0 → Bool × Bool, ∫ᵛ x, J a x ∂[B;
      nativeUVC3TopFullCoefficient (r := 0) L hL v t h M (Fin.addCases Fin.elim0 χ) a j]) = _ at H
    rw [hχ] at H
    rw [Fintype.sum_eq_single α (fun a h => (h (ha a)).elim)] at H
    refine Eq.trans ?_ (H.trans ?_)
    · exact VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun x => (hJ α x).symm)
    · apply congrArg (fun X : Algebra 0 => c⁻¹ * read X)
      apply integral_congr_ae
      filter_upwards [] with z
      apply congrArg (test z • ·)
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
      (referenceUV_densityOnTorus_continuous L hL (M+1) ω)
    fin_cases i
    · exact (hD (χ 0)).comp continuous_fst
    · exact (hD (χ 1)).comp continuous_snd
  have hKin : Integrable (fun z : T × T => test z • K z) :=
    (htestCont.smul hK).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpair (z : T × T) : read (K z) = nativeUVC3TopBareDensityPair L hL t h M χ z.1 z.2 := by
    change (monomialBasis 0).coord ∅
      (gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution P (X z i))) = _
    rw [referenceUV_bareTwoSourceCumulant_scalar C (X z)]
    rfl
  let G (z : T) := F z * nativeUVC3TopBareDensityPair L hL t h M χ 0 z
  have hG : Continuous G :=
    hF.mul ((read.continuous.comp hK).comp (continuous_const.prodMk continuous_id) |>.congr
      (fun z => hpair (0,z)))
  have hzIntegrable : Integrable (fun z : T × T => G (z.2-z.1)) :=
    (hG.comp (continuous_snd.sub continuous_fst)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hCompute : read (∫ z : T × T, test z • K z) = (L : ℂ)^2 * ∫ z, G z := by
    refine (read.integral_comp_comm hKin).symm.trans ?_
    change (∫ z : T × T, read (test z • K z)) = _
    have hDraw (z : T × T) : read (K z) = nativeUVC3TopBareDensityPair L hL t h M χ 0 (z.2-z.1) :=
      (hpair z).trans (nativeUVC3TopBareDensityPair_eq_displacement L hL t h M χ z.1 z.2)
    simp only [map_smul, smul_eq_mul, hDraw, test]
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
    topCoefficient_finiteVariation L hL width hw hv t h M χ α j
  have hRF : IsFiniteMeasure R.variation :=
    topFullCoefficient_finiteVariation L hL v hv t h M χ α j
  have hD : Measurable D := referenceUV_torusScalarDisplacement_measurable L
  obtain ⟨J,hJ⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hInt : μ.Integrable (F ∘ D) :=
    Integrable.of_bound (hF.measurable.comp hD).aestronglyMeasurable J
      (Filter.Eventually.of_forall fun x => hJ _ (Set.mem_univ _))
  have hρ := nativeUVC3TopFullCoefficient_wrapped_eq_pinned (r := 0) L hL v hv χ α t h M j j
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
      F (referenceUV_toSquareTorus L x) * (if χ 0 = χ 1 then nativeUVC3TopBubble L hL t h M (χ 0) x else 0) := by
    have hmp := referenceUV_squareCell_measurePreserving L
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hG.measurable.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [] with x
    change F (referenceUV_toSquareTorus L x) * nativeUVC3TopBareDensityPair L hL t h M χ
      (referenceUV_toSquareTorus L 0) (referenceUV_toSquareTorus L x) = _
    rw [topBareDensityPair_on_lift, sub_zero]
  rw [hG']
  split_ifs <;> simp

end TiltedIsing.Impl.Reference
