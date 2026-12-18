-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopCouplingOrder
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuadraticTracePairing
public import TiltedIsing.Impl.RG.ReferenceUVTorusQuarticProductProjection
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopQuadraticTracePairing
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumTrace
import all TiltedIsing.Impl.Reference.GMT20UVVacuumTrace
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import Mathlib.Tactic

/-! # The transported quartic trace and projected product -/

public section

open MeasureTheory
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- At every finite probe carrier the quartic coupling derivative is
the opposite-source trace plus the product of the two one-source
quadratic components. The bare-coupling factorial is distributed between
the two factors (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). -/
theorem nativeUVC3TopFullQuartic_couplingDerivative_pair
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) (u : Finset (Fin (2*d))) (hu : u.card = 4) (j : Fin u.card ⊕ Fin 0) :
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    let T := fun β => referenceUV_exteriorCoefficientTest u β Q (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
    let χ := Fin.addCases (Fin.elim0 : Fin 0 → Bool) (fun i : Fin 2 => decide (i = 0))
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M ambient
    let V := referenceDensityTorusInteraction L hL ambient 1 (referenceUV_potentialFourier L v)
    let K (k : ℕ) (ω : Bool) (z : ReferenceUVSquareTorus L) := gaussianCovarianceJointCumulant C
      (Fin.lastCases (referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL ambient ω z))
        (fun _ : Fin k => referenceUV_externalSubstitution P V))
    let E := referenceUV_exteriorComponent (d := d) 2
    (↑(r+1) : ℂ) * (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ;
      nativeUVC3TopFullCoefficient (r := r+1) L hL v top h M (Fin.elim0 : Fin 0 → Bool) β j]) =
    (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_restoredLabeledSourceTrace L v
        (nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ β (referenceUV_keepSourcePair j))]) +
    ∑ k ∈ Finset.range (r+1), (k.factorial : ℂ)⁻¹ * ((r-k).factorial : ℂ)⁻¹ *
      (monomialBasis d).coord u (∫ z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L,
        v (z.1-z.2) • (E (K k true z.1) * E (K (r-k) false z.2))) := by
  classical
  intro Q T χ C V K E
  let S := ReferenceUVSquareTorus L
  let m := Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)
  let Y (k : ℕ) (ω : Bool) (z : S) : Fin (k+1) → Algebra m :=
    Fin.lastCases (referenceUV_densityOnTorus L hL ambient ω z) (fun _ : Fin k => V)
  have hV := (referenceDensityTorusInteraction_even_zeroScalar L hL ambient 1
    (referenceUV_potentialFourier L v)).1
  have hY (k : ℕ) (ω : Bool) (z : S) (i : Fin (k+1)) : GrassmannEven (Y k ω z i) := by
    refine Fin.lastCases (motive := fun j => GrassmannEven (Y k ω z j)) ?_ ?_ i
    · simpa only [Y, Fin.lastCases_last] using referenceUV_densityOnTorus_even L hL ambient ω z
    · intro j
      simpa only [Y, Fin.lastCases_castSucc] using hV
  have hK (k : ℕ) (ω : Bool) (z : S) :
      K k ω z = gaussianCovarianceJointCumulant C
        (fun i => referenceUV_externalSubstitution P (Y k ω z i)) := by
    unfold K Y
    rw [externalSubstitution_finLastCases]
  have hEven (k : ℕ) (ω : Bool) (z : S) : GrassmannEven (K k ω z) := by
    let F : Finset (Fin (k+1)) := Finset.univ
    let e : F ≃ Fin (k+1) := Equiv.ofBijective Subtype.val
      ⟨Subtype.val_injective, fun i => ⟨⟨i, Finset.mem_univ i⟩, rfl⟩⟩
    let X (i : Fin (k+1)) : Algebra.even m := ⟨Y k ω z i, hY k ω z i⟩
    have H := nativeUVFormalLog_coeff_labels_eq_cumulant C P X F
    have he := referenceUV_gaussianCovarianceJointCumulant_equiv C
      (fun i => referenceUV_externalSubstitution P (Y k ω z i))
      (fun i j => ((hY k ω z i).commute (Y k ω z j)).map (referenceUV_externalSubstitution P)) e
    rw [hK, ← he]
    rw [show gaussianCovarianceJointCumulant C ((fun i =>
      referenceUV_externalSubstitution P (Y k ω z i)) ∘ e) =
      gaussianCovarianceJointCumulant C (fun i : F => referenceUV_externalSubstitution P (X i).val)
      from rfl, ← H]
    exact Subtype.property _
  have hScalar (k : ℕ) (ω : Bool) (z : S) : (monomialBasis d).coord ∅ (K k ω z) = 0 :=
    topOneMarkedCumulant_scalar_zero_on k L hL top h M ambient hh hambient v hv hev P ω z
  letI inputAddGroup : IsTopologicalAddGroup (Algebra m) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI jointAddGroup : IsTopologicalAddGroup (GaussianExternalAlgebra m d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI outputAddGroup : IsTopologicalAddGroup (Algebra d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI inputSMul : ContinuousSMul ℂ (Algebra m) := algebraContinuousSMul _
  letI jointSMul : ContinuousSMul ℂ (GaussianExternalAlgebra m d) := algebraContinuousSMul _
  letI outputSMul : ContinuousSMul ℂ (Algebra d) := algebraContinuousSMul _
  letI outputRing : IsTopologicalRing (Algebra d) :=
    NonUnitalSeminormedRing.toIsTopologicalRing
  have hCont (k : ℕ) (ω : Bool) : Continuous (K k ω) := by
    change Continuous (fun z => K k ω z)
    simp only [hK]
    apply referenceUV_gaussianCumulant_continuous_of_words
    intro i
    apply (referenceUV_externalSubstitution P).toLinearMap.continuous_of_finiteDimensional.comp
    refine Fin.lastCases (motive := fun i => Continuous (fun z => Y k ω z i)) ?_ ?_ i
    · simpa only [Y, Fin.lastCases_last] using referenceUV_densityOnTorus_continuous L hL ambient ω
    · intro i
      simpa only [Y, Fin.lastCases_castSucc] using (continuous_const : Continuous fun _ : S => V)
  have hProj : Continuous E :=
    continuous_finsetSum _ (fun i _ => ((monomialBasis d).coord i.val).continuous_of_finiteDimensional.smul continuous_const)
  let read := ((monomialBasis d).coord u).toContinuousLinearMap
  have hProduct (k l : ℕ) :
      read (∫ z : S × S, v (z.1-z.2) • (K k true z.1 * K l false z.2)) =
      read (∫ z : S × S, v (z.1-z.2) • (E (K k true z.1) * E (K l false z.2))) := by
    have hi : Integrable (fun z : S × S => v (z.1-z.2) • (K k true z.1 * K l false z.2)) :=
      ((hv.comp (continuous_fst.sub continuous_snd)).smul
        (((hCont k true).comp continuous_fst).mul ((hCont l false).comp continuous_snd))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hj : Integrable (fun z : S × S => v (z.1-z.2) • (E (K k true z.1) * E (K l false z.2))) :=
      ((hv.comp (continuous_fst.sub continuous_snd)).smul
        (((hProj.comp (hCont k true)).comp continuous_fst).mul
          ((hProj.comp (hCont l false)).comp continuous_snd))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine (read.integral_comp_comm hi).symm.trans (Eq.trans ?_ (read.integral_comp_comm hj))
    apply integral_congr_ae
    filter_upwards [] with z
    change (monomialBasis d).coord u (v (z.1-z.2) • (K k true z.1 * K l false z.2)) =
      (monomialBasis d).coord u (v (z.1-z.2) • (E (K k true z.1) * E (K l false z.2)))
    rw [map_smul, map_smul]
    exact congrArg (v (z.1-z.2) • ·)
      (referenceUV_quarticCoord_mul_eq_quadraticComponents _ _ (hEven k true z.1) (hEven l false z.2)
        (hScalar k true z.1) (hScalar l false z.2) u hu)
  have h₀ := partialTopZeroSourceDerivative_readout_on r L hL top h M ambient hh hambient v hv hev P u j
  have h₁ := partialTopZeroSourceTrace_readout_on r L hL top h M ambient hh hambient v hv hev P u
    (referenceUV_keepSourcePair j)
  have H := nativeUVC3TopCoupling_eq_markedTraceProduct_order r L hL top h M ambient v hv P
  dsimp only at h₀ h₁ H
  have H' := congrArg read H
  simp only [map_add, map_sum, map_nsmul] at H'
  rw [h₀, h₁]
  change (r.factorial : ℂ)⁻¹ * read _ = (r.factorial : ℂ)⁻¹ * read _ + _
  rw [H', mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hF : (r.choose k : ℂ) * (k.factorial : ℂ) * ((r-k).factorial : ℂ) =
      (r.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  have hr : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hl : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hm : ((r-k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r-k)
  have hc : (r.factorial : ℂ)⁻¹ * (r.choose k : ℂ) =
      (k.factorial : ℂ)⁻¹ * ((r-k).factorial : ℂ)⁻¹ := by
    field_simp [hr, hl, hm]
    exact hF
  change (r.factorial : ℂ)⁻¹ * (r.choose k • read (∫ z : S × S,
      v (z.1-z.2) • (K k true z.1 * K (r-k) false z.2))) = _
  rw [nsmul_eq_mul, ← mul_assoc, hc, hProduct]
  rfl

end TiltedIsing.Impl.Reference
