-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVTreeComparison
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedCumulantReadout
import TiltedIsing.Impl.RG.ReferenceLatticeUVNaturality
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import Mathlib.Tactic

/-! # Fixed Fourier probes for the native scale-zero coefficient -/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann MeasureTheory
open scoped BigOperators FirstSourceGaussianBanach

private theorem projectedSingleton_spatialReadout
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (N : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    {d k : ℕ} (hk : 2*d = k)
    (A : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) →ₗ[ℂ]
      (Fin k → ℂ)) (u : Finset (Fin k)) (j : Fin u.card ⊕ Fin 0) :
    let C := -referenceUV_bandCovariance L hL 0 N N
    let X := referenceDensityTorusInteraction L hL N 1 (referenceUV_potentialFourier L v)
    let Q := fun (a : Bool × Bool) x => A (referenceUV_positionFieldVector L hL N a.1 a.2 x)
    (Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin k))).coord u
      (ExteriorAlgebra.map A (diracSuccessiveConnectedCoefficient [C] X (r+1))) =
      ∑ β : Fin u.card → Bool × Bool, ∫ᵛ y,
        (Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin k))).coord u
          (ExteriorAlgebra.ιMulti ℂ u.card (fun i => Q (β i) (y (.inl i))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_torusRestoredCoefficient
          (r := r+1) L hL v (Fin.elim0 : Fin 0 → Bool) β N 0 N j] := by
  subst k
  intro C X Q
  have h := referenceUV_torusRestoredZeroSource_couplingDerivative_readout
    r L hL N 0 N v hv hev A u j
  simp only [zero_add, referenceUV_exteriorCoefficientTest, Fin.prod_univ_zero, one_mul] at h
  let Y := ExteriorAlgebra.map (diracFieldDiagonal _) X
  have hsub : referenceUV_externalSubstitution A X =
      ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace _ →ₗ[ℂ] GeneratorSpace _).prodMap A) Y := by
    rw [referenceLatticeUV_externalSubstitution_eq_map_id, referencePlanar_externalSubstitution_id]
  have hcoeff := referencePlanar_singletonConnected_eq_cumulant C X (r+1)
  change diracSuccessiveConnectedCoefficient [C] X (r+1) = _ at hcoeff
  have hread : (monomialBasis d).coord u
      (ExteriorAlgebra.map A (diracSuccessiveConnectedCoefficient [C] X (r+1))) =
      ((r+1).factorial : ℂ)⁻¹ * (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant C
          (fun _ : Fin (r+1) => referenceUV_externalSubstitution A X)) := by
    have hmap := (referenceLatticeUV_repeatedCumulant_map (m := r+1) C A Y).symm
    simp only [← hsub] at hmap
    rw [hcoeff]
    simp only [map_smul, smul_eq_mul]
    congr 1
    exact congrArg ((monomialBasis d).coord u) hmap
  change (monomialBasis d).coord u
    (ExteriorAlgebra.map A (diracSuccessiveConnectedCoefficient [C] X (r+1))) = _
  rw [hread]
  apply mul_left_cancel₀ (a := ((r+1 : ℕ) : ℂ)) (by exact_mod_cast Nat.succ_ne_zero r)
  refine Eq.trans ?_ h.symm
  rw [Nat.factorial_succ, Nat.cast_mul, ← mul_assoc]
  congr 1
  have hr : ((r+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have hf : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  field_simp

private noncomputable def nativeUVRestrictGen (b c L : ℝ) : Gen (irDim b L) →ₗ[ℂ] Gen (irDim c L) := by
  classical
  exact (Pi.basisFun ℂ (Fin (4 * irDim b L))).constr ℂ fun i =>
    if hi : i.val < 2 * irDim b L then
      let a := (irEquiv b L).symm ⟨i.val / 2, by omega⟩
      if ha : a.1.val ∈ irModes c L then
        Pi.single (phiIdx (irEquiv c L (⟨a.1.val, ha⟩, a.2)) (i.val % 2 == 1)) 1
      else 0
    else 0

private theorem nativeUVRestrictGen_phi (b c L : ℝ) (a : IRPair b L) (p : Bool) :
    nativeUVRestrictGen b c L (Pi.single (phiIdx (irEquiv b L a) p) 1) =
      if ha : a.1.val ∈ irModes c L then
        Pi.single (phiIdx (irEquiv c L (⟨a.1.val, ha⟩, a.2)) p) 1 else 0 := by
  classical
  let j := irEquiv b L a
  have hj := j.isLt
  have hp (p : Bool) : (phiIdx j p).val < 2 * irDim b L ∧
      (phiIdx j p).val / 2 = j.val ∧ ((phiIdx j p).val % 2 == 1) = p := by
    cases p <;> simp [phiIdx, Nat.add_mod] ; omega
  have hi : (⟨(phiIdx j p).val / 2, by have := (hp p).1; omega⟩ : Fin (irDim b L)) = j :=
    Fin.ext (hp p).2.1
  rw [show Pi.single (phiIdx j p) (1 : ℂ) =
    (Pi.basisFun ℂ (Fin (4 * irDim b L))) (phiIdx j p) by rw [Pi.basisFun_apply]]
  change nativeUVRestrictGen b c L _ = _
  simp only [nativeUVRestrictGen, Module.Basis.constr_basis, (hp p).1, dite_true, hi, (hp p).2.2,
    j, Equiv.symm_apply_apply]

private noncomputable def nativeUVSignedProbeMap (P : GMT20Parameters)
    (L : ℝ) (hL : 0 < L) (N : ℕ) :
    GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) →ₗ[ℂ]
      Gen (irDim 2 L) :=
  (nativeUVRestrictGen (gmt20NativeUVRadius N) 2 L).comp
    ((gmt20NativeUVExternalGen (irDim (gmt20NativeUVRadius N) L)).comp
      (gmt20NativeUVInverseFieldMap P L hL N))

/-- The signed position probe on the fixed radius-two carrier. The black
canonical field is the native minus field with its negative inverse factor. -/
@[expose] noncomputable def gmt20NativeUVRetainedPositionProbe (P : GMT20Parameters)
    (L : ℝ) (a : Bool × Bool) (x : ℝ × ℝ) : Gen (irDim 2 L) :=
  ∑ j : IRPair 2 L, (if decide (j.2 = 1) = a.1 then
      ((L : ℂ)^2)⁻¹ * Complex.exp (referenceDensityTorusRawFourierPhase L j.1.val
        (if a.2 then x else -x)) else 0) •
    ((if a.2 then -((Real.sqrt P.sqrtDisc : ℝ) : ℂ) else (Real.sqrt P.sqrtDisc : ℝ)) •
      Pi.single (phiIdx (irEquiv 2 L j) (!a.2)) 1)

private theorem nativeUVExternalGen_colour {m : ℕ} (j : Fin m) (black : Bool) :
    gmt20NativeUVExternalGen m (if black then blackVector j else whiteVector j) =
      Pi.single (phiIdx j (!black)) 1 := by
  cases black
  · rw [show (if false then blackVector j else whiteVector j) =
      (Pi.basisFun ℂ (Fin (2 * m))) ⟨m + j.val, by omega⟩ by
        rw [Pi.basisFun_apply]; rfl]
    simp only [gmt20NativeUVExternalGen, Module.Basis.constr_basis,
      show ¬ m + j.val < m by omega, dite_false, Nat.add_sub_cancel_left, Bool.not_false]
  · rw [show (if true then blackVector j else whiteVector j) =
      (Pi.basisFun ℂ (Fin (2 * m))) (j.castLE (by omega)) by rw [Pi.basisFun_apply]; rfl]
    simp only [gmt20NativeUVExternalGen, Module.Basis.constr_basis, Fin.val_castLE,
      j.isLt, dite_true, Bool.not_true]

private theorem nativeUVRadius_two_le (N : ℕ) : 2 ≤ gmt20NativeUVRadius N := by
  unfold gmt20NativeUVRadius
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_one]
  have h : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  linarith

private theorem nativeUVRetained_mem_modes {L : ℝ} (hL : 0 < L) (N : ℕ)
    {n : ℤ × ℤ} (hn : n ∈ irModes 2 L) :
    n ∈ irModes (gmt20NativeUVRadius N) L := by
  by_contra hout
  have hrad := nativeUVRadius_two_le N
  have hp : 0 < gmt20NativeUVRadius N := lt_of_lt_of_le (by norm_num) hrad
  exact (not_lt_of_ge (hrad.trans (le_planeNorm_of_not_mem_irModes hp hL hout)))
    (Finset.mem_filter.mp hn).2

/-- Applying the inverse signed field map and the slow restriction to a
spatial field gives the same radius-two probe at every nonnegative UV index. -/
private theorem nativeUVSignedProbeMap_positionFieldVector (P : GMT20Parameters)
    (L : ℝ) (hL : 0 < L) (N : ℕ) (a : Bool × Bool) (x : ℝ × ℝ) :
    nativeUVSignedProbeMap P L hL N (referenceUV_positionFieldVector L hL N a.1 a.2 x) =
      gmt20NativeUVRetainedPositionProbe P L a x := by
  classical
  let b := gmt20NativeUVRadius N
  let d := irDim b L
  let e := (gmt20NativeUVModeEquiv L hL N).trans (referenceDensityTorusFieldModeEquiv L hL N)
  let c : ℂ := (Real.sqrt P.sqrtDisc : ℝ)
  let σ : ℂ := if a.2 then -c else c
  let v (j : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :=
    if a.2 then blackVector j else whiteVector j
  have hfield (k : IRPair b L) :
      nativeUVSignedProbeMap P L hL N (v (e k)) =
        σ • (if hk : k.1.val ∈ irModes 2 L then
          Pi.single (phiIdx (irEquiv 2 L (⟨k.1.val, hk⟩, k.2)) (!a.2)) 1 else 0) := by
    have hInv (j : Fin d) :
        gmt20NativeUVInverseFieldMap P L hL N (v (e ((irEquiv b L).symm j))) =
          σ • (if a.2 then blackVector j else whiteVector j) := by
      cases hb : a.2 <;>
        simp only [v, hb, Bool.false_eq_true, ite_false, ite_true, gmt20NativeUVInverseFieldMap,
          firstStepGaussianLinearGeneratorMap_black, firstStepGaussianLinearGeneratorMap_white,
          ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, σ, c]
      all_goals
        have he : (((irEquiv b L).symm.trans (gmt20NativeUVModeEquiv L hL N)).trans
            (referenceDensityTorusFieldModeEquiv L hL N)).symm
              (e ((irEquiv b L).symm j)) = j :=
          Equiv.symm_apply_apply ((irEquiv b L).symm.trans e) j
        rw [he]
    have hi := hInv (irEquiv b L k)
    rw [Equiv.symm_apply_apply] at hi
    simp only [nativeUVSignedProbeMap, LinearMap.comp_apply, hi, map_smul]
    rw [nativeUVExternalGen_colour, nativeUVRestrictGen_phi]
  have hprobe (k : IRPair b L) :
      referenceUV_positionProbe L hL N a.1 (if a.2 then x else -x) (e k) =
        if decide (k.2 = 1) = a.1 then ((L : ℂ)^2)⁻¹ *
          Complex.exp (referenceDensityTorusRawFourierPhase L k.1.val
            (if a.2 then x else -x)) else 0 := by
    simp only [referenceUV_positionProbe, referenceDensityTorusDecode, e, Equiv.trans_apply,
      Equiv.symm_apply_apply]
    rfl
  let f (k : IRPair b L) := referenceUV_positionProbe L hL N a.1
    (if a.2 then x else -x) (e k) • nativeUVSignedProbeMap P L hL N (v (e k))
  let inc : IRPair 2 L ↪ IRPair b L :=
    ⟨fun k => (⟨k.1.val, nativeUVRetained_mem_modes hL N k.1.property⟩, k.2),
      fun j k h => Prod.ext (Subtype.ext (congrArg (fun a : IRPair b L => a.1.val) h))
        (congrArg (fun a : IRPair b L => a.2) h)⟩
  have hinc (k : IRPair 2 L) : f (inc k) =
      (if decide (k.2 = 1) = a.1 then
        ((L : ℂ)^2)⁻¹ * Complex.exp (referenceDensityTorusRawFourierPhase L k.1.val
          (if a.2 then x else -x)) else 0) •
        (σ • Pi.single (phiIdx (irEquiv 2 L k) (!a.2)) 1) := by
    dsimp only [f]
    rw [hfield, hprobe]
    have hk : (inc k).1.val ∈ irModes 2 L := k.1.property
    rw [dite_eq_left hk]
    rfl
  simp only [referenceUV_positionFieldVector, map_sum, map_smul]
  change (∑ j, referenceUV_positionProbe L hL N a.1 (if a.2 then x else -x) j •
    nativeUVSignedProbeMap P L hL N (v j)) = _
  rw [← Equiv.sum_comp e]
  change (∑ k, f k) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map inc)) (f := f)]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun k _ => hinc k)
  · intro k _ hk
    have hnot : k.1.val ∉ irModes 2 L := by
      intro h
      apply hk
      exact Finset.mem_map.mpr ⟨(⟨k.1.val, h⟩, k.2), Finset.mem_univ _, Prod.ext (Subtype.ext rfl) rfl⟩
    simp only [f, hfield, dite_eq_right hnot, smul_zero]

private theorem retainedProbe_spatialReadout
    (P : GMT20Parameters) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (V : ReferenceUVSquareTorus L → ℂ) (hV : Continuous V) (hEven : ∀ z, V (-z) = V z)
    (N r : ℕ) (S : Finset (Fin (4 * irDim 2 L))) (j : Fin S.card ⊕ Fin 0) :
    (basis _).coord S (ExteriorAlgebra.map (nativeUVSignedProbeMap P L hL N)
      (diracSuccessiveConnectedCoefficient [-referenceUV_bandCovariance L hL 0 N N]
        (referenceDensityTorusInteraction L hL N 1 (referenceUV_potentialFourier L V)) (r+1))) =
      ∑ β : Fin S.card → Bool × Bool, ∫ᵛ y, (basis _).coord S
        (ExteriorAlgebra.ιMulti ℂ S.card (fun i =>
          gmt20NativeUVRetainedPositionProbe P L (β i) (y (.inl i))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_torusRestoredCoefficient
          (r := r+1) L hL V (Fin.elim0 : Fin 0 → Bool) β N 0 N j] := by
  have hd : 2*(2*irDim 2 L) = 4*irDim 2 L := by rw [← Nat.mul_assoc]
  have H := projectedSingleton_spatialReadout r L hL N V hV hEven hd (nativeUVSignedProbeMap P L hL N) S j
  dsimp only at H
  simpa only [basis, nativeUVSignedProbeMap_positionFieldVector] using H

/-- On each retained word, the native connected coefficient is the
restored canonical pairing against one test independent of the UV cutoff.
The coupling and external field factors are included in the identity. -/
theorem gmt20NativeUVStepLog_coord_eq_retainedPairing
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (V : ReferenceUVSquareTorus L → ℂ) (hV : Continuous V) (hEven : ∀ z, V (-z) = V z)
    (hFourier : gmt20NativeUVTransfer v L = referenceUV_potentialFourier L V)
    (N r : ℕ) (S : Finset (Fin (4 * irDim 2 L))) (j : Fin S.card ⊕ Fin 0) :
    let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
    let C := gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L N
    let X := substitute (gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v g L N)
    (basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius N) 2 L
      (stepLogCoefficient C X (r+1))) =
      (g / (P.discriminant : ℂ))^(r+1) *
        (∑ β : Fin S.card → Bool × Bool, ∫ᵛ y, (basis _).coord S
          (ExteriorAlgebra.ιMulti ℂ S.card (fun i =>
            gmt20NativeUVRetainedPositionProbe P L (β i) (y (.inl i))))
          ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_torusRestoredCoefficient
            (r := r+1) L hL V (Fin.elim0 : Fin 0 → Bool) β N 0 N j]) := by
  intro P C X
  let z := g / (P.discriminant : ℂ)
  let A := nativeUVSignedProbeMap P L hL N
  have hAlgebra : ExteriorAlgebra.map A = (gmt20NativeRestrictModes (gmt20NativeUVRadius N) 2 L).comp
      (ExteriorAlgebra.map ((gmt20NativeUVExternalGen (irDim (gmt20NativeUVRadius N) L)).comp
        (gmt20NativeUVInverseFieldMap P L hL N))) := by
    unfold A nativeUVSignedProbeMap
    rw [← ExteriorAlgebra.map_comp_map]
    rfl
  have hscale : referenceDensityTorusInteraction L hL N z (gmt20NativeUVTransfer v L) =
      z • referenceDensityTorusInteraction L hL N 1 (referenceUV_potentialFourier L V) := by
    rw [hFourier]
    unfold referenceDensityTorusInteraction
    simp only [Finset.smul_sum, smul_smul, one_mul, mul_assoc]
  have h := gmt20NativeUVStepLog_eq_signedBandConnected α₁ α₂ β₁ β₂ Z hΔ hZ v g L hL N (r+1)
  dsimp only at h
  rw [← hAlgebra] at h
  change gmt20NativeRestrictModes (gmt20NativeUVRadius N) 2 L (stepLogCoefficient C X (r+1)) =
    ExteriorAlgebra.map A (diracSuccessiveConnectedCoefficient [-referenceUV_bandCovariance L hL 0 N N]
      (referenceDensityTorusInteraction L hL N z (gmt20NativeUVTransfer v L)) (r+1)) at h
  rw [h, hscale, referencePlanar_successiveConnected_smul]
  simp only [map_smul, smul_eq_mul]
  exact congrArg (fun w : ℂ => z^(r+1)*w) (retainedProbe_spatialReadout P L hL V hV hEven N r S j)

private theorem probeTest_measurable_bounded
    (L : ℝ) (hL : 0 < L) {k : ℕ} {d : ℕ}
    (hk : 2*d = k) (S : Finset (Fin k))
    (A : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL 0)) →ₗ[ℂ] (Fin k → ℂ))
    (a : Fin S.card → Bool × Bool) :
    let Q := fun (b : Bool × Bool) x => A (referenceUV_positionFieldVector L hL 0 b.1 b.2 x)
    let F := fun y : (Fin S.card ⊕ Fin 0) → ℝ × ℝ =>
      (Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin k))).coord S
        (ExteriorAlgebra.ιMulti ℂ S.card (fun i => Q (a i) (y (.inl i))))
    Measurable F ∧ ∃ K : ℝ, ∀ y, ‖F y‖ ≤ K := by
  subst k
  intro Q F
  have hQ (b : Bool × Bool) : Continuous (Q b) :=
    A.continuous_of_finiteDimensional.comp
      (referenceUV_positionFieldVector_continuous L hL 0 b.1 b.2)
  have hQB (b : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q b x‖ ≤ K := by
    obtain ⟨K, hK⟩ := referenceUV_positionFieldVector_norm_le L hL 0 b.1 b.2
    let D := A.toContinuousLinearMap
    exact ⟨‖D‖ * K, fun x => (D.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg D))⟩
  have h := referenceUV_exteriorCoefficientTest_measurable_bounded S a Q hQ hQB
    (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have htest : referenceUV_exteriorCoefficientTest S a Q (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) = F := by
    funext y
    simp only [referenceUV_exteriorCoefficientTest, Fin.prod_univ_zero, one_mul]
    rfl
  rwa [htest] at h

/-- A fixed native exterior word supplies a measurable bounded spatial
test, with a bound independent of cutoff and coupling order. -/
theorem gmt20NativeUVRetainedPositionProbe_test_measurable_bounded
    (P : GMT20Parameters) (L : ℝ) (hL : 0 < L)
    (S : Finset (Fin (4 * irDim 2 L))) (a : Fin S.card → Bool × Bool) :
    let F := fun y : (Fin S.card ⊕ Fin 0) → ℝ × ℝ => (basis _).coord S
      (ExteriorAlgebra.ιMulti ℂ S.card (fun i => gmt20NativeUVRetainedPositionProbe P L (a i) (y (.inl i))))
    Measurable F ∧ ∃ K : ℝ, ∀ y, ‖F y‖ ≤ K := by
  have hd : 2*(2*irDim 2 L) = 4*irDim 2 L := by rw [← Nat.mul_assoc]
  simpa only [basis, nativeUVSignedProbeMap_positionFieldVector] using
    probeTest_measurable_bounded L hL hd S (nativeUVSignedProbeMap P L hL 0) a

end TiltedIsing.Impl.Reference

