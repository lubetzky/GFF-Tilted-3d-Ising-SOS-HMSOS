-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopMarkedTrace
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumTrace
import all TiltedIsing.Impl.RG.ReferenceUVTorusCouplingQuadratic
import TiltedIsing.Impl.Reference.NativeUVInputGaussianTrace
import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedLabelReindex
import TiltedIsing.Impl.RG.ReferenceUVTorusCouplingTraceProductOrder
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import Mathlib.Tactic

/-! # Signed quadratic coupling trace for the compact-width C.3 band -/

public section

open MeasureTheory
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The degree-two component of the finite C.3 coupling derivative
is the opposite-chirality trace. The product of two one-source
actions has no degree-two contribution, by evenness and the signed
one-source scalar cancellation (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). -/
theorem nativeUVC3TopQuadraticCumulant_eq_markedTrace_on
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) (u : Finset (Fin (2*d))) (hu : u.card = 2) :
    let T := ReferenceUVSquareTorus L
    let D := Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M ambient
    let V := referenceDensityTorusInteraction L hL ambient 1 (referenceUV_potentialFourier L v)
    let ρ (ω : Bool) (z : T) := referenceUV_densityOnTorus L hL ambient ω z
    (monomialBasis d).coord u
      (gaussianCovarianceJointCumulant C (fun _ : Fin (r+1) => referenceUV_externalSubstitution P V)) =
    (monomialBasis d).coord u
      (∫ z : T × T, v (z.1-z.2) • gaussianCovarianceJointCumulant C
        (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra D d)
          (referenceUV_externalSubstitution P (ρ false z.2))
          (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra D d)
            (referenceUV_externalSubstitution P (ρ true z.1))
            (fun _ : Fin r => referenceUV_externalSubstitution P V)))) := by
  classical
  intro T D C V ρ
  let I := Fin (r+3)
  let b : Fin r ↪ I := Fin.castAddEmb 3
  let S : Finset I := Finset.univ.map b
  let E : Fin r ≃ S := Equiv.ofBijective
    (fun i => ⟨b i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
    ⟨fun i j h => b.injective (congrArg Subtype.val h), fun i => by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp i.property
      exact ⟨j, Subtype.ext hj⟩⟩
  let g : I := Fin.natAdd r (0 : Fin 3)
  let p : I := Fin.natAdd r (1 : Fin 3)
  let m : I := Fin.natAdd r (2 : Fin 3)
  have hs {i : I} (hi : i ∈ S) : i.val < r := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    exact a.isLt
  have hg : g ∉ S := fun h => (Nat.lt_irrefl r) (hs h)
  have hp : p ∉ S := by intro h; have H := hs h; change r+1 < r at H; omega
  have hm : m ∉ S := by intro h; have H := hs h; change r+2 < r at H; omega
  have hgp : g ≠ p := by intro h; have H := congrArg Fin.val h; change r+0 = r+1 at H; omega
  have hgm : g ≠ m := by intro h; have H := congrArg Fin.val h; change r+0 = r+2 at H; omega
  have hpm : p ≠ m := by intro h; have H := congrArg Fin.val h; change r+1 = r+2 at H; omega
  let X (i : I) (z : T × T) := if i = g then ρ true z.1 * ρ false z.2 else
    if i = p then ρ true z.1 else if i = m then ρ false z.2 else V
  let W (i : I) (z : T × T) := referenceUV_externalSubstitution P (X i z)
  let B (Z : Finset I) (z : T × T) := gaussianCovarianceJointCumulant C (fun i : Z => W i z)
  have hV : GrassmannEven V :=
    (referenceDensityTorusInteraction_even_zeroScalar L hL ambient 1 (referenceUV_potentialFourier L v)).1
  have hX (i : I) (z : T × T) : GrassmannEven (X i z) := by
    unfold X
    split_ifs
    · exact (referenceUV_densityOnTorus_even L hL ambient true _).mul
        (referenceUV_densityOnTorus_even L hL ambient false _)
    · exact referenceUV_densityOnTorus_even L hL ambient true _
    · exact referenceUV_densityOnTorus_even L hL ambient false _
    · exact hV
  have hCom (z : T × T) (i j : I) : Commute (W i z) (W j z) :=
    ((hX i z).commute (X j z)).map _
  have hBase (i : I) (hi : i ∈ S) (z : T × T) : W i z = referenceUV_externalSubstitution P V := by
    have h₁ : i ≠ g := fun h => hg (h ▸ hi)
    have h₂ : i ≠ p := fun h => hp (h ▸ hi)
    have h₃ : i ≠ m := fun h => hm (h ▸ hi)
    simp only [W, X, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃]
  have hPlus (z : T × T) : W p z = referenceUV_externalSubstitution P (ρ true z.1) := by
    simp [W, X, hgp.symm]
  have hMinus (z : T × T) : W m z = referenceUV_externalSubstitution P (ρ false z.2) := by
    simp [W, X, hgm.symm, hpm.symm]
  have hFormal := nativeUVGaussianCumulant_insertInteraction_traceProduct
    L ambient C P (fun _ : I => V) (fun _ => hV) g p m hgp hgm hpm S hg hp hm v hv
  change gaussianCovarianceJointCumulant C
    (fun i : ↥(insert g S) => referenceUV_externalSubstitution P (if i.val = g then V else V)) =
      (∫ z : T × T, v (z.1-z.2) • B (insert m (insert p S)) z) +
      ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
        ∫ z : T × T, v (z.1-z.2) • (B (insert p b.1.support) z * B (insert m b.2.support) z) at hFormal
  have hArg : (fun i : ↥(insert g S) =>
      referenceUV_externalSubstitution P (if i.val = g then V else V)) =
      (fun _ : ↥(insert g S) => referenceUV_externalSubstitution P V) := by
    funext i
    rw [ite_self]
  rw [hArg] at hFormal
  have hLHS : gaussianCovarianceJointCumulant C (fun _ : Fin (r+1) => referenceUV_externalSubstitution P V) =
    gaussianCovarianceJointCumulant C (fun _ : ↥(insert g S) => referenceUV_externalSubstitution P V) :=
    referenceUV_gaussianCovarianceJointCumulant_equiv C
      (fun _ : ↥(insert g S) => referenceUV_externalSubstitution P V)
      (fun _ _ => Commute.refl (referenceUV_externalSubstitution P V)) (referenceUV_markedLabelEquiv S g hg E)
  have hTrace :
      (∫ z : T × T, v (z.1-z.2) • B (insert m (insert p S)) z) =
      ∫ z : T × T, v (z.1-z.2) • gaussianCovarianceJointCumulant C
        (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra D d)
          (referenceUV_externalSubstitution P (ρ false z.2))
          (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra D d)
            (referenceUV_externalSubstitution P (ρ true z.1))
            (fun _ : Fin r => referenceUV_externalSubstitution P V))) := by
    apply integral_congr_ae
    filter_upwards [] with z
    apply congrArg (v (z.1-z.2) • ·)
    have H := referenceUV_gaussianCovarianceJointCumulant_insert_two_last
      C S p m hp hm hpm E (fun i => W i z) (hCom z) (referenceUV_externalSubstitution P V)
      (fun i => hBase i i.property z)
    change B (insert m (insert p S)) z = _ at H
    rw [H, hPlus z, hMinus z]
  have hEven (Z : Finset I) (z : T × T) : GrassmannEven (B Z z) := by
    let A (i : I) : Algebra.even D := ⟨X i z, hX i z⟩
    have he := nativeUVFormalLog_coeff_labels_eq_cumulant C P A Z
    change _ = B Z z at he
    rw [← he]
    exact Subtype.property _
  letI inputAddGroup : IsTopologicalAddGroup (Algebra D) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI jointAddGroup : IsTopologicalAddGroup (GaussianExternalAlgebra D d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI inputSMul : ContinuousSMul ℂ (Algebra D) := algebraContinuousSMul _
  letI jointSMul : ContinuousSMul ℂ (GaussianExternalAlgebra D d) := algebraContinuousSMul _
  letI outputRing : IsTopologicalRing (Algebra d) :=
    NonUnitalSeminormedRing.toIsTopologicalRing
  letI outputSMul : ContinuousSMul ℂ (Algebra d) := algebraContinuousSMul _
  have hContB (Z : Finset I) : Continuous (B Z) := by
    apply referenceUV_gaussianCumulant_continuous_of_words
    intro i
    have hρ (ω : Bool) : Continuous (ρ ω) := referenceUV_densityOnTorus_continuous L hL ambient ω
    have hx : Continuous (X i.val) := by
      unfold X
      split_ifs
      · letI inputRing : IsTopologicalRing (Algebra D) :=
          NonUnitalSeminormedRing.toIsTopologicalRing
        exact ((hρ true).comp continuous_fst).mul ((hρ false).comp continuous_snd)
      · exact (hρ true).comp continuous_fst
      · exact (hρ false).comp continuous_snd
      · exact continuous_const
    exact (referenceUV_externalSubstitution P).toLinearMap.continuous_of_finiteDimensional.comp hx
  have hScalar (Z : Finset I) (hZ : Z ⊆ S) (z : T × T) :
      (monomialBasis d).coord ∅ (B (insert p Z) z) = 0 ∧
      (monomialBasis d).coord ∅ (B (insert m Z) z) = 0 := by
    change grassmannScalarPart d (B (insert p Z) z) = 0 ∧
      grassmannScalarPart d (B (insert m Z) z) = 0
    constructor
    · have H := cumulant_insert_constant C Z p (fun hp' => hp (hZ hp'))
        (fun i => W i z) (hCom z) (referenceUV_externalSubstitution P V)
        (fun i hi => hBase i (hZ hi) z)
      change B (insert p Z) z = _ at H
      rw [H, hPlus z]
      exact topOneMarkedCumulant_scalar_zero_on Z.card L hL top h M ambient hh hambient v hv hev P true z.1
    · have H := cumulant_insert_constant C Z m (fun hm' => hm (hZ hm'))
        (fun i => W i z) (hCom z) (referenceUV_externalSubstitution P V)
        (fun i hi => hBase i (hZ hi) z)
      change B (insert m Z) z = _ at H
      rw [H, hMinus z]
      exact topOneMarkedCumulant_scalar_zero_on Z.card L hL top h M ambient hh hambient v hv hev P false z.2
  rw [hLHS, hFormal, map_add, quadratic_markedProducts_eq_zero S p m L v hv u hu B hContB hEven hScalar,
    add_zero, hTrace]

/-- Specialization of `nativeUVC3TopQuadraticCumulant_eq_markedTrace_on` to the transported band's carrier. -/
theorem nativeUVC3TopQuadraticCumulant_eq_markedTrace
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (hh : h ≤ (M+1 : ℕ))
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))) →ₗ[ℂ]
      GeneratorSpace d) (u : Finset (Fin (2*d))) (hu : u.card = 2) :
    let T := ReferenceUVSquareTorus L
    let D := Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M (M+1)
    let V := referenceDensityTorusInteraction L hL (M+1) 1 (referenceUV_potentialFourier L v)
    let ρ (ω : Bool) (z : T) := referenceUV_densityOnTorus L hL (M+1) ω z
    (monomialBasis d).coord u
      (gaussianCovarianceJointCumulant C (fun _ : Fin (r+1) => referenceUV_externalSubstitution P V)) =
    (monomialBasis d).coord u
      (∫ z : T × T, v (z.1-z.2) • gaussianCovarianceJointCumulant C
        (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra D d)
          (referenceUV_externalSubstitution P (ρ false z.2))
          (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra D d)
            (referenceUV_externalSubstitution P (ρ true z.1))
            (fun _ : Fin r => referenceUV_externalSubstitution P V)))) :=
  nativeUVC3TopQuadraticCumulant_eq_markedTrace_on
    r L hL top h M (M+1) hh le_rfl v hv hev P u hu

end TiltedIsing.Impl.Reference
