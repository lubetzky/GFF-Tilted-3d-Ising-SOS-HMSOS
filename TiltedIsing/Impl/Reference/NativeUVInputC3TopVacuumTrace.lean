-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopMarkedTrace
import TiltedIsing.Impl.Reference.NativeUVInputC3TopPinnedReadout
import TiltedIsing.Impl.Reference.NativeUVInputGaussianTrace
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import all TiltedIsing.Impl.Reference.NativeUVInputC3BareIntegratedLog
import all TiltedIsing.Impl.Reference.GMT20UVVacuumTrace
import all TiltedIsing.Impl.RG.ReferenceUVTorusCouplingTraceProductOrder
import Mathlib.Tactic

/-! # The opened vacuum coefficient on the transported C.3 band -/

public section

open MeasureTheory
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private noncomputable def topOneMarkedCumulant
    {r d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) (z : ReferenceUVSquareTorus L) : Algebra d :=
  let k := ambient
  let C := -nativeUVC3TopBandCovarianceOn L hL top h M k
  let V := referenceDensityTorusInteraction L hL k 1 (referenceUV_potentialFourier L v)
  gaussianCovarianceJointCumulant C
    (Fin.lastCases (referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL k ω z))
      (fun _ : Fin r => referenceUV_externalSubstitution P V))

private theorem topOneMarkedCumulant_scalar_zero_on
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ) (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) (z : ReferenceUVSquareTorus L) :
    grassmannScalarPart d (topOneMarkedCumulant (r := r) L hL top h M ambient v P ω z) = 0 := by
  classical
  let k := ambient
  let C := -nativeUVC3TopBandCovarianceOn L hL top h M k
  let V := referenceDensityTorusInteraction L hL k 1 (referenceUV_potentialFourier L v)
  let χ : Fin (0+1) → Bool := fun i => Fin.addCases (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => ω) i
  let φ : Fin (0+1) → ℝ × ℝ → ℂ := fun i => Fin.addCases (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
    (fun (_ : Fin 1) (_ : ℝ × ℝ) => (1 : ℂ)) i
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let μ := fun i : Fin (r+(0+1)) =>
    Measure.pi fun _ : ReferenceUVBareFinVertexSites r (0+1) i => m
  let W := fun i => referenceUV_externalSubstitution P
    (∫ x, referenceUV_bareSpatialVertex L hL k v χ φ i x ∂μ i)
  let D := referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL k ω z)
  let mark := (finSumFinEquiv (m := r) (n := 0+1)) (.inr (Fin.natAdd 0 (0 : Fin 1)))
  have hz := nativeUVC3TopMarkedOneSource_scalar_eq_zero_on r L hL top h M ambient hh hambient v hv hev P ω z
  change (monomialBasis d).coord ∅
    (gaussianCovarianceJointCumulant C (Function.update W mark D)) = 0 at hz
  have hm : mark = Fin.last r := by apply Fin.ext; rfl
  have hW : Function.update W mark D = Fin.lastCases D
      (fun _ : Fin r => referenceUV_externalSubstitution P V) := by
    rw [hm]
    funext i
    refine Fin.lastCases (motive := fun i => Function.update W (Fin.last r) D i =
      Fin.lastCases D (fun _ : Fin r => referenceUV_externalSubstitution P V) i) ?_ ?_ i
    · rw [Function.update_self, Fin.lastCases_last]
    · intro j
      rw [Function.update_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_last j)), Fin.lastCases_castSucc]
      have hj : Fin.castSucc j = (finSumFinEquiv (m := r) (n := 1)) (.inl j) := by
        apply Fin.ext
        rfl
      rw [hj]
      unfold W
      rw [referenceUV_bareSpatialVertex_integral_coupling L hL k v hv hev χ φ j]
  rw [hW] at hz
  exact hz

private theorem topOneMarkedCumulant_continuous
    {r d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) :
    Continuous (topOneMarkedCumulant (r := r) L hL top h M (M+1) v P ω) := by
  unfold topOneMarkedCumulant
  dsimp only
  apply referenceUV_gaussianCumulant_continuous_of_words
  intro i
  let k := Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))
  letI domainAddGroup : IsTopologicalAddGroup (Algebra k) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI jointAddGroup : IsTopologicalAddGroup (GaussianExternalAlgebra k d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI domainSMul : ContinuousSMul ℂ (Algebra k) := algebraContinuousSMul _
  letI jointSMul : ContinuousSMul ℂ (GaussianExternalAlgebra k d) := algebraContinuousSMul _
  by_cases hi : i = Fin.last r
  · subst i
    simp only [Fin.lastCases_last]
    exact (referenceUV_externalSubstitution P).toLinearMap.continuous_of_finiteDimensional.comp
      (referenceUV_densityOnTorus_continuous L hL (M+1) ω)
  · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    simp only [Fin.lastCases_castSucc]
    exact continuous_const

private theorem cumulant_insert_constant {I : Type*} [LinearOrder I] {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (S : Finset I) (a : I) (ha : a ∉ S)
    (W : I → GaussianExternalAlgebra n d) (hW : ∀ i j, Commute (W i) (W j))
    (V : GaussianExternalAlgebra n d) (hV : ∀ i ∈ S, W i = V) :
    gaussianCovarianceJointCumulant C (fun i : ↥(insert a S) => W i) =
      gaussianCovarianceJointCumulant C (Fin.lastCases (W a) (fun _ : Fin S.card => V)) := by
  let J : Fin S.card ≃ S := (finCongr (Fintype.card_coe S).symm).trans (Fintype.equivFin S).symm
  rw [referenceUV_gaussianCovarianceJointCumulant_insert_last C S a ha J W hW]
  rw [show (fun i => W (J i)) = fun _ => V from funext fun i => hV (J i) (J i).property]

private theorem scalarCouplingCumulant_eq_trace
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (hh : h ≤ (M+1 : ℕ))
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))) →ₗ[ℂ]
      GeneratorSpace d) :
    let T := ReferenceUVSquareTorus L
    let D := Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M (M+1)
    let V := referenceDensityTorusInteraction L hL (M+1) 1 (referenceUV_potentialFourier L v)
    let ρ (ω : Bool) (z : T) := referenceUV_densityOnTorus L hL (M+1) ω z
    grassmannScalarPart d
      (gaussianCovarianceJointCumulant C (fun _ : Fin (r+1) => referenceUV_externalSubstitution P V)) =
    grassmannScalarPart d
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
    (referenceDensityTorusInteraction_even_zeroScalar L hL (M+1) 1 (referenceUV_potentialFourier L v)).1
  have hX (i : I) (z : T × T) : GrassmannEven (X i z) := by
    unfold X
    split_ifs
    · exact (referenceUV_densityOnTorus_even L hL (M+1) true _).mul
        (referenceUV_densityOnTorus_even L hL (M+1) false _)
    · exact referenceUV_densityOnTorus_even L hL (M+1) true _
    · exact referenceUV_densityOnTorus_even L hL (M+1) false _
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
    L (M+1) C P (fun _ : I => V) (fun _ => hV) g p m hgp hgm hpm S hg hp hm v hv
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
  rw [hLHS, hFormal, hTrace, map_add, add_eq_left, map_sum]
  letI outputTopology : IsTopologicalRing (Algebra d) :=
    NonUnitalSeminormedRing.toIsTopologicalRing
  letI outputSMul : ContinuousSMul ℂ (Algebra d) := algebraContinuousSMul _
  letI inputAddGroup : IsTopologicalAddGroup (Algebra D) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI jointAddGroup : IsTopologicalAddGroup (GaussianExternalAlgebra D d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI inputSMul : ContinuousSMul ℂ (Algebra D) := algebraContinuousSMul _
  letI jointSMul : ContinuousSMul ℂ (GaussianExternalAlgebra D d) := algebraContinuousSMul _
  let read := (grassmannScalarPart d).toContinuousLinearMap
  have hContB (Z : Finset I) : Continuous (B Z) := by
    apply referenceUV_gaussianCumulant_continuous_of_words
    intro i
    have hρ (ω : Bool) : Continuous (ρ ω) := referenceUV_densityOnTorus_continuous L hL (M+1) ω
    have hx : Continuous (X i.val) := by
      unfold X
      split_ifs
      · letI inputTopology : IsTopologicalRing (Algebra D) :=
          NonUnitalSeminormedRing.toIsTopologicalRing
        exact ((hρ true).comp continuous_fst).mul ((hρ false).comp continuous_snd)
      · exact (hρ true).comp continuous_fst
      · exact (hρ false).comp continuous_snd
      · exact continuous_const
    exact (referenceUV_externalSubstitution P).toLinearMap.continuous_of_finiteDimensional.comp hx
  refine Finset.sum_eq_zero fun b hb => ?_
  have hsum : b.1 + b.2 = referenceUV_labelIndex S := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
  have h₁ : b.1 ≤ referenceUV_labelIndex S := hsum ▸ le_add_right le_rfl
  have hZ : b.1.support ⊆ S := by
    simpa only [referenceUV_labelIndex_support] using Finsupp.support_mono h₁
  have hz (z : T × T) : read (B (insert p b.1.support) z) = 0 := by
    have He := cumulant_insert_constant C b.1.support p (fun hp' => hp (hZ hp'))
      (fun i => W i z) (hCom z) (referenceUV_externalSubstitution P V)
      (fun i hi => hBase i (hZ hi) z)
    have H := congrArg (grassmannScalarPart d) He
    change read (B (insert p b.1.support) z) = _ at H
    refine H.trans ?_
    rw [hPlus z]
    exact topOneMarkedCumulant_scalar_zero_on b.1.support.card L hL top h M (M+1) hh le_rfl v hv hev P true z.1
  let F (z : T × T) := v (z.1-z.2) • (B (insert p b.1.support) z * B (insert m b.2.support) z)
  have hi : Integrable F :=
    ((hv.comp (continuous_fst.sub continuous_snd)).smul
      ((hContB _).mul (hContB _))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change read (∫ z, F z) = 0
  refine (read.integral_comp_comm hi).symm.trans ?_
  have hzero (z : T × T) : read (F z) = 0 := by
    change read (v (z.1-z.2) • (B (insert p b.1.support) z * B (insert m b.2.support) z)) = 0
    rw [read.map_smul]
    have hm (x y : Algebra d) : read (x*y) = read x * read y := by
      change grassmannScalarPart d (x*y) = _
      simp [read, grassmannScalarPart_eq_augmentation]
    rw [hm, hz, zero_mul, smul_zero]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall hzero)) ?_
  exact integral_zero _ _

private theorem scalarTrace_readout
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (hh : h ≤ (M+1 : ℕ))
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))) →ₗ[ℂ]
      GeneratorSpace d)
    (j : Fin 0 ⊕ Fin 2) :
    let u : Finset (Fin (2*d)) := ∅
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL (M+1) a.1 a.2 x)
    let T := fun β => referenceUV_exteriorCoefficientTest u β Q (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
    let χ := Fin.addCases (Fin.elim0 : Fin 0 → Bool) (fun i : Fin 2 => decide (i = 0))
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M (M+1)
    let V := referenceDensityTorusInteraction L hL (M+1) 1 (referenceUV_potentialFourier L v)
    let S := ReferenceUVSquareTorus L
    let ρ := referenceUV_densityOnTorus L hL (M+1)
    let A := Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))
    (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_restoredLabeledSourceTrace L v
        (nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ β j)]) =
    (r.factorial : ℂ)⁻¹ * (monomialBasis d).coord u
      (∫ z : S × S, v (z.1-z.2) • gaussianCovarianceJointCumulant C
        (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d)
          (referenceUV_externalSubstitution P (ρ false z.2))
          (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d)
            (referenceUV_externalSubstitution P (ρ true z.1))
            (fun _ : Fin r => referenceUV_externalSubstitution P V)))) := by
  classical
  intro u Q T χ C V S D A
  let φ : Fin 0 → ℝ × ℝ → ℂ := Fin.elim0
  let κ : Fin 0 → Bool := Fin.elim0
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  have h2 := nativeUVC3TopRestoredLabeledSourceTrace_pair (r := r) L hL top h M hh
    v hv hev κ φ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) u j P
  let mark (i : Fin 2) : Fin (r+2) := (finSumFinEquiv (m := r) (n := 2)) (.inr (Fin.natAdd 0 i))
  let φ₀ : Fin (0+2) → ℝ × ℝ → ℂ := Fin.addCases φ (fun (_ : Fin 2) (_ : ℝ × ℝ) => 1)
  let W (i : Fin (r+2)) := referenceUV_externalSubstitution P
    (∫ x, referenceUV_bareSpatialVertex L hL (M+1) v χ φ₀ i x
      ∂(Measure.pi fun _ : ReferenceUVBareFinVertexSites r 2 i => m))
  let Z (z : S × S) := Function.update (Function.update W (mark 0)
    (referenceUV_externalSubstitution P (D true z.1))) (mark 1)
    (referenceUV_externalSubstitution P (D false z.2))
  change (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ;
    referenceUV_restoredLabeledSourceTrace L v
      (nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ β j)]) =
    ((r.factorial : ℂ)*((0).factorial : ℂ))⁻¹ * (monomialBasis d).coord u
      (∫ z : S × S, v (z.1-z.2) • gaussianCovarianceJointCumulant C (Z z)) at h2
  have hp : mark 0 = Fin.castSucc (Fin.last r) := by apply Fin.ext; rfl
  have hm : mark 1 = Fin.last (r+1) := by apply Fin.ext; rfl
  have hZ (z : S × S) :
      Z z = fun i => referenceUV_externalSubstitution P
        (Fin.lastCases (D false z.2) (Fin.lastCases (D true z.1) (fun _ : Fin r => V)) i) := by
    funext i
    unfold Z
    rw [hp, hm]
    refine Fin.lastCases (motive := fun i =>
      Function.update (Function.update W (Fin.castSucc (Fin.last r))
        (referenceUV_externalSubstitution P (D true z.1))) (Fin.last (r+1))
        (referenceUV_externalSubstitution P (D false z.2)) i =
        referenceUV_externalSubstitution P (Fin.lastCases (D false z.2)
          (Fin.lastCases (D true z.1) (fun _ : Fin r => V)) i)) ?_ ?_ i
    · simp only [Function.update_self, Fin.lastCases_last]
    · intro i
      rw [Function.update_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_last i)), Fin.lastCases_castSucc]
      refine Fin.lastCases (motive := fun i =>
        Function.update W (Fin.castSucc (Fin.last r)) (referenceUV_externalSubstitution P (D true z.1))
          (Fin.castSucc i) =
        referenceUV_externalSubstitution P (Fin.lastCases (D true z.1) (fun _ : Fin r => V) i)) ?_ ?_ i
      · simp only [Function.update_self, Fin.lastCases_last]
      · intro k
        have hne : Fin.castSucc (Fin.castSucc k) ≠ Fin.castSucc (Fin.last r) :=
          fun h => (Fin.ne_of_lt (Fin.castSucc_lt_last k)) (Fin.castSucc_injective _ h)
        rw [Function.update_of_ne hne, Fin.lastCases_castSucc]
        change W ((finSumFinEquiv (m := r) (n := 2)) (.inl k)) =
          referenceUV_externalSubstitution P V
        unfold W
        rw [referenceUV_bareSpatialVertex_integral_coupling L hL (M+1) v hv hev χ φ₀ k]
  have hArg (z : S × S) :
      Z z = Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d)
        (referenceUV_externalSubstitution P (D false z.2))
        (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d)
          (referenceUV_externalSubstitution P (D true z.1))
          (fun _ : Fin r => referenceUV_externalSubstitution P V)) := by
    rw [hZ z, externalSubstitution_finLastCases, externalSubstitution_finLastCases]
  simp only [hArg, Nat.factorial_zero, Nat.cast_one, mul_one] at h2
  exact h2

/-- Opening one vacuum interaction tests the signed two-source
coefficient on the transported band. The two source orders and the
restored translation supply the factor `2 * L^2`. -/
theorem nativeUVC3TopVacuumCoeff_succ
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M r : ℕ)
    (hh : h ≤ (M+1 : ℕ))
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (vInf : ℝ) (hbound : ∀ z, ‖v z‖ ≤ vInf) :
    let χ : Fin 2 → Bool := Fin.addCases (motive := fun _ : Fin (0+2) => Bool)
      (Fin.elim0 : Fin 0 → Bool) (fun i : Fin 2 => decide (i = 0))
    (↑(r+1) : ℂ) * grassmannScalarPart _
      (diracSuccessiveConnectedCoefficient [-nativeUVC3TopBandCovarianceOn L hL top h M (M+1)]
        (referenceDensityTorusInteraction L hL (M+1) 1 (referenceUV_potentialFourier L v)) (r+1)) =
      (2 : ℂ) * (L : ℂ)^2 *
        ∫ᵛ z, v z ∂[ContinuousLinearMap.mul ℝ ℂ;
          (referenceUV_symmetrizeCoefficient
            (nativeUVC3TopOrderedCoefficient (r := r) L hL v top h M) χ Fin.elim0 (.inr 1)).map
            (referenceUV_torusScalarDisplacement L)] := by
  classical
  intro χ
  let d := Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))
  let J : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := LinearMap.id
  let C := -nativeUVC3TopBandCovarianceOn L hL top h M (M+1)
  let V := referenceDensityTorusInteraction L hL (M+1) 1 (referenceUV_potentialFourier L v)
  let j : Fin 0 ⊕ Fin 2 := .inr 1
  let α : Fin 0 → Bool × Bool := Fin.elim0
  let W := nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α j
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hread := scalarTrace_readout r L hL top h M hh v hv hev J j
  have htr := scalarCouplingCumulant_eq_trace r L hL top h M hh v hv hev J
  have hconn : diracSuccessiveConnectedCoefficient [C] V (r+1) =
      ((r+1).factorial : ℂ)⁻¹ •
        gaussianCovarianceJointCumulant C
          (fun _ : Fin (r+1) => referenceUV_externalSubstitution J V) := by
    rw [← diracConnectedCoefficient_eq_cumulant]
    have hdiag : diracFieldDiagonal d =
        LinearMap.inl ℂ (GeneratorSpace d) (GeneratorSpace d) +
          (LinearMap.inr ℂ (GeneratorSpace d) (GeneratorSpace d)).comp J := by
      ext x <;> simp [diracFieldDiagonal, J]
    simp only [diracSuccessiveConnectedCoefficient, diracLogMomentCoefficient,
      diracConnectedCoefficient, diracSuccessiveMoment, diracGaussianIntegration,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_pow,
      referenceUV_externalSubstitution]
    rw [show diracFieldDiagonal (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))) = _ from hdiag]
  have hp : (r.factorial : ℂ)⁻¹ *
      grassmannScalarPart d (gaussianCovarianceJointCumulant C
        (fun _ : Fin (r+1) => referenceUV_externalSubstitution J V)) =
      (↑(r+1) : ℂ) * grassmannScalarPart d (diracSuccessiveConnectedCoefficient [C] V (r+1)) := by
    rw [hconn, map_smul, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
    have hr : (↑(r+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    have hf : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
    field_simp
  let u : Finset (Fin (2*d)) := ∅
  have hCoordOne : (monomialBasis d).coord u (1 : Algebra d) = 1 := by
    change (monomialBasis d).coord ∅ (1 : Algebra d) = 1
    rw [← monomialBasis_empty d]
    simp
  have hone (β : Fin 0 → Bool × Bool) (x : (Fin 0 ⊕ Fin 0) → ℝ × ℝ) :
      referenceUV_exteriorCoefficientTest u β
        (fun a y => J (referenceUV_positionFieldVector L hL (M+1) a.1 a.2 y))
        (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) x = 1 := by
    simp only [referenceUV_exteriorCoefficientTest, Fintype.prod_empty, one_mul,
      ExteriorAlgebra.ιMulti_zero_apply, hCoordOne]
  have htrace : (∫ᵛ x, (1 : ℂ) ∂[B; referenceUV_restoredLabeledSourceTrace (q := 0) L v W]) =
      (r.factorial : ℂ)⁻¹ *
        grassmannScalarPart d (gaussianCovarianceJointCumulant C
          (fun _ : Fin (r+1) => referenceUV_externalSubstitution J V)) := by
    rw [htr]
    dsimp only at hread
    change (∑ β : Fin 0 → Bool × Bool, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β
      (fun a y => J (referenceUV_positionFieldVector L hL (M+1) a.1 a.2 y))
      (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) x ∂[B; referenceUV_restoredLabeledSourceTrace (q := 0) L v
        (nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ β j)]) = _ at hread
    simp only [hone] at hread
    rw [Fintype.sum_eq_single α (fun β hβ => (hβ (Subsingleton.elim β α)).elim)] at hread
    exact hread
  have hir : IsFiniteMeasure W.variation :=
    topFullCoefficient_finiteVariation L hL v hv top h M χ α j
  let D := referenceUV_torusScalarDisplacement L
  let F (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) := v (D x)
  have hF : Measurable F := hv.measurable.comp (referenceUV_torusScalarDisplacement_measurable L)
  have hf (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) : v (referenceUV_sourcePairDisplacement (f := 0) (q := 0) L x) = F x := by
    change v (referenceUV_toSquareTorus L (x (.inr 0) - x (.inr 1))) = _
    have he : referenceUV_toSquareTorus L (x (.inr 0) - x (.inr 1)) = -D x := by
      rw [show x (.inr 0) - x (.inr 1) = -(x (.inr 1)-x (.inr 0)) by abel]
      simp [D, referenceUV_torusScalarDisplacement, referenceUV_toSquareTorus]
    rw [he]
    exact hev (D x)
  have hI : W.Integrable (fun x => (2 : ℂ) * F x) :=
    (Integrable.of_bound hF.aestronglyMeasurable vInf
      (Filter.Eventually.of_forall fun x => hbound (D x))).const_mul 2
  let keep := fun x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ => x ∘ (referenceUV_keepSourcePair (f := 0) (q := 0))
  have hkeep : Measurable keep := Measurable.of_eval fun i => measurable_pi_apply _
  have htest :
      (∫ᵛ x, (1 : ℂ) ∂[B; referenceUV_restoredLabeledSourceTrace (q := 0) L v W]) =
        2 * ∫ᵛ x, F x ∂[B; W] := by
    unfold referenceUV_restoredLabeledSourceTrace
    norm_num only [Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat]
    simp_rw [hf]
    rw [referenceUV_pair_weightedPushforward W _ hI keep hkeep _ measurable_const 1 (by simp)]
    simp only [one_mul]
    rw [referenceUV_pair_const_mul]
    exact Integrable.of_bound hF.aestronglyMeasurable vInf
      (Filter.Eventually.of_forall fun x => hbound (D x))
  have hmap := referenceUV_torusScalarDisplacement_map_reanchor L j W
  haveI : Nonempty (Fin (r+2)) := ⟨⟨0, by omega⟩⟩
  rw [show referenceUV_wrappedCoefficientReanchor L j W =
    (L : ℂ)^2 • referenceUV_symmetrizeCoefficient (nativeUVC3TopOrderedCoefficient (r := r) L hL v top h M) χ α j from
      nativeUVC3TopFullCoefficient_wrapped_eq_pinned L hL v hv χ α top h M j j,
    VectorMeasure.map_smul] at hmap
  have hpair : (∫ᵛ x, F x ∂[B; W]) =
      (L : ℂ)^2 * ∫ᵛ x, v x ∂[B; ((referenceUV_symmetrizeCoefficient (nativeUVC3TopOrderedCoefficient (r := r) L hL v top h M) χ α j).map D)] := by
    rw [← VectorMeasure.integral_map (referenceUV_torusScalarDisplacement_measurable L)
      hv.measurable.aestronglyMeasurable
      (Integrable.of_bound hF.aestronglyMeasurable vInf
        (Filter.Eventually.of_forall fun x => hbound (D x)))]
    change (∫ᵛ x, v x ∂[B; W.map D]) = _
    rw [← hmap, show (L : ℂ)^2 = ((L^2 : ℝ) : ℂ) by push_cast; rfl,
      referenceUV_pair_real_smul_vectorMeasure]
  dsimp only [C] at hp htrace
  rw [← hp, ← htrace, htest, hpair]
  ring

end TiltedIsing.Impl.Reference
