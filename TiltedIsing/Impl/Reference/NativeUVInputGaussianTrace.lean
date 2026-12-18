-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3FormalBlocks
import all TiltedIsing.Impl.Reference.NativeUVInputC3BareIntegratedLog
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import TiltedIsing.Impl.RG.ReferenceUVFormalTraceProductCoefficients
import TiltedIsing.Impl.RG.ReferenceUVTorusSingleMarkedReadout
import Mathlib.Tactic

/-! # Polarized coupling insertions for a specified finite Gaussian covariance -/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem nativeUVGaussianFormalLog_coeff_productSlot
    {n d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (C : Matrix (Fin n) (Fin n) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (X : V → Algebra n) (heven : ∀ i, GrassmannEven (X i)) (g p m : V)
    (hproduct : X g = X p * X m) (a : V →₀ ℕ) :
    let W := referenceUV_formalSourceLog
      (referenceUV_exponentialPartition (nativeUVIntegration C P) (fun i => ⟨X i, heven i⟩))
    coeff (a + Finsupp.single g 1) W * ((a g + 1 : ℕ) : Algebra.even d) =
      coeff (a + Finsupp.single p 1 + Finsupp.single m 1) W *
        (((a + Finsupp.single p 1 : V →₀ ℕ) m + 1 : ℕ) : Algebra.even d) *
        ((a p + 1 : ℕ) : Algebra.even d) +
      ∑ b ∈ Finset.HasAntidiagonal.antidiagonal a,
        coeff (b.1 + Finsupp.single p 1) W * ((b.1 p + 1 : ℕ) : Algebra.even d) *
          (coeff (b.2 + Finsupp.single m 1) W * ((b.2 m + 1 : ℕ) : Algebra.even d)) := by
  intro W
  let A (i : V) : Algebra.even n := ⟨X i, heven i⟩
  let E := nativeUVIntegration C P
  let Z₀ := referenceUV_exponentialPartition E A
  have hconst : Z₀.constantCoeff = 1 := nativeUVExponentialPartition_constantCoeff C P A
  obtain ⟨Z, hZ⟩ := isUnit_iff_constantCoeff.mpr (hconst.symm ▸ isUnit_one)
  have hprod : A g = ∑ _i ∈ ({()} : Finset Unit), (1 : ℂ) • (A p * A m) := by
    apply Subtype.ext
    simpa only [Finset.sum_singleton, one_smul, Subalgebra.coe_mul] using hproduct
  have hpart := referenceUV_exponentialPartition_interactionDerivative E A g
    ({()} : Finset Unit) (fun _ => p) (fun _ => m) (fun _ => 1) hprod
  have hder (i : V) : pderiv i W = referenceUV_logDerivative Z i := by
    change pderiv i (referenceUV_formalSourceLog Z₀) = _
    rw [← hZ]
    exact referenceUV_pderiv_formalSourceLog Z (hZ.symm ▸ hconst) i
  have H : pderiv g W = pderiv p (pderiv m W) + pderiv p W * pderiv m W := by
    rw [hder g, hder m, hder p, ← referenceUV_mixed_logDerivative, referenceUV_logDerivative, hZ]
    simpa only [Finset.sum_singleton, one_smul] using
      congrArg (fun F => (↑Z⁻¹ : MvPowerSeries V (Algebra.even d)) * F) hpart
  simpa only [coeff_pderiv, referenceUV_coeff_formalTraceProduct, Nat.cast_add, Nat.cast_one]
    using congrArg (coeff a) H

private theorem labelIndex_insert_add_single {V : Type*} [DecidableEq V]
    (S : Finset V) (i : V) (hi : i ∉ S) :
    referenceUV_labelIndex (insert i S) = referenceUV_labelIndex S + Finsupp.single i 1 := by
  ext l
  by_cases hl : l = i
  · subst l
    simp [hi]
  · simp [hl, Ne.symm hl, Finsupp.single_eq_of_ne]

/-- At a polarized coefficient, the opening of one coupling vertex
gives a single block with both source labels and products over
ordered splittings of the original labels into disjoint subsets.
The insertion positions can be fixed before evaluating this formula. -/
theorem nativeUVGaussianFormalSourceLog_labels_productSlot
    {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra n)
    (heven : ∀ i, GrassmannEven (X i)) (g p m : V)
    (hproduct : X g = X p * X m) (S : Finset V) (hg : g ∉ S) (hp : p ∉ S) (hm : m ∉ S)
    (hpm : p ≠ m) :
    let W := referenceUV_formalSourceLog (referenceUV_exponentialPartition (nativeUVIntegration C P) (fun i => ⟨X i, heven i⟩))
    let K := fun T : Finset V => coeff (referenceUV_labelIndex T) W
    K (insert g S) = K (insert m (insert p S)) +
      ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
        K (insert p b.1.support) * K (insert m b.2.support) := by
  classical
  intro W K
  let a := referenceUV_labelIndex S
  have ha (i : V) (hi : i ∉ S) : a i = 0 := by simp [a, hi]
  have hUniv : a ≤ referenceUV_labelIndex (Finset.univ : Finset V) := by
    intro i
    simp only [a, referenceUV_labelIndex_apply, Finset.mem_univ, ite_true]
    split_ifs <;> omega
  have hS₁ : a + Finsupp.single g 1 = referenceUV_labelIndex (insert g S) :=
    (labelIndex_insert_add_single S g hg).symm
  have hS₂ : a + Finsupp.single p 1 + Finsupp.single m 1 =
      referenceUV_labelIndex (insert m (insert p S)) := by
    rw [labelIndex_insert_add_single (insert p S) m (by simp [hm, Ne.symm hpm]),
      labelIndex_insert_add_single S p hp]
  have hcoeff := nativeUVGaussianFormalLog_coeff_productSlot
    C P X heven g p m hproduct a
  dsimp only at hcoeff
  change coeff (a + Finsupp.single g 1) W * _ = _ at hcoeff
  rw [hS₁, hS₂, ha g hg, ha p hp] at hcoeff
  have hm' : (a + Finsupp.single p 1 : V →₀ ℕ) m = 0 := by
    simp [ha m hm, Finsupp.single_eq_of_ne, hpm, Ne.symm hpm]
  rw [hm'] at hcoeff
  simp only [Nat.zero_add, Nat.cast_one, mul_one] at hcoeff
  refine hcoeff.trans ?_
  apply congrArg (fun z => K (insert m (insert p S)) + z)
  apply Finset.sum_congr rfl
  intro b hb
  have hsum : b.1 + b.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
  have h₁ : b.1 ≤ a := hsum ▸ le_add_right le_rfl
  have h₂ : b.2 ≤ a := hsum ▸ le_add_left le_rfl
  have hp₁ : b.1 p = 0 := Nat.eq_zero_of_le_zero (by simpa only [ha p hp] using h₁ p)
  have hm₂ : b.2 m = 0 := Nat.eq_zero_of_le_zero (by simpa only [ha m hm] using h₂ m)
  have hP : p ∉ b.1.support := Finsupp.notMem_support_iff.mpr hp₁
  have hM : m ∉ b.2.support := Finsupp.notMem_support_iff.mpr hm₂
  simp only [K, hp₁, hm₂, Nat.zero_add, Nat.cast_one, mul_one,
    labelIndex_insert_add_single _ p hP, labelIndex_insert_add_single _ m hM,
    referenceUV_labelIndex_support_of_le _ (h₁.trans hUniv),
    referenceUV_labelIndex_support_of_le _ (h₂.trans hUniv)] <;> rfl

/-- The corresponding moment–cumulant identity on actual torus words.
The opening is performed before integration over the two density
positions, so coincidence of those positions is allowed. -/
theorem nativeUVGaussianCumulant_labels_productSlot
    {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra n)
    (heven : ∀ i, GrassmannEven (X i)) (g p m : V)
    (hproduct : X g = X p * X m) (S : Finset V) (hg : g ∉ S) (hp : p ∉ S) (hm : m ∉ S)
    (hpm : p ≠ m) :
    let K := fun T : Finset V =>
      gaussianCovarianceJointCumulant C (fun i : T => referenceUV_externalSubstitution P (X i))
    K (insert g S) = K (insert m (insert p S)) +
      ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
        K (insert p b.1.support) * K (insert m b.2.support) := by
  intro K
  let W := referenceUV_formalSourceLog (referenceUV_exponentialPartition (nativeUVIntegration C P) (fun i => ⟨X i, heven i⟩))
  let E : Algebra.even d →ₐ[ℂ] Algebra d := (Algebra.even d).val
  let A (T : Finset V) := coeff (referenceUV_labelIndex T) W
  have hK (T : Finset V) : E (A T) = K T :=
    nativeUVFormalLog_coeff_labels_eq_cumulant C P (fun i => ⟨X i, heven i⟩) T
  have h := nativeUVGaussianFormalSourceLog_labels_productSlot
    C P X heven g p m hproduct S hg hp hm hpm
  change A (insert g S) = A (insert m (insert p S)) +
    ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
      A (insert p b.1.support) * A (insert m b.2.support) at h
  have h' := congrArg E h
  simpa only [map_add, map_sum, map_mul, hK] using h'

/-- Integrating the marked product-slot identity over a compact
position space retains both the trace term and every disconnected
product term. The weight may be the periodized potential of the two
marked density positions. -/
theorem nativeUVGaussianCumulant_integral_productSlot
    {Z V : Type*} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [Fintype V] [LinearOrder V] {d : ℕ}
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Z → Algebra n)
    (hX : ∀ i, Continuous (X i)) (heven : ∀ i z, GrassmannEven (X i z)) (g p m : V)
    (hproduct : ∀ z, X g z = X p z * X m z)
    (S : Finset V) (hg : g ∉ S) (hp : p ∉ S) (hm : m ∉ S) (hpm : p ≠ m)
    (μ : Measure Z) [IsFiniteMeasure μ] (v : Z → ℂ) (hv : Continuous v) :
    let K := fun (T : Finset V) z =>
      gaussianCovarianceJointCumulant C (fun i : T => referenceUV_externalSubstitution P (X i z))
    (∫ z, v z • K (insert g S) z ∂μ) =
      (∫ z, v z • K (insert m (insert p S)) z ∂μ) +
      ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
        ∫ z, v z • (K (insert p b.1.support) z * K (insert m b.2.support) z) ∂μ := by
  intro K
  letI inputAddGroup : IsTopologicalAddGroup (Algebra n) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI inputSMul : ContinuousSMul ℂ (Algebra n) := algebraContinuousSMul _
  letI jointAddGroup : IsTopologicalAddGroup (GaussianExternalAlgebra n d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI jointSMul : ContinuousSMul ℂ (GaussianExternalAlgebra n d) := algebraContinuousSMul _
  letI outputTopology : IsTopologicalRing (Algebra d) :=
    NonUnitalSeminormedRing.toIsTopologicalRing
  letI outputSMul : ContinuousSMul ℂ (Algebra d) := algebraContinuousSMul _
  have hK (T : Finset V) : Continuous (K T) := by
    apply referenceUV_gaussianCumulant_continuous_of_words
    intro i
    exact (referenceUV_externalSubstitution P).toLinearMap.continuous_of_finiteDimensional.comp (hX i)
  have hpoint (z : Z) : K (insert g S) z = K (insert m (insert p S)) z +
      ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
        K (insert p b.1.support) z * K (insert m b.2.support) z :=
    nativeUVGaussianCumulant_labels_productSlot C P (fun i => X i z)
      (fun i => heven i z) g p m (hproduct z) S hg hp hm hpm
  have hi (b : (V →₀ ℕ) × (V →₀ ℕ)) : Integrable (fun z =>
      v z • (K (insert p b.1.support) z * K (insert m b.2.support) z)) μ :=
    (hv.smul ((hK _).mul (hK _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun z => v z • K (insert m (insert p S)) z) μ :=
    (hv.smul (hK _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hpoint, smul_add, Finset.smul_sum]
  let B := Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S)
  exact (integral_add hj (integrable_finsetSum B (fun b _ => hi b))).trans
    (congrArg ((∫ z, v z • K (insert m (insert p S)) z ∂μ) + ·)
      (integral_finsetSum B (fun b _ => hi b)))

/-- For the actual torus density words, the polarized insertion of one
interaction integrates to the two-source trace and the products of the
opposite-source marked cumulants. The periodized potential is tested
at the two density positions throughout the identity. -/
theorem nativeUVGaussianCumulant_integral_densityPair
    {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ)
    (C : Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) ℂ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (Y : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (Y i)) (g p m : V)
    (hgp : g ≠ p) (hgm : g ≠ m) (hpm : p ≠ m)
    (S : Finset V) (hg : g ∉ S) (hp : p ∉ S) (hm : m ∉ S)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) :
    let Z := ReferenceUVSquareTorus L × ReferenceUVSquareTorus L
    let ρp := referenceUV_densityOnTorus L hL M true
    let ρm := referenceUV_densityOnTorus L hL M false
    let X := fun i (z : Z) =>
      if i = g then ρp z.1 * ρm z.2 else if i = p then ρp z.1 else if i = m then ρm z.2 else Y i
    let K := fun (T : Finset V) z =>
      gaussianCovarianceJointCumulant C (fun i : T => referenceUV_externalSubstitution P (X i z))
    (∫ z : Z, v (z.1-z.2) • K (insert g S) z) =
      (∫ z : Z, v (z.1-z.2) • K (insert m (insert p S)) z) +
      ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
        ∫ z : Z, v (z.1-z.2) • (K (insert p b.1.support) z * K (insert m b.2.support) z) := by
  intro Z ρp ρm X K
  letI inputTopology :
      IsTopologicalRing (Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) :=
    NonUnitalSeminormedRing.toIsTopologicalRing
  have hρ (ω : Bool) : Continuous (referenceUV_densityOnTorus L hL M ω) :=
    referenceUV_densityOnTorus_continuous L hL M ω
  have hX (i : V) : Continuous (X i) := by
    unfold X
    split_ifs
    · exact ((hρ true).comp continuous_fst).mul ((hρ false).comp continuous_snd)
    · exact (hρ true).comp continuous_fst
    · exact (hρ false).comp continuous_snd
    · exact continuous_const
  have hXeven (i : V) (z : Z) : GrassmannEven (X i z) := by
    unfold X
    split_ifs
    · exact (referenceUV_densityOnTorus_even L hL M true z.1).mul
        (referenceUV_densityOnTorus_even L hL M false z.2)
    · exact referenceUV_densityOnTorus_even L hL M true z.1
    · exact referenceUV_densityOnTorus_even L hL M false z.2
    · exact heven i
  have hprod (z : Z) : X g z = X p z * X m z := by
    simp [X, Ne.symm hgp, Ne.symm hgm, Ne.symm hpm]
  exact nativeUVGaussianCumulant_integral_productSlot C P X hX hXeven
    g p m hprod S hg hp hm hpm volume (fun z => v (z.1-z.2))
    (hv.comp (continuous_fst.sub continuous_snd))

/-- Integration of the opened density pair on the left of the product
rule inserts the original Fourier interaction at the coupling label. -/
theorem nativeUVGaussianCumulant_insertInteraction_eq_integral_densityPair
    {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (L : ℝ) [hL : Fact (0 < L)] (M : ℕ)
    (C : Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL.out M)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL.out M))) ℂ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL.out M)) →ₗ[ℂ]
      GeneratorSpace d)
    (Y : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL.out M)))
    (g : V) (S : Finset V) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) :
    let K := fun W => gaussianCovarianceJointCumulant C
      (fun i : ↥(insert g S : Finset V) =>
        referenceUV_externalSubstitution P (if i.val = g then W else Y i))
    K (referenceDensityTorusInteraction L hL.out M 1 (referenceUV_potentialFourier L v)) =
      ∫ z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L, v (z.1-z.2) •
        K (referenceUV_densityOnTorus L hL.out M true z.1 *
          referenceUV_densityOnTorus L hL.out M false z.2) := by
  classical
  intro K
  letI inputTopology :
      IsTopologicalRing (Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL.out M))) :=
    NonUnitalSeminormedRing.toIsTopologicalRing
  letI outputAddGroup : IsTopologicalAddGroup (Algebra d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI outputSMul : ContinuousSMul ℂ (Algebra d) := algebraContinuousSMul _
  letI inputSMul :
      ContinuousSMul ℂ (Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL.out M))) :=
    algebraContinuousSMul _
  let g₀ : ↥(insert g S : Finset V) := ⟨g, Finset.mem_insert_self _ _⟩
  let F := firstSourceCumulantMultilinear (externalCovarianceFunctional (d := d) C)
    (V := ↥(insert g S))
  let sub := referenceUV_externalSubstitution P
  let G := (F.toLinearMap (fun i : ↥(insert g S : Finset V) => sub (Y i)) g₀).comp sub.toLinearMap
  have hG (W : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL.out M))) :
      G W = K W := by
    change F (Function.update (fun i : ↥(insert g S : Finset V) => sub (Y i)) g₀ (sub W)) = _
    rw [firstSourceCumulantMultilinear_gaussian]
    congr 1
    funext i
    by_cases hi : i = g₀
    · subst i
      simp [g₀, sub]
    · have hv : i.val ≠ g := fun h => hi (Subtype.ext h)
      simp [Function.update_of_ne hi, hv, sub]
  let Z := ReferenceUVSquareTorus L × ReferenceUVSquareTorus L
  let A (z : Z) := referenceUV_densityOnTorus L hL.out M true z.1 *
    referenceUV_densityOnTorus L hL.out M false z.2
  let T (z : Z) := v (z.1-z.2) • A z
  have hA : Continuous A :=
    ((referenceUV_densityOnTorus_continuous L hL.out M true).comp continuous_fst).mul
      ((referenceUV_densityOnTorus_continuous L hL.out M false).comp continuous_snd)
  have hi : Integrable T :=
    ((hv.comp (continuous_fst.sub continuous_snd)).smul hA).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← hG, ← referenceUV_bareInteraction_integral_eq_fourier L M v hv]
  let G' := G.toContinuousLinearMap
  change G' (∫ z : Z, T z) = _
  refine (G'.integral_comp_comm hi).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [] with z
  change G (v (z.1-z.2) • A z) = v (z.1-z.2) • K (A z)
  rw [map_smul, hG]

/-- On the actual Fourier carrier, the polarized trace–product formula
with the original interaction insertion on its left and the two
spatial density positions on its right. -/
theorem nativeUVGaussianCumulant_insertInteraction_traceProduct
    {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (L : ℝ) [hL : Fact (0 < L)] (M : ℕ)
    (C : Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL.out M)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL.out M))) ℂ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL.out M)) →ₗ[ℂ]
      GeneratorSpace d)
    (Y : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL.out M)))
    (heven : ∀ i, GrassmannEven (Y i)) (g p m : V)
    (hgp : g ≠ p) (hgm : g ≠ m) (hpm : p ≠ m)
    (S : Finset V) (hg : g ∉ S) (hp : p ∉ S) (hm : m ∉ S)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) :
    let Z := ReferenceUVSquareTorus L × ReferenceUVSquareTorus L
    let ρp := referenceUV_densityOnTorus L hL.out M true
    let ρm := referenceUV_densityOnTorus L hL.out M false
    let X := fun i (z : Z) =>
      if i = g then ρp z.1 * ρm z.2 else if i = p then ρp z.1 else if i = m then ρm z.2 else Y i
    let K := fun (T : Finset V) z =>
      gaussianCovarianceJointCumulant C (fun i : T => referenceUV_externalSubstitution P (X i z))
    gaussianCovarianceJointCumulant C (fun i : ↥(insert g S : Finset V) =>
      referenceUV_externalSubstitution P (if i.val = g then
        referenceDensityTorusInteraction L hL.out M 1 (referenceUV_potentialFourier L v) else Y i)) =
      (∫ z : Z, v (z.1-z.2) • K (insert m (insert p S)) z) +
      ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
        ∫ z : Z, v (z.1-z.2) • (K (insert p b.1.support) z * K (insert m b.2.support) z) := by
  intro Z ρp ρm X K
  refine (nativeUVGaussianCumulant_insertInteraction_eq_integral_densityPair
    L M C P Y g S v hv).trans ?_
  refine Eq.trans ?_ (nativeUVGaussianCumulant_integral_densityPair
    L hL.out M C P Y heven g p m hgp hgm hpm S hg hp hm v hv)
  apply integral_congr_ae
  filter_upwards [] with z
  apply congrArg (v (z.1-z.2) • ·)
  apply congrArg (gaussianCovarianceJointCumulant C)
  funext i
  apply congrArg (referenceUV_externalSubstitution P)
  by_cases hi : i.val = g
  · simp [hi, X]
  · have hiS := (Finset.mem_insert.mp i.property).resolve_left hi
    have hip : i.val ≠ p := fun h => hp (h ▸ hiS)
    have him : i.val ≠ m := fun h => hm (h ▸ hiS)
    simp [hi, hip, him, X]

end TiltedIsing.Impl.Reference
