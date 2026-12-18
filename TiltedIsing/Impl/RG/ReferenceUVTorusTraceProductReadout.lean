-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVFormalTraceProductCoefficients
public import TiltedIsing.Impl.RG.ReferenceUVFormalSourceRestriction
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.ReferenceUVFormalLog
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

/-! # Polarized trace and product readout for a marked coupling label -/

public section

open MvPowerSeries MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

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
theorem referenceUV_torusFormalSourceLog_labels_productSlot
    {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i)) (g p m : V)
    (hproduct : X g = X p * X m) (S : Finset V) (hg : g ∉ S) (hp : p ∉ S) (hm : m ∉ S)
    (hpm : p ≠ m) :
    let W := referenceUV_formalSourceLog (referenceUV_torusPartitionSeries L hL h N M P X heven)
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
  have hcoeff := referenceUV_torusFormalSourceLog_coeff_productSlot
    L hL h N M P X heven g p m hproduct a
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

set_option backward.isDefEq.respectTransparency false in
/-- The corresponding moment–cumulant identity on actual torus words.
The opening is performed before integration over the two density
positions, so coincidence of those positions is allowed. -/
theorem referenceUV_torusCumulant_labels_productSlot
    {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i)) (g p m : V)
    (hproduct : X g = X p * X m) (S : Finset V) (hg : g ∉ S) (hp : p ∉ S) (hm : m ∉ S)
    (hpm : p ≠ m) :
    let C := -referenceUV_bandCovariance L hL h N M
    let K := fun T : Finset V =>
      gaussianCovarianceJointCumulant C (fun i : T => referenceUV_externalSubstitution P (X i))
    K (insert g S) = K (insert m (insert p S)) +
      ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
        K (insert p b.1.support) * K (insert m b.2.support) := by
  intro C K
  let W := referenceUV_formalSourceLog (referenceUV_torusPartitionSeries L hL h N M P X heven)
  let E : Algebra.even d →ₐ[ℂ] Algebra d := (Algebra.even d).val
  let A (T : Finset V) := coeff (referenceUV_labelIndex T) W
  have hK (T : Finset V) : E (A T) = K T :=
    referenceUV_torusFormalLog_coeff_labels_eq_cumulant L hL h N M T P X heven
  have h := referenceUV_torusFormalSourceLog_labels_productSlot
    L hL h N M P X heven g p m hproduct S hg hp hm hpm
  change A (insert g S) = A (insert m (insert p S)) +
    ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
      A (insert p b.1.support) * A (insert m b.2.support) at h
  have h' := congrArg E h
  simpa only [map_add, map_sum, map_mul, hK] using h'

set_option backward.isDefEq.respectTransparency false in
/-- A finite Gaussian cumulant is continuous in its complete input words. -/
theorem referenceUV_gaussianCumulant_continuous_of_words {Z V : Type*} [TopologicalSpace Z]
    [Fintype V] [LinearOrder V] {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (X : V → Z → GaussianExternalAlgebra n d) (hX : ∀ i, Continuous (X i)) :
    Continuous (fun z => gaussianCovarianceJointCumulant C (fun i => X i z)) := by
  let b := Module.Basis.ExteriorAlgebra
    (((Pi.basisFun ℂ (Fin (2*n))).prod (Pi.basisFun ℂ (Fin (2*d)))).reindex finSumFinEquiv)
  let F := firstSourceCumulantMultilinear (externalCovarianceFunctional (d := d) C) (V := V)
  have hp (z : Z) :
      gaussianCovarianceJointCumulant C (fun i => X i z) =
        ∑ a : V → Finset (Fin (2*n + 2*d)), (∏ i, b.coord (a i) (X i z)) • F (fun i => b (a i)) := by
    rw [← firstSourceCumulantMultilinear_gaussian]
    change F (fun i => X i z) = _
    conv_lhs => rw [← funext (fun i : V => b.sum_repr (X i z))]
    simp only [F.map_sum, F.map_smul_univ, Module.Basis.coord_apply]
  simp_rw [hp]
  exact continuous_finsetSum _ fun a _ =>
    (continuous_finsetProd _ fun i _ => (b.coord (a i)).continuous_of_finiteDimensional.comp (hX i)).smul
      continuous_const

set_option backward.isDefEq.respectTransparency false in
/-- Integrating the marked product-slot identity over a compact
position space retains both the trace term and every disconnected
product term. The weight may be the periodized potential of the two
marked density positions. -/
theorem referenceUV_torusCumulant_integral_productSlot
    {Z V : Type*} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [Fintype V] [LinearOrder V] {d : ℕ}
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Z → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (hX : ∀ i, Continuous (X i)) (heven : ∀ i z, GrassmannEven (X i z)) (g p m : V)
    (hproduct : ∀ z, X g z = X p z * X m z)
    (S : Finset V) (hg : g ∉ S) (hp : p ∉ S) (hm : m ∉ S) (hpm : p ≠ m)
    (μ : Measure Z) [IsFiniteMeasure μ] (v : Z → ℂ) (hv : Continuous v) :
    let C := -referenceUV_bandCovariance L hL h N M
    let K := fun (T : Finset V) z =>
      gaussianCovarianceJointCumulant C (fun i : T => referenceUV_externalSubstitution P (X i z))
    (∫ z, v z • K (insert g S) z ∂μ) =
      (∫ z, v z • K (insert m (insert p S)) z ∂μ) +
      ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
        ∫ z, v z • (K (insert p b.1.support) z * K (insert m b.2.support) z) ∂μ := by
  intro C K
  have hK (T : Finset V) : Continuous (K T) := by
    apply referenceUV_gaussianCumulant_continuous_of_words
    intro i
    exact (referenceUV_externalSubstitution P).toLinearMap.continuous_of_finiteDimensional.comp (hX i)
  have hpoint (z : Z) : K (insert g S) z = K (insert m (insert p S)) z +
      ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
        K (insert p b.1.support) z * K (insert m b.2.support) z :=
    referenceUV_torusCumulant_labels_productSlot L hL h N M P (fun i => X i z)
      (fun i => heven i z) g p m (hproduct z) S hg hp hm hpm
  have hi (b : (V →₀ ℕ) × (V →₀ ℕ)) : Integrable (fun z =>
      v z • (K (insert p b.1.support) z * K (insert m b.2.support) z)) μ :=
    (hv.smul ((hK _).mul (hK _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun z => v z • K (insert m (insert p S)) z) μ :=
    (hv.smul (hK _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hpoint, smul_add, Finset.smul_sum]
  rw [integral_add hj (integrable_finsetSum _ (fun b _ => hi b)),
    integral_finsetSum _ (fun b _ => hi b)]

set_option backward.isDefEq.respectTransparency false in
private theorem densityOnTorus_continuous (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (ω : Bool) : Continuous (referenceUV_densityOnTorus L hL M ω) := by
  unfold referenceUV_densityOnTorus
  apply continuous_finsetSum
  intro k _
  unfold referenceUV_densityPhase
  exact (((fourier (-k.1)).continuous.comp continuous_fst).mul
    ((fourier (-k.2)).continuous.comp continuous_snd)).smul continuous_const

set_option backward.isDefEq.respectTransparency false in
/-- For the actual torus density words, the polarized insertion of one
interaction integrates to the two-source trace and the products of the
opposite-source marked cumulants. The periodized potential is tested
at the two density positions throughout the identity. -/
theorem referenceUV_torusCumulant_integral_densityPair
    {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (h N : ℤ) (M : ℕ)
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
    let C := -referenceUV_bandCovariance L hL h N M
    let K := fun (T : Finset V) z =>
      gaussianCovarianceJointCumulant C (fun i : T => referenceUV_externalSubstitution P (X i z))
    (∫ z : Z, v (z.1-z.2) • K (insert g S) z) =
      (∫ z : Z, v (z.1-z.2) • K (insert m (insert p S)) z) +
      ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
        ∫ z : Z, v (z.1-z.2) • (K (insert p b.1.support) z * K (insert m b.2.support) z) := by
  intro Z ρp ρm X C K
  have hρ (ω : Bool) : Continuous (referenceUV_densityOnTorus L hL M ω) :=
    densityOnTorus_continuous L hL M ω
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
  exact referenceUV_torusCumulant_integral_productSlot L hL h N M P X hX hXeven
    g p m hprod S hg hp hm hpm volume (fun z => v (z.1-z.2))
    (hv.comp (continuous_fst.sub continuous_snd))

set_option backward.isDefEq.respectTransparency false in
/-- Integration of the opened density pair on the left of the product
rule inserts the original Fourier interaction at the coupling label. -/
theorem referenceUV_torusCumulant_insertInteraction_eq_integral_densityPair
    {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (L : ℝ) [hL : Fact (0 < L)] (h N : ℤ) (M : ℕ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL.out M)) →ₗ[ℂ]
      GeneratorSpace d)
    (Y : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL.out M)))
    (g : V) (S : Finset V) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) :
    let C := -referenceUV_bandCovariance L hL.out h N M
    let K := fun W => gaussianCovarianceJointCumulant C
      (fun i : ↥(insert g S : Finset V) =>
        referenceUV_externalSubstitution P (if i.val = g then W else Y i))
    K (referenceDensityTorusInteraction L hL.out M 1 (referenceUV_potentialFourier L v)) =
      ∫ z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L, v (z.1-z.2) •
        K (referenceUV_densityOnTorus L hL.out M true z.1 *
          referenceUV_densityOnTorus L hL.out M false z.2) := by
  classical
  intro C K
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
    ((densityOnTorus_continuous L hL.out M true).comp continuous_fst).mul
      ((densityOnTorus_continuous L hL.out M false).comp continuous_snd)
  have hi : Integrable T :=
    ((hv.comp (continuous_fst.sub continuous_snd)).smul hA).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← hG, ← referenceUV_bareInteraction_integral_eq_fourier L M v hv]
  let G' := G.toContinuousLinearMap
  change G' (∫ z : Z, T z) = _
  rw [← G'.integral_comp_comm hi]
  change (∫ z : Z, G (v (z.1-z.2) • A z)) = _
  simp_rw [map_smul, hG] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- On the actual Fourier carrier, the polarized trace–product formula
with the original interaction insertion on its left and the two
spatial density positions on its right. -/
theorem referenceUV_torusCumulant_insertInteraction_traceProduct
    {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (L : ℝ) [hL : Fact (0 < L)] (h N : ℤ) (M : ℕ)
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
    let C := -referenceUV_bandCovariance L hL.out h N M
    let K := fun (T : Finset V) z =>
      gaussianCovarianceJointCumulant C (fun i : T => referenceUV_externalSubstitution P (X i z))
    gaussianCovarianceJointCumulant C (fun i : ↥(insert g S : Finset V) =>
      referenceUV_externalSubstitution P (if i.val = g then
        referenceDensityTorusInteraction L hL.out M 1 (referenceUV_potentialFourier L v) else Y i)) =
      (∫ z : Z, v (z.1-z.2) • K (insert m (insert p S)) z) +
      ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
        ∫ z : Z, v (z.1-z.2) • (K (insert p b.1.support) z * K (insert m b.2.support) z) := by
  intro Z ρp ρm X C K
  refine (referenceUV_torusCumulant_insertInteraction_eq_integral_densityPair
    L h N M P Y g S v hv).trans ?_
  refine Eq.trans ?_ (referenceUV_torusCumulant_integral_densityPair
    L hL.out h N M P Y heven g p m hgp hgm hpm S hg hp hm v hv)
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

end TiltedIsing.Impl.RG
