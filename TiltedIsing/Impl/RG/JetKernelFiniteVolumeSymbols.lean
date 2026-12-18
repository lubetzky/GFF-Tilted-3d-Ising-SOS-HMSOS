-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceClasses
public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
public import TiltedIsing.Impl.Grassmann.Berezin
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import TiltedIsing.Impl.RG.JetKernelLocalNorm
import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra

/-! # Restriction of kernel symbols to a finite set of slow modes

The finite restriction is a sum in the exterior algebra. Its coefficient
uses the ordered kernel on reciprocal momentum tuples and the chosen Fourier
normalization (§5.4.1 [`sec:infrared-scales`]; Lemma 5.36 [`lem:finite-size-source-kernels`]). The integrated scalar is kept
separately from the positive-degree interaction.
-/

public section
namespace TiltedIsing.Impl.RG

open Grassmann

/-- Evaluate a source symbol on a finite list of modes and their exterior
generators. The factors `weight` record the volume and ordered-word
normalization of the finite Fourier convention. -/
@[expose] noncomputable def jetFiniteModePolynomial
    {M : Type*} [Fintype M] {d : ℕ} {p : Fin 2 → ℝ × ℝ}
    (α : M → Fin 4) (q : M → ℝ × ℝ) (ψ : M → GeneratorSpace d)
    (weight : ℕ → ℂ) (K : JetKernel p) : Algebra d := by
  classical
  exact ∑ n ∈ Finset.range (2 * d), ∑ a : Fin (n + 2) → M,
    if InfraredReciprocalMomentum
        (∑ i, infraredPhysicalMomenta p (α ∘ a) (q ∘ a) i) then
      (weight n * K.symbol (n + 1) (α ∘ a) (q ∘ a)) •
        ExteriorAlgebra.ιMulti ℂ (n + 2) (ψ ∘ a)
    else 0

/-- Equality of the source action class implies equality of its finite
exterior polynomial on every list of modes in the adapted region. -/
theorem jetFiniteModePolynomial_congr
    {M : Type*} [Fintype M] {d : ℕ} (D : AdaptedInfraredCutoffData) (k : ℕ)
    (α : M → Fin 4) (q : M → ℝ × ℝ) (ψ : M → GeneratorSpace d) (weight : ℕ → ℂ)
    (hq : ∀ m, momentumNorm (D.A (q m)) ≤ 2 * infraredScale D.shell k)
    {K L : JetKernel D.shell.p} (h : (sourceRGActionSetoid D k).r K L) :
    jetFiniteModePolynomial α q ψ weight K = jetFiniteModePolynomial α q ψ weight L := by
  classical
  unfold jetFiniteModePolynomial
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro a ha
  split_ifs with hr
  · rw [h (n + 1) (α ∘ a) (q ∘ a) ⟨fun i => hq (a i), hr⟩]
  · rfl

/-- The finite evaluation respects addition of representatives whose
individual fixed-degree Fourier symbols are summable. -/
theorem jetFiniteModePolynomial_add
    {M : Type*} [Fintype M] {d : ℕ} {p : Fin 2 → ℝ × ℝ}
    (α : M → Fin 4) (q : M → ℝ × ℝ) (ψ : M → GeneratorSpace d) (weight : ℕ → ℂ)
    {K L : JetKernel p} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    jetFiniteModePolynomial α q ψ weight (K.add L) =
      jetFiniteModePolynomial α q ψ weight K + jetFiniteModePolynomial α q ψ weight L := by
  classical
  unfold jetFiniteModePolynomial
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro a ha
  split_ifs
  · rw [hK.symbol_add hL hκ hρ hs, mul_add, add_smul]
  · simp

/-- Scalar multiplication acts termwise on the finite restriction. -/
theorem jetFiniteModePolynomial_smul
    {M : Type*} [Fintype M] {d : ℕ} {p : Fin 2 → ℝ × ℝ}
    (α : M → Fin 4) (q : M → ℝ × ℝ) (ψ : M → GeneratorSpace d) (weight : ℕ → ℂ)
    (c : ℂ) (K : JetKernel p) :
    jetFiniteModePolynomial α q ψ weight (K.smul c) =
      c • jetFiniteModePolynomial α q ψ weight K := by
  classical
  unfold jetFiniteModePolynomial
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro a ha
  split_ifs
  · rw [K.symbol_smul, smul_smul, mul_left_comm (weight n)]
  · simp

/-- Finite restriction of the trim equals the incoming restriction
minus the actual Taylor polynomial. Only the canonical bulk input to
the subtraction identity needs a finite norm. -/
theorem jetFiniteModePolynomial_F54_trim
    {M : Type*} [Fintype M] {d : ℕ}
    (D : AdaptedInfraredCutoffData) (k : ℕ)
    (W : RenormalizedQuasiparticleInteraction)
    (α : M → Fin 4) (q : M → ℝ × ℝ) (ψ : M → GeneratorSpace d) (weight : ℕ → ℂ)
    (hq : ∀ m, momentumNorm (D.A (q m)) ≤ 2 * infraredScale D.shell k)
    (hball : ∀ q : ℝ × ℝ, momentumNorm (D.A q) ≤ 2 * infraredScale D.shell k →
      momentumNorm q ≤ W.radius)
    (hR : W.radius ≤ jetEnlargedSamplingRadius D k)
    {κ ρ s : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s) (K : JetKernel W.fermiPoint)
    (hK : K.FiniteAt κ ρ s)
    (htrim : letI : JetSamplingKernel := jetF54SamplingKernel D
      (K.trim D.shell k).FiniteAt κ ρ s) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    jetFiniteModePolynomial α q ψ weight (K.trim D.shell k) =
      jetFiniteModePolynomial α q ψ weight K -
        jetFiniteModePolynomial α q ψ weight
          (JetKernel.localize W.fermiPoint (infraredScale D.shell k)
            (K.localReadout (infraredScale D.shell k))) := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let L := JetKernel.localize W.fermiPoint (infraredScale D.shell k)
    (K.localReadout (infraredScale D.shell k))
  have hL : L.FiniteAt κ ρ s :=
    (JetKernel.localize_isOnsite W.fermiPoint (infraredScale D.shell k)
      (K.localReadout (infraredScale D.shell k))).finiteAt_of_degree_bound 4
      (JetKernel.localize_value_eq_zero_of_four_lt W.fermiPoint (infraredScale D.shell k)
        (K.localReadout (infraredScale D.shell k))) κ ρ s
  have hsmall : W.radius < Real.pi / 2 := by
    have hv := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D k).2
    linarith
  have hsub : (K.trim D.shell k).LowEquivalent W.radius (K.add (L.smul (-1))) :=
    jetF54_trim_subtraction D k W hK hκ hρ hs hR
  have hright : (K.add (L.smul (-1))).FiniteAt κ ρ s := hK.add (hL.smul (-1)) hs.le
  have hsym := hsub.symbolEquivalent_of_finiteAt W hsmall htrim hright hκ.le hρ hs
  have heq : jetFiniteModePolynomial α q ψ weight (K.trim D.shell k) =
      jetFiniteModePolynomial α q ψ weight (K.add (L.smul (-1))) := by
    classical
    unfold jetFiniteModePolynomial
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro a ha
    split_ifs with hr
    · rw [hsym (n + 1) (α ∘ a) (q ∘ a) ⟨fun i => hball _ (hq (a i)), hr⟩]
    · rfl
  rw [heq, jetFiniteModePolynomial_add α q ψ weight hK (hL.smul _) hκ.le hρ hs,
    jetFiniteModePolynomial_smul, neg_smul, one_smul]
  exact (sub_eq_add_neg _ _).symm

end TiltedIsing.Impl.RG
