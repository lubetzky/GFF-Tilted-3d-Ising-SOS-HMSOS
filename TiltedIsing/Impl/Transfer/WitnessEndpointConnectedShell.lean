-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointNormalizedShell
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.Grassmann.Even
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFConnectedHistory
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! # Connected readout of a normalized shell with one insertion -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Coefficientwise derivatives determine the derivative of a finite Grassmann polynomial. -/
theorem witnessEndpoint_hasDerivAt_of_probes {d : ℕ} {f : ℂ → Algebra d}
    {D : Algebra d} (h : ∀ L : Algebra d →ₗ[ℂ] ℂ,
      HasDerivAt (fun t => L (f t)) (L D) 0) : HasDerivAt f D 0 := by
  let b := monomialBasis d
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (h (b.coord i)).smul_const (b i)
  simpa only [Module.Basis.coord_apply, Module.Basis.sum_repr, Finset.sum_apply] using hsum

set_option backward.isDefEq.respectTransparency false in
private theorem endpoint_exp_eq_nilpotent_exp {d : ℕ} (V : Algebra d) (hV : IsNilpotent V) :
    NormedSpace.exp V = IsNilpotent.exp V := by
  obtain ⟨k, hk⟩ := hV
  rw [IsNilpotent.exp_eq_sum hk, NormedSpace.exp_eq_tsum_rat]
  exact tsum_eq_sum (s := Finset.range k) fun i hi => by
    rw [pow_eq_zero_of_le (Nat.le_of_not_gt fun h => hi (Finset.mem_range.mpr h)) hk, smul_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem connectedInteraction_differentiableAt {d : ℕ} (P : Algebra d) :
    DifferentiableAt ℂ finiteVolumeConnectedInteraction P := by
  unfold finiteVolumeConnectedInteraction
  fun_prop

set_option backward.isDefEq.respectTransparency false in
/-- Statement for the connected shell algebra in the proof of Lemma 5.47 [`lem:one-insertion-rg`].
The source enters the actual shell as `Z + t • (Q * Z)`, with the zero-source
correction and both field maps held fixed. The normalized zero-source output is
the exponential of the even scalar-free interaction `V`. If the fast quotient
`E` is even, the derivative of the connected output is exactly its positive-degree
part. Its scalar is the separate vacuum contribution. -/
theorem witnessEndpoint_connectedShell_hasDerivAt_of_exp {n m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (ξ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A Z Q : Algebra n) (V : Algebra d)
    (hunit : IsUnit (finiteVolumeShellMoment C ξ ψ (Z * IsNilpotent.exp A)))
    (hV : GrassmannEven V) (hV₀ : grassmannScalarPart d V = 0)
    (hZ : finiteVolumeNormalizedPartitionStep C ξ ψ A Z = IsNilpotent.exp V) :
    let ι := ExteriorAlgebra.map (ξ.prod ψ)
    let E := witnessEndpointGaussianStep C ι (ι (Z * IsNilpotent.exp A)) Q
    GrassmannEven E →
      HasDerivAt (fun t : ℂ => finiteVolumeConnectedInteraction
        (finiteVolumeNormalizedPartitionStep C ξ ψ A (Z + t • (Q * Z))))
        (E - (grassmannScalarPart d E) • 1) 0 := by
  intro ι E hE
  let E₀ := E - (grassmannScalarPart d E) • 1
  let f (t : ℂ) := finiteVolumeNormalizedPartitionStep C ξ ψ A (Z + t • (Q * Z))
  let g (t : ℂ) := NormedSpace.exp (V + t • E₀)
  have hE₀ : GrassmannEven E₀ := by
    have hs : GrassmannEven ((grassmannScalarPart d E) • (1 : Algebra d)) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact grassmannEven_algebraMap _ _
    simpa only [E₀, sub_eq_add_neg, neg_smul, one_smul] using hE.add (hs.smul (-1 : ℂ))
  have hE₀₀ : grassmannScalarPart d E₀ = 0 := by
    simp [E₀, grassmannScalarPart_eq_augmentation]
  have hVnil := grassmannEven_zeroScalar_isNilpotent V hV hV₀
  have hf : HasDerivAt f (IsNilpotent.exp V * E₀) 0 := by
    apply witnessEndpoint_hasDerivAt_of_probes (f := f) (D := IsNilpotent.exp V * E₀)
    intro L
    rw [← hZ]
    exact witnessEndpoint_normalizedPartition_probe_hasDerivAt_of_unit C ξ ψ A Z Q hunit L
  have hg : HasDerivAt g (IsNilpotent.exp V * E₀) 0 := by
    let +nondep : NormedAlgebra ℚ (Algebra d) := NormedAlgebra.restrictScalars ℚ ℂ _
    have he : HasDerivAt (fun t : ℂ => NormedSpace.exp (t • E₀)) E₀ 0 := by
      simpa using (hasDerivAt_exp_smul_const E₀ (0 : ℂ))
    have hmul := he.const_mul (NormedSpace.exp V)
    rw [endpoint_exp_eq_nilpotent_exp V hVnil] at hmul
    refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [g]
    rw [NormedSpace.exp_add_of_commute ((hV.commute E₀).smul_right t),
      endpoint_exp_eq_nilpotent_exp V hVnil]
  have hzero : f 0 = g 0 := by
    simp [f, g, hZ, endpoint_exp_eq_nilpotent_exp V hVnil]
  have hglog (t : ℂ) : finiteVolumeConnectedInteraction (g t) = V + t • E₀ := by
    have hnil := grassmannEven_zeroScalar_isNilpotent (V + t • E₀)
      (hV.add (hE₀.smul t)) (by simp [hV₀, hE₀₀])
    dsimp only [g]
    rw [endpoint_exp_eq_nilpotent_exp _ hnil, finiteVolumeConnectedInteraction_nilpotentExp _ hnil]
  have hlog := (connectedInteraction_differentiableAt (f 0)).hasFDerivAt
  have hg' := hlog.comp_hasDerivAt_of_eq 0 hg hzero
  have hexact : HasDerivAt (fun t => finiteVolumeConnectedInteraction (g t)) E₀ 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℂ)).smul_const E₀).const_add V).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hglog)
  change HasDerivAt (finiteVolumeConnectedInteraction ∘ f) E₀ 0
  rw [← hg'.unique hexact]
  exact hlog.comp_hasDerivAt 0 hf

end TiltedIsing.Impl.Transfer
