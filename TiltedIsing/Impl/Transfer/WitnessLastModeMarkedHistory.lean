-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumHistory
public import TiltedIsing.Impl.Transfer.WitnessEndpointScalarShells
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation

/-! # The marked polynomial before the final Berezin integration -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG

private theorem shellMoment_add_smul_product {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (ξ ψ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (P Q A : Algebra d) (t : ℂ) :
    finiteVolumeShellMoment C ξ ψ ((P + t • Q) * A) =
      finiteVolumeShellMoment C ξ ψ (P * A) + t • finiteVolumeShellMoment C ξ ψ (Q * A) := by
  simp only [finiteVolumeShellMoment, add_mul, smul_mul_assoc, map_add, map_smul]

/-- In a single marked shell, the normalized endpoint quotient times
the unmarked output is the marked shell moment. The two moments use
exactly the same Gaussian covariance, field maps, and local correction. -/
theorem witnessEndpoint_moment_eq_mul_of_unit {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (ξ ψ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A Z Q : Algebra d) :
    let R := finiteVolumeShellMoment C ξ ψ (Z * IsNilpotent.exp A)
    let ι := ExteriorAlgebra.map (ξ.prod ψ)
    IsUnit R →
    R * witnessEndpointGaussianStep C ι (ι (Z * IsNilpotent.exp A)) Q =
      finiteVolumeShellMoment C ξ ψ ((Q * Z) * IsNilpotent.exp A) := by
  intro R ι hR
  unfold witnessEndpointGaussianStep
  change R * (Ring.inverse R * externalCovarianceFunctional C
    (ι Q * ι (Z * IsNilpotent.exp A))) = _
  rw [← mul_assoc, Ring.mul_inverse_cancel _ hR, one_mul, ← map_mul, ← mul_assoc]
  rfl

/-- Exact affine transport through the finite shell integrations in
the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The endpoint uses the unmarked normalized
trajectory. Its full constant term is retained. Both the marked and
unmarked terms carry the same predecessor vacuum factors. -/
theorem witnessMarkedShellHistory_eq_of_endpoint {d : ℕ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (Z₀ Q₀ : Algebra d) (Q : ℕ → Algebra d)
    (hQ₀ : Q 0 = Q₀) (J : ℕ) (t : ℂ) :
    let Z := finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀
    (∀ j < J, IsUnit (finiteVolumeShellMoment (C j) (ξ j) (ψ j)
      (Z j * IsNilpotent.exp (A j)))) →
    (∀ j < J, let ι := ExteriorAlgebra.map ((ξ j).prod (ψ j))
      Q (j + 1) = witnessEndpointGaussianStep (C j) ι (ι (Z j * IsNilpotent.exp (A j))) (Q j)) →
    (∀ j ≤ J, Commute (Z j) (Q j)) →
    let U := witnessUnnormalizedShellHistory C ξ ψ A Z₀
    witnessUnnormalizedShellHistory C ξ ψ A (Z₀ + t • (Q₀ * Z₀)) J =
      U J + t • (Q J * U J) := by
  intro Z hunit hstep hcomm U
  have hfactor (j : ℕ) (hj : j ≤ J) :
      U j = (∏ i ∈ Finset.range j, grassmannScalarPart d
        (finiteVolumeShellMoment (C i) (ξ i) (ψ i) (Z i * IsNilpotent.exp (A i)))) • Z j := by
    apply witnessUnnormalizedShellHistory_eq_prod_of_nonzero
    intro i hi
    rw [grassmannScalarPart_eq_augmentation]
    exact ((hunit i (hi.trans_le hj)).map
      (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)).ne_zero
  suffices h : ∀ j ≤ J,
    witnessUnnormalizedShellHistory C ξ ψ A (Z₀ + t • (Q₀ * Z₀)) j =
      U j + t • (Q j * U j) from h J le_rfl
  intro j hj
  induction j with
  | zero => simp [U, witnessUnnormalizedShellHistory, hQ₀]
  | succ j ih =>
    let R := finiteVolumeShellMoment (C j) (ξ j) (ψ j) (Z j * IsNilpotent.exp (A j))
    let v := ∏ i ∈ Finset.range j, grassmannScalarPart d
      (finiteVolumeShellMoment (C i) (ξ i) (ψ i) (Z i * IsNilpotent.exp (A i)))
    have hj' := Nat.lt_of_succ_le hj
    have hf : U j = v • Z j := hfactor j hj'.le
    have hnext : U (j + 1) = v • R := by
      change finiteVolumeShellMoment (C j) (ξ j) (ψ j) (U j * _) = _
      rw [hf, smul_mul_assoc]
      simp only [finiteVolumeShellMoment, map_smul, R]
    have hc : Commute (U (j + 1)) (Q (j + 1)) := by
      rw [hfactor (j + 1) hj]
      exact (hcomm (j + 1) hj).smul_left _
    have hm : finiteVolumeShellMoment (C j) (ξ j) (ψ j)
        ((Q j * Z j) * IsNilpotent.exp (A j)) = R * Q (j + 1) := by
      rw [hstep j hj']
      exact (witnessEndpoint_moment_eq_mul_of_unit (C j) (ξ j) (ψ j)
        (A j) (Z j) (Q j) (hunit j hj')).symm
    rw [witnessUnnormalizedShellHistory, ih hj'.le, shellMoment_add_smul_product]
    change U (j + 1) + t • finiteVolumeShellMoment (C j) (ξ j) (ψ j)
      ((Q j * U j) * IsNilpotent.exp (A j)) = _
    rw [hf, mul_smul_comm, smul_mul_assoc]
    have hs : finiteVolumeShellMoment (C j) (ξ j) (ψ j)
        (v • ((Q j * Z j) * IsNilpotent.exp (A j))) =
        v • finiteVolumeShellMoment (C j) (ξ j) (ψ j)
          ((Q j * Z j) * IsNilpotent.exp (A j)) := by
      simp only [finiteVolumeShellMoment, map_smul]
    rw [hs, hm, ← smul_mul_assoc, ← hnext, hc.eq]

end TiltedIsing.Impl.Transfer
