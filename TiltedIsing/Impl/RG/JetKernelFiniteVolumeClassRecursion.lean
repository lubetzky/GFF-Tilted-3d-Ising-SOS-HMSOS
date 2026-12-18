-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeSymbols
import Mathlib.Tactic

/-! # Finite normalized recursion with subtraction

The prescribed local counterterm and the change of fields act in the
same finite mode algebra as the actual Gaussian integration. The sampled subtraction is identified
with the restriction of the exact
Taylor subtraction at each successive scale.
-/

public section
namespace TiltedIsing.Impl.RG

open Grassmann

/-- Finite interactions are identified if their restrictions to the
active exterior generators have equal coefficients. -/
abbrev FiniteVolumeModeClass {d : ℕ}
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) :=
  Quotient (Setoid.ker (ExteriorAlgebra.map P : Algebra d → Algebra d))

/-- Normalized integration and the prescribed local correction descend
to finite classes. The integrated and remaining substitutions both
factor through the active input modes. -/
@[expose] noncomputable def finiteVolumeModeClassStep {d : ℕ}
    (P Q ξ ψ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (C : Matrix (Fin d) (Fin d) ℂ) (A : Algebra d) (hA : IsNilpotent A)
    (X : FiniteVolumeModeClass P) : FiniteVolumeModeClass Q :=
  Quotient.liftOn X
    (fun Z => Quotient.mk _ (finiteVolumeNormalizedPartitionStep C (ξ.comp P) (ψ.comp P) A Z))
    (fun _ _ h => congrArg (Quotient.mk _) <|
      finiteVolumeNormalizedPartitionStep_eq_of_restriction C P P ξ ψ hA hA rfl h)

/-- Iterate the induced finite class maps with the prescribed
correction at each scale. -/
@[expose] noncomputable def finiteVolumeModeClassHistory {d : ℕ}
    (P ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ) (A : ℕ → Algebra d)
    (hA : ∀ j, IsNilpotent (A j)) (Z₀ : FiniteVolumeModeClass (P 0)) :
    (j : ℕ) → FiniteVolumeModeClass (P j)
  | 0 => Z₀
  | j + 1 => finiteVolumeModeClassStep (P j) (P (j + 1)) (ξ j) (ψ j) (C j) (A j)
      (hA j) (finiteVolumeModeClassHistory P ξ ψ C A hA Z₀ j)

/-- The finite class recursion coincides at every prefix with the
class of the actual normalized Grassmann integration. -/
theorem finiteVolumeModeClassHistory_eq_actual {d : ℕ}
    (P ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ) (A : ℕ → Algebra d)
    (hA : ∀ j, IsNilpotent (A j)) (Z₀ : Algebra d) (j : ℕ) :
    finiteVolumeModeClassHistory P ξ ψ C A hA (Quotient.mk _ Z₀) j =
      Quotient.mk _ (finiteVolumeNormalizedPartitionHistory C (fun k => (ξ k).comp (P k))
        (fun k => (ψ k).comp (P k)) A Z₀ j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [finiteVolumeModeClassHistory, finiteVolumeNormalizedPartitionHistory, ih]
    rfl

/-- Finite connected logarithms commute with restriction. The ambient
exterior size is kept fixed while active generators are dropped. -/
theorem finiteVolumeConnectedInteraction_map {d : ℕ}
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (Z : Algebra d) :
    ExteriorAlgebra.map P (finiteVolumeConnectedInteraction Z) =
      finiteVolumeConnectedInteraction (ExteriorAlgebra.map P Z) := by
  simp only [finiteVolumeConnectedInteraction, map_sum, map_smul, map_pow, map_sub, map_one]

/-- The logarithm of a normalized finite partition as a class of
effective interactions on its active fields. -/
@[expose] noncomputable def finiteVolumeModeClassConnected {d : ℕ}
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (Z : FiniteVolumeModeClass P) : FiniteVolumeModeClass P :=
  Quotient.liftOn Z (fun F => Quotient.mk _ (finiteVolumeConnectedInteraction F))
    (fun F G h => Quotient.sound (show ExteriorAlgebra.map P (finiteVolumeConnectedInteraction F) =
      ExteriorAlgebra.map P (finiteVolumeConnectedInteraction G) by
      rw [finiteVolumeConnectedInteraction_map, finiteVolumeConnectedInteraction_map]
      exact congrArg finiteVolumeConnectedInteraction h))

/-- At every prefix the connected action of the finite class recursion
is the class of the actual normalized Gaussian logarithm. -/
theorem finiteVolumeModeClassHistory_connected_eq_actual {d : ℕ}
    (P ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ) (A : ℕ → Algebra d)
    (hA : ∀ j, IsNilpotent (A j)) (Z₀ : Algebra d) (j : ℕ) :
    finiteVolumeModeClassConnected (P j)
        (finiteVolumeModeClassHistory P ξ ψ C A hA (Quotient.mk _ Z₀) j) =
      Quotient.mk _ (finiteVolumeConnectedInteraction
        (finiteVolumeNormalizedPartitionHistory C (fun k => (ξ k).comp (P k))
          (fun k => (ψ k).comp (P k)) A Z₀ j)) := by
  rw [finiteVolumeModeClassHistory_eq_actual]
  rfl

/-- The finite exterior coefficients of a class, in the surviving
Fourier generators. Coefficient probes, including divided differences
of two quadratic coefficients, are functions of this polynomial. -/
@[expose] noncomputable def finiteVolumeModeClassPolynomial {d : ℕ}
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (X : FiniteVolumeModeClass P) : Algebra d :=
  Quotient.liftOn X (fun Z => ExteriorAlgebra.map P Z) (fun _ _ h => h)

/-- Every scalar coefficient probe of the finite canonical connected
interaction equals the probe of the actual normalized Gaussian
integration on the same remaining modes. -/
theorem finiteVolumeModeClassHistory_readout_eq_actual {d : ℕ}
    (P ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ) (A : ℕ → Algebra d)
    (hA : ∀ j, IsNilpotent (A j)) (Z₀ : Algebra d) (j : ℕ)
    (r : Algebra d → ℂ) :
    r (finiteVolumeModeClassPolynomial (P j) (finiteVolumeModeClassConnected (P j)
      (finiteVolumeModeClassHistory P ξ ψ C A hA (Quotient.mk _ Z₀) j))) =
    r (ExteriorAlgebra.map (P j) (finiteVolumeConnectedInteraction
      (finiteVolumeNormalizedPartitionHistory C (fun k => (ξ k).comp (P k))
        (fun k => (ψ k).comp (P k)) A Z₀ j))) := by
  rw [finiteVolumeModeClassHistory_connected_eq_actual]
  rfl

/-- Replacing the exact Taylor subtraction by the change from the
untrimmed to the trimmed representative in the normalized finite
recursion gives the same partition at every prefix. The norm conditions
refer to the chosen bulk representatives. -/
theorem finiteVolumeNormalizedPartitionHistory_eq_of_F54
    {d : ℕ} {M : Type*} [Fintype M] (D : AdaptedInfraredCutoffData)
    (W : ℕ → RenormalizedQuasiparticleInteraction) (K : ∀ k, JetKernel (W k).fermiPoint)
    (α : ℕ → M → Fin 4) (q : ℕ → M → ℝ × ℝ)
    (v : ℕ → M → GeneratorSpace d) (weight : ℕ → ℕ → ℂ)
    (hq : ∀ k m, momentumNorm (D.A (q k m)) ≤ 2 * infraredScale D.shell k)
    (hball : ∀ k (q : ℝ × ℝ), momentumNorm (D.A q) ≤ 2 * infraredScale D.shell k →
      momentumNorm q ≤ (W k).radius)
    (hR : ∀ k, (W k).radius ≤ jetEnlargedSamplingRadius D k)
    {κ ρ : ℝ} (s : ℕ → ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : ∀ k, 0 < s k)
    (hK : ∀ k, (K k).FiniteAt κ ρ (s k))
    (htrim : letI : JetSamplingKernel := jetF54SamplingKernel D
      ∀ k, ((K k).trim D.shell k).FiniteAt κ ρ (s k))
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (L : ℕ → Algebra d) (Z₀ : Algebra d) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let pol := fun k => jetFiniteModePolynomial (α k) (q k) (v k) (weight k)
    let exactCorrection := fun k =>
      L k - pol k (JetKernel.localize (W k).fermiPoint
        (infraredScale D.shell k) ((K k).localReadout (infraredScale D.shell k)))
    let sampledCorrection := fun k => L k + (pol k ((K k).trim D.shell k) - pol k (K k))
    ∀ j, finiteVolumeNormalizedPartitionHistory C ξ ψ sampledCorrection Z₀ j =
      finiteVolumeNormalizedPartitionHistory C ξ ψ exactCorrection Z₀ j := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  dsimp only
  intro j
  congr 1
  funext k
  rw [jetFiniteModePolynomial_F54_trim D k (W k) (α k) (q k) (v k) (weight k)
    (hq k) (hball k) (hR k) hκ hρ (hs k) (K k) (hK k) (htrim k)]
  abel

end TiltedIsing.Impl.RG
