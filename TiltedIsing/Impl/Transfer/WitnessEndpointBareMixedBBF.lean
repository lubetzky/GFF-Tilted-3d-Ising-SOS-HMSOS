-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareActiveComparison
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridOrder
import TiltedIsing.Impl.RG.TorusFirstStepFastSiteCumulants
import Mathlib.Tactic

/-! # The heterogeneous site-word expansion of the marked shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- Expand a shifted-grid cumulant with a separate site-word coefficient table
at each vertex. The signed BBF polynomial is common to all the tables, so
the endpoint and an ordinary error can occupy distinct vertices. The sum
includes the empty retained wedge (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_gridCumulant_eq_mixedBBF
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) {n d r : ℕ} {X I : Type*} [Fintype I]
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (leg : Fin n → FiniteVolumeBBFGridLeg Γ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (word : I → List X) (c : Fin (r + 1) → I → ℂ)
    (black : X → Bool) (b w : X → Fin n) (heven : ∀ i, Even (word i).length) :
    let B := fun i j => finiteVolumeBBFGridBlack Γ τ (leg i) (grid j)
    let W := fun i j => finiteVolumeBBFGridWhite Γ τ (leg i) (grid j)
    let F := firstStepGaussianLinearGeneratorMap B W
    let C := finiteVolumeBBFGridCovariance Γ τ grid g
    let Cq := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (leg i) (leg j)
    let v x := if black x then blackVector (b x) else whiteVector (w x)
    let node i := ((word i).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod
    let K (u : Fin (r + 1) → I) :=
      let words := word ∘ u
      let label := firstTreeInputSlotLabel words
      finiteVolumeBBFWordPolynomial Cq (firstTreeInputWordFamily words)
        (black ∘ label) (b ∘ label) (w ∘ label) (((P.comp F) ∘ v) ∘ label)
    gaussianCovarianceJointCumulant C (fun j =>
      ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod P)
        (ExteriorAlgebra.map F (∑ i, c j i • node i))) =
      ∑ u : Fin (r + 1) → I, (∏ j, c j (u j)) • K u := by
  intro B W F C Cq v node K
  have hpair : Cq = Matrix.of (fun i j => ∑ a, ∑ b', B i a * C a b' * W j b') := by
    ext i j
    change finiteVolumeBBFGridPairing Γ τ g (leg i) (leg j) = _
    rw [finiteVolumeBBFGridPairing_eq_sum Γ τ hτ]
    simp only [C, finiteVolumeBBFGridCovariance, Matrix.of_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact (grid.sum_comp (fun a => finiteVolumeBBFGridBlack Γ τ (leg i) a *
      g a.1 (finiteVolumeBBFGridMomentum Γ τ a) *
        finiteVolumeBBFGridWhite Γ τ (leg j) a)).symm
  let J := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod
    (P.comp F))
  have hcomp : (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod P ∘ₗ F =
      (F.prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)) ∘ₗ
        (LinearMap.id.prod (P.comp F)) := by
    ext x <;> simp
  have hinput (j : Fin (r + 1)) :
      ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod P)
          (ExteriorAlgebra.map F (∑ i, c j i • node i)) =
        ExteriorAlgebra.map (F.prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
          (J (∑ i, c j i • node i)) := by
    dsimp only [J]
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hcomp,
      ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  simp only [hinput]
  rw [torusFirstStep_fastColourCumulant_naturality, ← hpair]
  change gaussianCovarianceJointCumulant Cq (fun j => J (∑ i, c j i • node i)) = _
  simp only [map_sum, map_smul, ← firstSourceCumulantMultilinear_gaussian]
  rw [(firstSourceCumulantMultilinear (externalCovarianceFunctional Cq)).map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [(firstSourceCumulantMultilinear (externalCovarianceFunctional Cq)).map_smul_univ]
  congr 1
  dsimp only [K]
  rw [finiteVolumeBBFWordPolynomial_eq_cumulant Cq _
    (firstTreeInputWordFamily_even (word ∘ u) (fun j => heven (u j))),
    ← firstSourceCumulantMultilinear_gaussian]
  congr 1
  funext j
  let label := firstTreeInputSlotLabel (word ∘ u)
  let ψ := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod (P.comp F)
  have hvec : firstTreeOriginalFastVectors (black ∘ label) (b ∘ label) (w ∘ label) +
      (fun i => (0, (((P.comp F) ∘ v) ∘ label) i)) = (ψ ∘ v) ∘ label := by
    funext i
    simp [firstTreeOriginalFastVectors, ψ, v, Function.comp_def]
  change J (node (u j)) = (firstTreeInputWordFamily (word ∘ u)).insertion
    (firstTreeOriginalFastVectors (black ∘ label) (b ∘ label) (w ∘ label) +
      (fun i => (0, (((P.comp F) ∘ v) ∘ label) i))) j
  rw [hvec, firstTreeInputWordFamily_insertion]
  simp only [J, node, map_list_prod, List.map_map, Function.comp_def, ExteriorAlgebra.map_apply_ι]
  rfl

end TiltedIsing.Impl.Transfer
