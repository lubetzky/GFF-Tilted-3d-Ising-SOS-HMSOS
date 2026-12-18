-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedCumulant
public import TiltedIsing.Impl.RG.FirstTreesActualChoices
public import TiltedIsing.Impl.RG.FirstTreesInputWords
public import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import Mathlib.Tactic

/-! # Fixed-order BBF expansion of a finite shell

Theorem 5.10 [`thm:truncated_expectation_bound`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. Ordered input
words are expanded slot by slot on the finite integrated and
retained fields. The BBF identity is applied to each balanced
selection, including selections with no retained occurrences.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

/-- The signed tree polynomial of one balanced fast/external selection.
Its surviving wedge retains the original order within the external
block. The sign for placing that block after the fast fields is in
the forest coefficient. -/
noncomputable def finiteVolumeBBFChoicePolynomial
    {r N m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (b w : Fin N → Fin m) (e : Fin N → GeneratorSpace d) : Algebra d :=
  let σ := firstTreeBalancedRoleEnum role h
  let f := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  let b' := fun i : Fin q => b (σ (Fin.castAdd f (Fin.castAdd q i)))
  let w' := fun i : Fin q => w (σ (Fin.castAdd f (Fin.natAdd q i)))
  let e' := fun i : Fin f => e (σ (Fin.natAdd (q + q) i))
  gaussianMarkedTreeCoefficient (firstTreeOccurrenceRelabel a σ) id id
      (renormalizedExternalVectors f) (C.submatrix b' w') (renormalizedExternalMonomial f) •
    ExteriorAlgebra.ιMulti ℂ f e'

/-- The balanced selection polynomial is the actual connected Gaussian
operation before extracting any coefficient, including the vacuum. -/
theorem finiteVolumeBBFChoicePolynomial_eq_cumulant
    {r N m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (ha : ∀ i, Even (a.words i).length)
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (b w : Fin N → Fin m) (e : Fin N → GeneratorSpace d) :
    finiteVolumeBBFChoicePolynomial C a role h b w e =
      gaussianCovarianceJointCumulant C (a.insertion (firstTreeRoleVectors role b w e)) := by
  rw [firstTreeBalancedChoice_cumulant C a role h]
  dsimp only [finiteVolumeBBFChoicePolynomial]
  rw [← renormalizedVertexCumulant_eq_forest _
    (firstTreeOccurrenceRelabel_even a (firstTreeBalancedRoleEnum role h) ha)]
  symm
  simpa only [one_smul, Finset.prod_const_one, one_mul] using
    (gaussianCovarianceJointCumulant_selected_eq (firstTreeOccurrenceRelabel a
      (firstTreeBalancedRoleEnum role h))
      (firstTreeOccurrenceRelabel_even a (firstTreeBalancedRoleEnum role h) ha)
      (d := d) C _ _ _ (fun _ => (1 : ℂ)))

/-- The complete balanced selection sum of the ordered words at fixed
vertex number. The final factorial belongs to the logarithm, so this
polynomial represents the unnormalized joint cumulant. -/
noncomputable def finiteVolumeBBFWordPolynomial
    {r N m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (black : Fin N → Bool) (b w : Fin N → Fin m) (e : Fin N → GeneratorSpace d) :
    Algebra d :=
  ∑ S : Finset (Fin N),
    let role := firstTreeChoiceRole black S
    if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
      finiteVolumeBBFChoicePolynomial C a role h b w e
    else 0

/-- All balanced selections of a tuple give its joint cumulant.
Every independent occurrence choice is included exactly once. -/
theorem finiteVolumeBBFWordPolynomial_eq_cumulant
    {r N m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (ha : ∀ i, Even (a.words i).length)
    (black : Fin N → Bool) (b w : Fin N → Fin m) (e : Fin N → GeneratorSpace d) :
    finiteVolumeBBFWordPolynomial C a black b w e =
      gaussianCovarianceJointCumulant C
        (a.insertion (firstTreeOriginalFastVectors black b w + (fun i => (0, e i)))) := by
  rw [firstTreeActualCumulant_balanced_choices]
  unfold finiteVolumeBBFWordPolynomial
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  dsimp only
  by_cases h : firstTreeRoleCount (firstTreeChoiceRole black S) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole black S) .fastBlack
  · rw [dite_eq_left h, ite_eq_left h.symm]
    exact finiteVolumeBBFChoicePolynomial_eq_cumulant C a ha _ h b w e
  · rw [dite_eq_right h, ite_eq_right (Ne.symm h)]

/-- The order-`r+1` BBF polynomial uses every ordered tuple of input
words, the balanced selections within that tuple, and the logarithmic
factorial. It applies to finite Fourier and real-space mode sets alike. -/
noncomputable def finiteVolumeBBFOrderPolynomial {X I : Type*} [Fintype I]
    {m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (word : I → List X) (c : I → ℂ)
    (black : X → Bool) (b w : X → Fin m) (e : X → GeneratorSpace d)
    (r : ℕ) : Algebra d :=
  ∑ p : Fin (r + 1) → I, ((r + 1).factorial : ℂ)⁻¹ •
    let words := word ∘ p
    let a := firstTreeInputWordFamily words
    let label := firstTreeInputSlotLabel words
    (∏ i, c (p i)) • finiteVolumeBBFWordPolynomial C a (black ∘ label) (b ∘ label)
      (w ∘ label) (e ∘ label)

/-- Fixed-order BBF identity for an actual finite Gaussian shell. The
input presentation may use any finite index of weighted even words.
The same identity computes the vacuum by taking the empty coordinate,
and survives postcomposition by any linear readout on the output. -/
theorem finiteVolumeBBFOrderPolynomial_eq_logCoefficient_of_wordSum
    {X I : Type*} [Fintype I] {n m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (ξ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (V : Algebra n) (word : I → List X) (c : I → ℂ)
    (v : X → GeneratorSpace n) (black : X → Bool) (b w : X → Fin m)
    (hv : ∀ x, ξ (v x) = if black x then blackVector (b x) else whiteVector (w x))
    (heven : ∀ i, Even (word i).length)
    (hV : V = ∑ i, c i • ((word i).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod)
    (r : ℕ) :
    finiteVolumeBBFOrderPolynomial C word c black b w (ψ ∘ v) r =
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        ((externalCovarianceFunctional C).comp
          (ExteriorAlgebra.map (ξ.prod ψ)).toLinearMap) V) (r + 1) := by
  let M := ExteriorAlgebra.map (ξ.prod ψ)
  let E := externalCovarianceFunctional (d := d) C
  let Y (i : I) : Algebra n :=
    c i • ((word i).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod
  have hMY (i : I) : M (Y i) =
      c i • ((word i).map (fun x => ExteriorAlgebra.ι ℂ ((ξ.prod ψ) (v x)))).prod := by
    simp only [Y, M, map_smul, map_list_prod, List.map_map, Function.comp_def,
      ExteriorAlgebra.map_apply_ι]
  have hm : firstSourceExternalMomentSeries E (∑ i, M (Y i)) =
      firstSourceExternalMomentSeries (E.comp M.toLinearMap) V := by
    ext j
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply]
    rw [← map_sum, ← map_pow, ← hV]
  change _ = firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
    (E.comp M.toLinearMap) V) (r + 1)
  rw [← hm, ← firstSourceGaussianTupleCumulant_log_coefficient C]
  unfold finiteVolumeBBFOrderPolynomial
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  dsimp only
  let words := word ∘ p
  let a := firstTreeInputWordFamily words
  let label := firstTreeInputSlotLabel words
  rw [finiteVolumeBBFWordPolynomial_eq_cumulant C a
    (firstTreeInputWordFamily_even words (fun i => heven (p i)))]
  simp only [← firstSourceCumulantMultilinear_gaussian]
  rw [← (firstSourceCumulantMultilinear E).map_smul_univ]
  congr 1
  funext i
  rw [hMY]
  congr 1
  have hvec : firstTreeOriginalFastVectors (black ∘ label) (b ∘ label) (w ∘ label) +
      (fun j => (0, ((ψ ∘ v) ∘ label) j)) = ((ξ.prod ψ) ∘ v) ∘ label := by
    funext j
    simp [firstTreeOriginalFastVectors, hv, Function.comp_def]
  change a.insertion
    (firstTreeOriginalFastVectors (black ∘ label) (b ∘ label) (w ∘ label) +
      (fun j => (0, ((ψ ∘ v) ∘ label) j))) i = _
  rw [hvec]
  exact firstTreeInputWordFamily_insertion words ((ξ.prod ψ) ∘ v) i

/-- A colour-preserving Fourier substitution pulls the shell multiplier
back to a covariance on the original labels. The signed BBF expansion
can therefore be evaluated directly on the quotient site and jet labels
even when each fast field on those labels is a sum of Fourier modes. -/
theorem finiteVolumeBBFOrderPolynomial_eq_logCoefficient_of_colourLinearWordSum
    {X I : Type*} [Fintype I] {n m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (B W : Fin n → Fin m → ℂ)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (V : Algebra n) (word : I → List X) (c : I → ℂ)
    (black : X → Bool) (b w : X → Fin n)
    (heven : ∀ i, Even (word i).length)
    (hV : V = ∑ i, c i • ((word i).map (fun x => ExteriorAlgebra.ι ℂ
      (if black x then blackVector (b x) else whiteVector (w x)))).prod)
    (r : ℕ) :
    let C' : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b
    let v := fun x => if black x then blackVector (b x) else whiteVector (w x)
    finiteVolumeBBFOrderPolynomial C' word c black b w (ψ ∘ v) r =
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        ((externalCovarianceFunctional C).comp
          (ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prod ψ)).toLinearMap)
        V) (r + 1) := by
  intro C' v
  rw [finiteVolumeBBFOrderPolynomial_eq_logCoefficient_of_wordSum C' LinearMap.id ψ
    V word c v black b w (fun _ => rfl) heven hV r]
  congr 2
  apply LinearMap.ext
  intro F
  let f := firstStepGaussianLinearGeneratorMap B W
  let P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n × GeneratorSpace d := LinearMap.id.prod ψ
  have hP : (f.prodMap (LinearMap.id (R := ℂ) (M := GeneratorSpace d))).comp P =
      f.prod ψ := by
    ext x <;> simp [P]
  change externalCovarianceFunctional C' (ExteriorAlgebra.map P F) =
    externalCovarianceFunctional C (ExteriorAlgebra.map (f.prod ψ) F)
  rw [← hP, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
    externalCovarianceFunctional_colourLinear_naturality C B W LinearMap.id,
    ExteriorAlgebra.map_id, AlgHom.id_apply]

end TiltedIsing.Impl.RG
