-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusWickExpansion
public import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
public import Mathlib.Order.Sum.Order

/-! # Finite coefficient assembly for the reference density interaction

Every source vertex and every labelled copy of the unit-coupling interaction
is expanded independently in the squarefree logarithm (§5.7.3 [`sec:height-gaussianity`]).
-/

public section

open scoped BigOperators
open Classical

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The full squarefree log coefficient is the scalar labelled cumulant. -/
theorem referenceDensityLog_apply {V A B : Type*}
    [Fintype V] [LinearOrder V] [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (E : A →ₗ[ℂ] B) (hE : E 1 = 1) (X : V → A) :
    (firstSourceExternalLogMomentPolynomial
      (fun S : Finset V => E ((S.sort (· ≤ ·)).map X).prod)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset V)) =
      firstSourceCumulantMultilinear E X := by
  rw [firstSourceExternalLogMomentPolynomial_coefficient _
    (by simpa only [Finset.sort_empty, List.map_nil, List.prod_nil] using hE)]
  simp only [firstSourceCumulantMultilinear, MultilinearMap.sum_apply,
    MultilinearMap.smul_apply]
  simp_rw [← firstSourceBlockMomentMultilinear_apply E]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  refine Finset.sum_congr (by ext; simp) fun f _ => ?_
  by_cases hf : Function.Surjective f <;> simp [hf]

/-- The connected coefficient with independently labelled source and interaction
vertices. The exponential interaction convention gives one factor of `1 / r!`
for the `r` copies of the unit-coupling interaction. -/
@[expose] noncomputable def referenceDensityTorusPolarizedCoefficient
    (L : ℝ) (hL : 0 < L) (N : ℕ) (vHat : (ℤ × ℤ) → ℂ)
    {m : ℕ} (J : Fin m → ReferenceDensityTorusSource) (r : ℕ) : ℂ :=
  let K := referenceDensityTorusFullKernel L hL N
  let E := gaussianExpectationLinearMap K (referenceDensityTorusFullKernelDet_ne_zero L hL N)
  let X : Fin m ⊕ₗ Fin r → _ := Sum.elim (fun i => referenceDensityTorusSourceInsertion L hL N (J i))
    (fun _ : Fin r => referenceDensityTorusInteraction L hL N 1 vHat)
  (r.factorial : ℂ)⁻¹ * (firstSourceExternalLogMomentPolynomial
    (fun S : Finset (Fin m ⊕ₗ Fin r) => E ((S.sort (· ≤ ·)).map X).prod)).coeff
      (firstSourceLabelDegree (Finset.univ : Finset (Fin m ⊕ₗ Fin r)))

/-- Actual source terms and interaction momenta are selected independently in the
full polarized logarithmic coefficient. The weight of each choice is the product
of the original vertex coefficients. -/
theorem referenceDensityTorusPolarizedCoefficient_eq_sum
    (L : ℝ) (hL : 0 < L) (N : ℕ) (vHat : (ℤ × ℤ) → ℂ)
    {m : ℕ} (J : Fin m → ReferenceDensityTorusSource) (r : ℕ) :
    let K := referenceDensityTorusFullKernel L hL N
    let E := gaussianExpectationLinearMap K (referenceDensityTorusFullKernelDet_ne_zero L hL N)
    let A : (i : Fin m ⊕ₗ Fin r) → Type := fun i =>
      match i with
      | .inl j => {a // a ∈ J j}
      | .inr _ => {p // p ∈ referenceDensityTorusDifferenceSet L hL N}
    letI : (i : Fin m ⊕ₗ Fin r) → Fintype (A i) := fun i =>
      match i with
      | .inl j => inferInstanceAs (Fintype {a // a ∈ J j})
      | .inr _ => inferInstanceAs (Fintype {p // p ∈ referenceDensityTorusDifferenceSet L hL N})
    let X (i : Fin m ⊕ₗ Fin r) : A i → _ :=
      match i with
      | .inl _ => fun a => referenceDensityTorusDensityFourier L hL N a.val.chirality a.val.momentum
      | .inr _ => fun p => referenceDensityTorusDensityFourier L hL N true p.val *
          referenceDensityTorusDensityFourier L hL N false (-p.val)
    let c (i : Fin m ⊕ₗ Fin r) : A i → ℂ :=
      match i with
      | .inl _ => fun a => a.val.coefficient
      | .inr _ => fun p => (L : ℂ)^2 * vHat p.val
    referenceDensityTorusPolarizedCoefficient L hL N vHat J r =
      (r.factorial : ℂ)⁻¹ * ∑ a : (i : Fin m ⊕ₗ Fin r) → A i,
        (∏ i, c i (a i)) *
          (firstSourceExternalLogMomentPolynomial
            (fun S : Finset (Fin m ⊕ₗ Fin r) => E ((S.sort (· ≤ ·)).map
              (fun i => X i (a i))).prod)).coeff
                (firstSourceLabelDegree (Finset.univ : Finset (Fin m ⊕ₗ Fin r))) := by
  intro K E A X c
  letI : (i : Fin m ⊕ₗ Fin r) → Fintype (A i) := fun i =>
    match i with
    | .inl j => inferInstanceAs (Fintype {a // a ∈ J j})
    | .inr _ => inferInstanceAs (Fintype {p // p ∈ referenceDensityTorusDifferenceSet L hL N})
  unfold referenceDensityTorusPolarizedCoefficient
  have hE : E 1 = 1 := by
    dsimp only [E]
    rw [gaussianExpectationLinearMap_apply, gaussianExpectation_one]
  let Y : Fin m ⊕ₗ Fin r → _ :=
    Sum.elim (fun i => referenceDensityTorusSourceInsertion L hL N (J i))
      (fun _ : Fin r => referenceDensityTorusInteraction L hL N 1 vHat)
  change (r.factorial : ℂ)⁻¹ * (firstSourceExternalLogMomentPolynomial
    (fun S : Finset (Fin m ⊕ₗ Fin r) => E ((S.sort (· ≤ ·)).map Y).prod)).coeff
      (firstSourceLabelDegree (Finset.univ : Finset (Fin m ⊕ₗ Fin r))) = _
  rw [referenceDensityLog_apply E hE Y]
  simp_rw [referenceDensityLog_apply E hE]
  congr 1
  let M := firstSourceCumulantMultilinear (V := Fin m ⊕ₗ Fin r) E
  trans M (fun i => ∑ a : A i, c i a • X i a)
  · apply congrArg M
    funext i
    change Fin m ⊕ Fin r at i
    cases i with
    | inl j =>
      change referenceDensityTorusSourceInsertion L hL N (J j) =
        ∑ a : {a // a ∈ J j}, a.val.coefficient •
          referenceDensityTorusDensityFourier L hL N a.val.chirality a.val.momentum
      rw [referenceDensityTorusSourceInsertion, Finset.univ_eq_attach]
      exact (Finset.sum_attach (J j)
        (fun a => a.coefficient •
          referenceDensityTorusDensityFourier L hL N a.chirality a.momentum)).symm
    | inr j =>
      change referenceDensityTorusInteraction L hL N 1 vHat =
        ∑ p : {p // p ∈ referenceDensityTorusDifferenceSet L hL N},
          ((L : ℂ)^2 * vHat p.val) •
            (referenceDensityTorusDensityFourier L hL N true p.val *
              referenceDensityTorusDensityFourier L hL N false (-p.val))
      simp only [referenceDensityTorusInteraction, one_mul, Finset.univ_eq_attach]
      exact (Finset.sum_attach (referenceDensityTorusDifferenceSet L hL N)
        (fun p => ((L : ℂ)^2 * vHat p) •
          (referenceDensityTorusDensityFourier L hL N true p *
            referenceDensityTorusDensityFourier L hL N false (-p)))).symm
  · rw [M.map_sum]
    exact Finset.sum_congr rfl fun a _ => M.map_smul_univ _ _

/-- Expand the selected Fourier densities into complete Grassmann pair words,
at all vertices of their scalar logarithmic coefficient simultaneously (§5.7.3 [`sec:height-gaussianity`]).
The local degree can be one for a source and two for an interaction. -/
theorem referenceDensityTorusSelectedDensityLog_eq_pairWordSum
    (L : ℝ) (hL : 0 < L) (N : ℕ) {V : Type*} [Fintype V] [LinearOrder V]
    (degree : V → ℕ) (χ : (v : V) → Fin (degree v) → Bool)
    (p : (v : V) → Fin (degree v) → ℤ × ℤ) :
    let d := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
    let K := referenceDensityTorusFullKernel L hL N
    let E := gaussianExpectationLinearMap K (referenceDensityTorusFullKernelDet_ne_zero L hL N)
    let X := fun v => (List.ofFn fun i =>
      referenceDensityTorusDensityFourier L hL N (χ v i) (p v i)).prod
    let W (v : V) (a : Fin (degree v) → Fin d × Fin d) :=
      (List.ofFn fun i => pair (a i).1 (a i).2).prod
    let c (v : V) (a : Fin (degree v) → Fin d × Fin d) :=
      ∏ i, referenceDensityTorusDensityMatrix L hL N (χ v i) (p v i) (a i).1 (a i).2
    (firstSourceExternalLogMomentPolynomial (fun S : Finset V =>
      E ((S.sort (· ≤ ·)).map X).prod)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset V)) =
      ∑ a : (v : V) → Fin (degree v) → Fin d × Fin d,
        (∏ v, c v (a v)) *
          (firstSourceExternalLogMomentPolynomial (fun S : Finset V =>
            E ((S.sort (· ≤ ·)).map (fun v => W v (a v))).prod)).coeff
              (firstSourceLabelDegree (Finset.univ : Finset V)) := by
  intro d K E X W c
  have hE : E 1 = 1 := by
    dsimp only [E]
    rw [gaussianExpectationLinearMap_apply, gaussianExpectation_one]
  have hexpand (v : V) : X v =
      ∑ a : Fin (degree v) → Fin d × Fin d, c v a • W v a := by
    let F := MultilinearMap.mkPiAlgebraFin ℂ (degree v) (Grassmann.Algebra d)
    let M := fun i => referenceDensityTorusDensityMatrix L hL N (χ v i) (p v i)
    have hρ (i : Fin (degree v)) :
        referenceDensityTorusDensityFourier L hL N (χ v i) (p v i) =
          ∑ a : Fin d × Fin d, M i a.1 a.2 • pair a.1 a.2 := by
      rw [Fintype.sum_prod_type]
      rfl
    change F (fun i => referenceDensityTorusDensityFourier L hL N (χ v i) (p v i)) = _
    simp_rw [hρ]
    rw [F.map_sum]
    exact Finset.sum_congr rfl fun a _ => F.map_smul_univ _ _
  simp_rw [referenceDensityLog_apply E hE]
  let M := firstSourceCumulantMultilinear (V := V) E
  change M X = _
  rw [show X = (fun v => ∑ a, c v a • W v a) from funext hexpand, M.map_sum]
  exact Finset.sum_congr rfl fun a _ => M.map_smul_univ _ _

/-- Assemble independently selected complete words in the full cutoff logarithm.
The hypothesis specifies how a tuple of local choices is encoded on the common
occurrence carrier. The formula retains the Wick signs and the original vertex
weights. -/
theorem referenceDensityTorusWeightedOccurrenceLog_eq_connectedWick
    (L : ℝ) (hL : 0 < L) (N : ℕ)
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q : ℕ}
    {I : V → Type*} [∀ v, Fintype (I v)]
    (a : GaussianOccurrenceFamily V (q + q + 0))
    (b w : ((v : V) → I v) → Fin q →
      Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
    (heven : ∀ v, Even (a.words v).length)
    (X : (v : V) → I v →
      GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) 0)
    (c : (v : V) → I v → ℂ)
    (hX : ∀ s : (v : V) → I v, (fun v => X v (s v)) =
      a.insertion (gaussianPhysicalSourceVectors (b s) (w s) (fun _ : Fin 0 => 0))) :
    let K := referenceDensityTorusFullKernel L hL N
    let E := externalGaussianExpectation (d := 0) K
      (referenceDensityTorusFullKernelDet_ne_zero L hL N)
    (firstSourceExternalLogMomentPolynomial (fun S : Finset V =>
      E ((S.sort (· ≤ ·)).map (fun v => ∑ i, c v i • X v i)).prod)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset V)) =
      ∑ s : (v : V) → I v,
        ((∏ v, c v (s v)) * a.wickSign *
          ∑ σ : Equiv.Perm (Fin q),
            if (diracWickContractionGraph
              (fun j : Fin q => a.owner (Fin.castAdd 0 (Fin.castAdd q j)))
              (fun j : Fin q => a.owner (Fin.castAdd 0 (Fin.natAdd q j))) σ).reachableSetoid = ⊤ then
              gaussianMomentCoefficient (K⁻¹.transpose.submatrix (b s) (w s)) σ else 0) •
            (1 : Grassmann.Algebra 0) := by
  intro K E
  let M := firstSourceCumulantMultilinear (V := V) E
  have hE : E 1 = 1 := externalGaussianExpectation_one _ _
  rw [referenceDensityLog_apply E hE]
  change M (fun v => ∑ i, c v i • X v i) = _
  rw [M.map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [M.map_smul_univ, hX s]
  unfold M
  rw [← referenceDensityLog_apply E hE]
  have hs := referenceDensityTorusOccurrenceLog_eq_connectedWick L hL N a (b s) (w s) heven
  dsimp only at hs
  rw [hs, ExteriorAlgebra.ιMulti_zero_apply, smul_smul, mul_assoc]

/-- Read the squarefree coefficient with no external Grassmann generators in the scalar
Gaussian. This identifies the occurrence formula's output ring with the scalar cutoff
logarithm on the original physical insertions. -/
theorem referenceDensityScalarLog_eq_externalLog
    {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (K : Matrix (Fin d) (Fin d) ℂ) (hK : K.det ≠ 0) (X : V → Grassmann.Algebra d) :
    let E := gaussianExpectationLinearMap K hK
    let E₀ := externalGaussianExpectation (d := 0) K hK
    let ι := ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace d) (GeneratorSpace 0))
    algebraMap ℂ (Grassmann.Algebra 0)
      ((firstSourceExternalLogMomentPolynomial (fun S : Finset V =>
        E ((S.sort (· ≤ ·)).map X).prod)).coeff
          (firstSourceLabelDegree (Finset.univ : Finset V))) =
      (firstSourceExternalLogMomentPolynomial (fun S : Finset V =>
        E₀ ((S.sort (· ≤ ·)).map (ι ∘ X)).prod)).coeff
          (firstSourceLabelDegree (Finset.univ : Finset V)) := by
  intro E E₀ ι
  let liftScalar : ℂ →ₐ[ℂ] Grassmann.Algebra 0 := Algebra.ofId _ _
  change liftScalar _ = _
  have hE : E 1 = 1 := by
    dsimp only [E]
    rw [gaussianExpectationLinearMap_apply, gaussianExpectation_one]
  have hE₀ : E₀ 1 = 1 := externalGaussianExpectation_one K hK
  have hS (S : Finset V) :
      E₀ ((S.sort (· ≤ ·)).map (ι ∘ X)).prod =
        liftScalar (E ((S.sort (· ≤ ·)).map X).prod) := by
    rw [← List.map_map, ← map_list_prod]
    dsimp only [E, E₀, ι]
    change _ = algebraMap ℂ (Grassmann.Algebra 0) _
    rw [gaussianExpectationLinearMap_apply, Algebra.algebraMap_eq_smul_one]
    simpa only [map_one, mul_one] using
      externalGaussianExpectation_separated K hK ((S.sort (· ≤ ·)).map X).prod
        (1 : Grassmann.Algebra 0)
  rw [firstSourceExternalLogMomentPolynomial_coefficient _
    (by simpa only [Finset.sort_empty, List.map_nil, List.prod_nil] using hE),
    firstSourceExternalLogMomentPolynomial_coefficient _
    (by simpa only [Finset.sort_empty, List.map_nil, List.prod_nil] using hE₀), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  congr 1
  rw [map_sum]
  refine Finset.sum_congr (by ext f; simp) fun f _ => ?_
  by_cases hf : Function.Surjective f
  · simp only [hf, ite_true, map_list_prod, List.map_ofFn, Function.comp_def]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext j
    exact (hS (firstSourceLabelFibers f j)).symm
  · simp [hf]

end TiltedIsing.Impl.RG
