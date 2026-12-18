-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusSetup
public import TiltedIsing.Impl.RG.FirstSourcesExternalLog
public import TiltedIsing.Impl.RG.DiracParityWickGraphs
import TiltedIsing.Impl.RG.TruncatedExpectationColourBalance
import Mathlib.Tactic

/-! # Finite moments of the interacting reference partition (§5.7.3 [`sec:height-gaussianity`]) -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann Classical

private theorem referenceDensityTorusSourceInsertion_commute
    (L : ℝ) (hL : 0 < L) (N : ℕ) (J : ReferenceDensityTorusSource)
    (F : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    Commute (referenceDensityTorusSourceInsertion L hL N J) F := by
  unfold referenceDensityTorusSourceInsertion
  apply Commute.sum_left
  intro a _
  change (_ • referenceDensityTorusDensityFourier L hL N a.chirality a.momentum) * F =
    F * (_ • referenceDensityTorusDensityFourier L hL N a.chirality a.momentum)
  rw [smul_mul_assoc, mul_smul_comm, referenceDensityTorusDensityFourier,
    (bilinearForm_commute _ F).eq]

private theorem referenceDensityTorusInteraction_eq_smul
    (L : ℝ) (hL : 0 < L) (N : ℕ) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ) :
    referenceDensityTorusInteraction L hL N g vHat =
      g • referenceDensityTorusInteraction L hL N 1 vHat := by
  simp only [referenceDensityTorusInteraction, Finset.smul_sum, one_mul, smul_smul, mul_assoc]

/-- The actual finite partition separates into the interaction and source exponentials inside
the normalized Berezin expectation. -/
theorem referenceDensityTorusPartition_eq_insertedExponentials
    (L : ℝ) (hL : 0 < L) (N : ℕ) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ)
    (J : ReferenceDensityTorusSource) :
    referenceDensityTorusPartition L hL N g vHat J =
      gaussianExpectation (referenceDensityTorusFullKernel L hL N)
        (referenceDensityTorusFullKernelDet_ne_zero L hL N)
        (grassmannExp (referenceDensityTorusInteraction L hL N g vHat)
          (referenceDensityTorusInteraction_even_zeroScalar L hL N g vHat).1
          (referenceDensityTorusInteraction_even_zeroScalar L hL N g vHat).2 *
         grassmannExp (referenceDensityTorusSourceInsertion L hL N J)
          (referenceDensityTorusSourceInsertion_even_zeroScalar L hL N J).1
          (referenceDensityTorusSourceInsertion_even_zeroScalar L hL N J).2) := by
  unfold referenceDensityTorusPartition
  have hI := referenceDensityTorusInteraction_even_zeroScalar L hL N g vHat
  have hJ := referenceDensityTorusSourceInsertion_even_zeroScalar L hL N J
  exact congrArg (gaussianExpectation _ _) (grassmannExp_add_of_commute _ _
    hI.1 hI.2 hJ.1 hJ.2 (referenceDensityTorusSourceInsertion_commute L hL N J _).symm)

/-- Expansion of the actual cutoff partition into finite source and interaction moments.
The cutoff in the two sums is the size used by `grassmannExp`. -/
theorem referenceDensityTorusPartition_eq_mixedMomentSum
    (L : ℝ) (hL : 0 < L) (N : ℕ) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ)
    (J : ReferenceDensityTorusSource) :
    let d := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
    let B := (Finset.univ : Finset (Finset (Fin (2 * d)))).card + 1
    let I := referenceDensityTorusInteraction L hL N 1 vHat
    let S := referenceDensityTorusSourceInsertion L hL N J
    referenceDensityTorusPartition L hL N g vHat J =
      ∑ r ∈ Finset.range B, ∑ m ∈ Finset.range B,
        (((r.factorial : ℂ)⁻¹ * g ^ r) * (m.factorial : ℂ)⁻¹) *
          gaussianExpectation (referenceDensityTorusFullKernel L hL N)
            (referenceDensityTorusFullKernelDet_ne_zero L hL N) (I ^ r * S ^ m) := by
  dsimp only
  rw [referenceDensityTorusPartition_eq_insertedExponentials]
  unfold grassmannExp finiteExp
  simp only [referenceDensityTorusInteraction_eq_smul L hL N g vHat, smul_pow,
    smul_smul, Finset.sum_mul, Finset.mul_sum, ← gaussianExpectationLinearMap_apply,
    map_sum, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- The actual reweighted subset moments for individually labelled source insertions.
The zero-source normalization is the finite partition function from D1. -/
@[expose] noncomputable def referenceDensityTorusReweightedSourceMoment
    (L : ℝ) (hL : 0 < L) (N : ℕ) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ)
    {V : Type*} [LinearOrder V] (J : V → ReferenceDensityTorusSource) (S : Finset V) : ℂ :=
  let I := referenceDensityTorusInteraction L hL N g vHat
  let hI := referenceDensityTorusInteraction_even_zeroScalar L hL N g vHat
  gaussianExpectation (referenceDensityTorusFullKernel L hL N)
      (referenceDensityTorusFullKernelDet_ne_zero L hL N)
      (grassmannExp I hI.1 hI.2 *
        ((S.sort (· ≤ ·)).map (fun v => referenceDensityTorusSourceInsertion L hL N (J v))).prod) /
    referenceDensityTorusPartition L hL N g vHat ∅

/-- Each block of the normalized source moment partition is a finite sum of the
original Berezin moments with labelled source insertions and repeated interaction vertices. -/
theorem referenceDensityTorusReweightedSourceMoment_eq_momentSum
    (L : ℝ) (hL : 0 < L) (N : ℕ) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ)
    {V : Type*} [LinearOrder V] (J : V → ReferenceDensityTorusSource) (S : Finset V) :
    let d := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
    let B := (Finset.univ : Finset (Finset (Fin (2 * d)))).card + 1
    let I := referenceDensityTorusInteraction L hL N 1 vHat
    let A := ((S.sort (· ≤ ·)).map
      (fun i => referenceDensityTorusSourceInsertion L hL N (J i))).prod
    referenceDensityTorusReweightedSourceMoment L hL N g vHat J S =
      (∑ r ∈ Finset.range B, ((r.factorial : ℂ)⁻¹ * g ^ r) *
        gaussianExpectation (referenceDensityTorusFullKernel L hL N)
          (referenceDensityTorusFullKernelDet_ne_zero L hL N) (I ^ r * A)) /
        referenceDensityTorusPartition L hL N g vHat ∅ := by
  dsimp only
  unfold referenceDensityTorusReweightedSourceMoment grassmannExp finiteExp
  simp only [referenceDensityTorusInteraction_eq_smul L hL N g vHat, smul_pow, smul_smul,
    Finset.sum_mul, ← gaussianExpectationLinearMap_apply, map_sum,
    smul_mul_assoc, map_smul, smul_eq_mul]

private theorem referenceDensityTorusPartition_empty_eq_expectation
    (L : ℝ) (hL : 0 < L) (N : ℕ) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ) :
    referenceDensityTorusPartition L hL N g vHat ∅ =
      gaussianExpectation (referenceDensityTorusFullKernel L hL N)
        (referenceDensityTorusFullKernelDet_ne_zero L hL N)
        (grassmannExp (referenceDensityTorusInteraction L hL N g vHat)
          (referenceDensityTorusInteraction_even_zeroScalar L hL N g vHat).1
          (referenceDensityTorusInteraction_even_zeroScalar L hL N g vHat).2) := by
  rw [referenceDensityTorusPartition_eq_insertedExponentials]
  simp only [grassmannExp_eq_nilpotent_exp, referenceDensityTorusSourceInsertion,
    Finset.sum_empty, IsNilpotent.exp_zero, mul_one]

theorem referenceDensityTorusReweightedSourceMoment_empty
    (L : ℝ) (hL : 0 < L) (N : ℕ) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ)
    {V : Type*} [LinearOrder V] (J : V → ReferenceDensityTorusSource)
    (hZ : referenceDensityTorusPartition L hL N g vHat ∅ ≠ 0) :
    referenceDensityTorusReweightedSourceMoment L hL N g vHat J ∅ = 1 := by
  unfold referenceDensityTorusReweightedSourceMoment
  simpa only [Finset.sort_empty, List.map_nil, List.prod_nil, mul_one,
    ← referenceDensityTorusPartition_empty_eq_expectation] using div_self hZ

/-- The mixed reference source coefficient in the logarithm of the normalized cutoff moments
is the ordered-partition sum of those actual Berezin moments. -/
theorem referenceDensityTorusReweightedSourceLog_eq_cumulant
    (L : ℝ) (hL : 0 < L) (N : ℕ) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ)
    {V : Type*} [Fintype V] [LinearOrder V] (J : V → ReferenceDensityTorusSource)
    (hZ : referenceDensityTorusPartition L hL N g vHat ∅ ≠ 0) :
    letI : DecidableEq V := Classical.decEq V
    let M := referenceDensityTorusReweightedSourceMoment L hL N g vHat J
    (firstSourceExternalLogMomentPolynomial M).coeff
      (firstSourceLabelDegree (Finset.univ : Finset V)) =
      ∑ r ∈ (Finset.range (Fintype.card V + 1)).erase 0,
        (((-1 : ℂ) ^ (r - 1)) / (r : ℂ)) •
          ∑ f : V → Fin r, if Function.Surjective f then
            (List.ofFn fun j => M (firstSourceLabelFibers f j)).prod else 0 := by
  classical
  dsimp only
  simpa only [smul_eq_mul] using firstSourceExternalLogMomentPolynomial_coefficient _
    (referenceDensityTorusReweightedSourceMoment_empty L hL N g vHat J hZ)

/-- Wick expansion for an arbitrary ordered word of the actual retained density Fourier modes.
Each mode contributes one black and one white index. The determinant keeps the fermionic signs
and includes repeated indices (§5.7.3 [`sec:height-gaussianity`]). -/
theorem referenceDensityTorusDensityWord_wick
    (L : ℝ) (hL : 0 < L) (N q : ℕ) (χ : Fin q → Bool)
    (p : Fin q → ℤ × ℤ) :
    let d := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
    let K := referenceDensityTorusFullKernel L hL N
    let hK := referenceDensityTorusFullKernelDet_ne_zero L hL N
    gaussianExpectation K hK
        (List.ofFn fun j => referenceDensityTorusDensityFourier L hL N (χ j) (p j)).prod =
      ∑ a : Fin q → Fin d × Fin d,
        (∏ j, referenceDensityTorusDensityMatrix L hL N (χ j) (p j) (a j).1 (a j).2) *
          (Matrix.of fun i j => K⁻¹ (a j).2 (a i).1).det := by
  dsimp only
  let d := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
  let K := referenceDensityTorusFullKernel L hL N
  let hK := referenceDensityTorusFullKernelDet_ne_zero L hL N
  let M (j : Fin q) := referenceDensityTorusDensityMatrix L hL N (χ j) (p j)
  let F := (gaussianExpectationLinearMap K hK).compMultilinearMap
    (MultilinearMap.mkPiAlgebraFin ℂ q (Algebra d))
  have hF (z : Fin q → Algebra d) :
      F z = gaussianExpectation K hK (List.ofFn z).prod := by
    simp [F, gaussianExpectationLinearMap_apply]
  have hρ (j : Fin q) : referenceDensityTorusDensityFourier L hL N (χ j) (p j) =
      ∑ a : Fin d × Fin d, M j a.1 a.2 • pair a.1 a.2 := by
    rw [Fintype.sum_prod_type]
    rfl
  change _ = ∑ a : Fin q → Fin d × Fin d,
    (∏ j, M j (a j).1 (a j).2) * (Matrix.of fun i j => K⁻¹ (a j).2 (a i).1).det
  rw [← hF]
  simp_rw [hρ]
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [F.map_smul_univ, hF, gaussianExpectation_pairWord_wick, smul_eq_mul]

/-- The squarefree log coefficient of a selected complete vertex word in the full reference
Gaussian is its signed connected Wick sum. The colour occurrences remain distinct even when
their retained Fourier labels coincide. -/
theorem referenceDensityTorusOccurrenceLog_eq_connectedWick
    (L : ℝ) (hL : 0 < L) (N : ℕ)
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + 0))
    (b w : Fin q → Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
    (heven : ∀ v, Even (a.words v).length) :
    let K := referenceDensityTorusFullKernel L hL N
    let e : Fin 0 → GeneratorSpace 0 := fun _ => 0
    let X := a.insertion (gaussianPhysicalSourceVectors b w e)
    let M := fun S : Finset V =>
      externalGaussianExpectation K (referenceDensityTorusFullKernelDet_ne_zero L hL N)
        (((S.sort (· ≤ ·)).map X).prod)
    (firstSourceExternalLogMomentPolynomial M).coeff
      (firstSourceLabelDegree (Finset.univ : Finset V)) =
      (a.wickSign * ∑ σ : Equiv.Perm (Fin q),
        if (diracWickContractionGraph
          (fun j : Fin q => a.owner (Fin.castAdd 0 (Fin.castAdd q j)))
          (fun j : Fin q => a.owner (Fin.castAdd 0 (Fin.natAdd q j))) σ).reachableSetoid = ⊤ then
          gaussianMomentCoefficient (K⁻¹.transpose.submatrix b w) σ else 0) •
            ExteriorAlgebra.ιMulti ℂ 0 e := by
  classical
  dsimp only
  simp_rw [← externalCovarianceFunctional_eq _ (referenceDensityTorusFullKernelDet_ne_zero L hL N)]
  rw [firstSourceGaussianExternalLog_coefficient]
  exact diracBerezinCumulant_wick_graph_sum a b w _ _ heven

/-! ### Finite cutoff moments and connected Wick terms

```lean
theorem referenceDensityTorusPartition_eq_mixedMomentSum
    (L : ℝ) (hL : 0 < L) (N : ℕ) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ)
    (J : ReferenceDensityTorusSource) :
    let d := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
    let B := (Finset.univ : Finset (Finset (Fin (2 * d)))).card + 1
    let I := referenceDensityTorusInteraction L hL N 1 vHat
    let S := referenceDensityTorusSourceInsertion L hL N J
    referenceDensityTorusPartition L hL N g vHat J =
      ∑ r ∈ Finset.range B, ∑ m ∈ Finset.range B,
        (((r.factorial : ℂ)⁻¹ * g ^ r) * (m.factorial : ℂ)⁻¹) *
          gaussianExpectation (referenceDensityTorusFullKernel L hL N)
            (referenceDensityTorusFullKernelDet_ne_zero L hL N) (I ^ r * S ^ m)
```

`L`, `hL`, and `N` give the finite torus, `g` and `vHat` its interaction, and `J` its source. The two sums expand the actual partition in interaction and source powers with both factorials.

```lean
theorem referenceDensityTorusReweightedSourceLog_eq_cumulant
    (L : ℝ) (hL : 0 < L) (N : ℕ) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ)
    {V : Type*} [Fintype V] [LinearOrder V] (J : V → ReferenceDensityTorusSource)
    (hZ : referenceDensityTorusPartition L hL N g vHat ∅ ≠ 0) :
    letI : DecidableEq V := Classical.decEq V
    let M := referenceDensityTorusReweightedSourceMoment L hL N g vHat J
    (firstSourceExternalLogMomentPolynomial M).coeff
      (firstSourceLabelDegree (Finset.univ : Finset V)) =
      ∑ r ∈ (Finset.range (Fintype.card V + 1)).erase 0,
        (((-1 : ℂ) ^ (r - 1)) / (r : ℂ)) •
          ∑ f : V → Fin r, if Function.Surjective f then
            (List.ofFn fun j => M (firstSourceLabelFibers f j)).prod else 0
```

`J` gives the labelled source family and `hZ` ensures the zero-source partition can normalize the moments. The full squarefree logarithmic coefficient is the ordered-partition cumulant.

```lean
theorem referenceDensityTorusDensityWord_wick
    (L : ℝ) (hL : 0 < L) (N q : ℕ) (χ : Fin q → Bool)
    (p : Fin q → ℤ × ℤ) :
    let d := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
    let K := referenceDensityTorusFullKernel L hL N
    let hK := referenceDensityTorusFullKernelDet_ne_zero L hL N
    gaussianExpectation K hK
        (List.ofFn fun j => referenceDensityTorusDensityFourier L hL N (χ j) (p j)).prod =
      ∑ a : Fin q → Fin d × Fin d,
        (∏ j, referenceDensityTorusDensityMatrix L hL N (χ j) (p j) (a j).1 (a j).2) *
          (Matrix.of fun i j => K⁻¹ (a j).2 (a i).1).det
```

`χ` and `p` prescribe every density mode. The sum lists all choices of black and white Fourier labels and evaluates each term by its covariance determinant.

```lean
theorem referenceDensityTorusOccurrenceLog_eq_connectedWick
    (L : ℝ) (hL : 0 < L) (N : ℕ)
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + 0))
    (b w : Fin q → Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
    (heven : ∀ v, Even (a.words v).length) :
    let K := referenceDensityTorusFullKernel L hL N
    let e : Fin 0 → GeneratorSpace 0 := fun _ => 0
    let X := a.insertion (gaussianPhysicalSourceVectors b w e)
    let M := fun S : Finset V =>
      externalGaussianExpectation K (referenceDensityTorusFullKernelDet_ne_zero L hL N)
        (((S.sort (· ≤ ·)).map X).prod)
    (firstSourceExternalLogMomentPolynomial M).coeff
      (firstSourceLabelDegree (Finset.univ : Finset V)) =
      (a.wickSign * ∑ σ : Equiv.Perm (Fin q),
        if (diracWickContractionGraph
          (fun j : Fin q => a.owner (Fin.castAdd 0 (Fin.castAdd q j)))
          (fun j : Fin q => a.owner (Fin.castAdd 0 (Fin.natAdd q j))) σ).reachableSetoid = ⊤ then
          gaussianMomentCoefficient (K⁻¹.transpose.submatrix b w) σ else 0) •
            ExteriorAlgebra.ιMulti ℂ 0 e
```

`a` assigns labelled field occurrences to complete even vertices, and `b` and `w` are their physical Fourier labels. The graph connectedness condition selects Wick permutations in the logarithmic coefficient.
-/

end TiltedIsing.Impl.RG
