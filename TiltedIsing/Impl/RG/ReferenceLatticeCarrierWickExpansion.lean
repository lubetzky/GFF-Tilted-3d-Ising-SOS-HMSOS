-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeTorusSetup
public import TiltedIsing.Impl.RG.FirstSourcesExternalLog
public import TiltedIsing.Impl.RG.DiracParityWickGraphs
import TiltedIsing.Impl.RG.TruncatedExpectationColourBalance
import Mathlib.Tactic

/-!
# Finite moments of the reference partition on a general carrier

The first shape-generic layer of the reference model (§5.7.3 [`sec:height-gaussianity`]), transferred from
`ReferenceDensityTorusWickExpansion.lean` to the generic carrier of
`ReferenceLatticeCarrier.lean`: the partition functional separates into the interaction and source
exponentials, expands into finite mixed moments, the normalized source moments and their
logarithm are the ordered-partition cumulants, an ordered word of density Fourier modes has the
Wick determinant expansion, and the squarefree log coefficient of a complete vertex word is its
signed connected Wick sum. The proofs are those of the square file, which use only the carrier
API; they hold for every carrier datum, in particular for the general lattice
`referenceLatticeDatum χ B hB N` and for GMT20's dimer-torus datum.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann Classical

private theorem referenceLatticeCarrierSourceInsertion_commute
    (D : ReferenceLatticeCarrierDatum) (J : ReferenceDensityTorusSource)
    (F : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D))) :
    Commute (referenceLatticeCarrierSourceInsertion D J) F := by
  unfold referenceLatticeCarrierSourceInsertion
  apply Commute.sum_left
  intro a _
  change (_ • referenceLatticeCarrierDensityFourier D a.chirality a.momentum) * F =
    F * (_ • referenceLatticeCarrierDensityFourier D a.chirality a.momentum)
  rw [smul_mul_assoc, mul_smul_comm, referenceLatticeCarrierDensityFourier,
    (bilinearForm_commute _ F).eq]

private theorem referenceLatticeCarrierInteraction_eq_smul
    (D : ReferenceLatticeCarrierDatum) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ) :
    referenceLatticeCarrierInteraction D g vHat =
      g • referenceLatticeCarrierInteraction D 1 vHat := by
  simp only [referenceLatticeCarrierInteraction, Finset.smul_sum, one_mul, smul_smul, mul_assoc]

/-- The actual finite partition separates into the interaction and source exponentials inside
the normalized Berezin expectation. -/
theorem referenceLatticeCarrierPartition_eq_insertedExponentials
    (D : ReferenceLatticeCarrierDatum) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ)
    (J : ReferenceDensityTorusSource) :
    referenceLatticeCarrierPartition D g vHat J =
      gaussianExpectation (referenceLatticeCarrierFullKernel D)
        (referenceLatticeCarrierFullKernelDet_ne_zero D)
        (grassmannExp (referenceLatticeCarrierInteraction D g vHat)
          (referenceLatticeCarrierInteraction_even_zeroScalar D g vHat).1
          (referenceLatticeCarrierInteraction_even_zeroScalar D g vHat).2 *
         grassmannExp (referenceLatticeCarrierSourceInsertion D J)
          (referenceLatticeCarrierSourceInsertion_even_zeroScalar D J).1
          (referenceLatticeCarrierSourceInsertion_even_zeroScalar D J).2) := by
  unfold referenceLatticeCarrierPartition
  have hI := referenceLatticeCarrierInteraction_even_zeroScalar D g vHat
  have hJ := referenceLatticeCarrierSourceInsertion_even_zeroScalar D J
  exact congrArg (gaussianExpectation _ _) (grassmannExp_add_of_commute _ _
    hI.1 hI.2 hJ.1 hJ.2 (referenceLatticeCarrierSourceInsertion_commute D J _).symm)

/-- Expansion of the actual cutoff partition into finite source and interaction moments.
The cutoff in the two sums is the size used by `grassmannExp`. -/
theorem referenceLatticeCarrierPartition_eq_mixedMomentSum
    (D : ReferenceLatticeCarrierDatum) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ)
    (J : ReferenceDensityTorusSource) :
    let d := Fintype.card (ReferenceLatticeCarrierFieldMode D)
    let B := (Finset.univ : Finset (Finset (Fin (2 * d)))).card + 1
    let I := referenceLatticeCarrierInteraction D 1 vHat
    let S := referenceLatticeCarrierSourceInsertion D J
    referenceLatticeCarrierPartition D g vHat J =
      ∑ r ∈ Finset.range B, ∑ m ∈ Finset.range B,
        (((r.factorial : ℂ)⁻¹ * g ^ r) * (m.factorial : ℂ)⁻¹) *
          gaussianExpectation (referenceLatticeCarrierFullKernel D)
            (referenceLatticeCarrierFullKernelDet_ne_zero D) (I ^ r * S ^ m) := by
  dsimp only
  rw [referenceLatticeCarrierPartition_eq_insertedExponentials]
  unfold grassmannExp finiteExp
  simp only [referenceLatticeCarrierInteraction_eq_smul D g vHat, smul_pow,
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
@[expose] noncomputable def referenceLatticeCarrierReweightedSourceMoment
    (D : ReferenceLatticeCarrierDatum) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ)
    {V : Type*} [LinearOrder V] (J : V → ReferenceDensityTorusSource) (S : Finset V) : ℂ :=
  let I := referenceLatticeCarrierInteraction D g vHat
  let hI := referenceLatticeCarrierInteraction_even_zeroScalar D g vHat
  gaussianExpectation (referenceLatticeCarrierFullKernel D)
      (referenceLatticeCarrierFullKernelDet_ne_zero D)
      (grassmannExp I hI.1 hI.2 *
        ((S.sort (· ≤ ·)).map (fun v => referenceLatticeCarrierSourceInsertion D (J v))).prod) /
    referenceLatticeCarrierPartition D g vHat ∅

/-- Each block of the normalized source moment partition is a finite sum of the
original Berezin moments with labelled source insertions and repeated interaction vertices. -/
theorem referenceLatticeCarrierReweightedSourceMoment_eq_momentSum
    (D : ReferenceLatticeCarrierDatum) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ)
    {V : Type*} [LinearOrder V] (J : V → ReferenceDensityTorusSource) (S : Finset V) :
    let d := Fintype.card (ReferenceLatticeCarrierFieldMode D)
    let B := (Finset.univ : Finset (Finset (Fin (2 * d)))).card + 1
    let I := referenceLatticeCarrierInteraction D 1 vHat
    let A := ((S.sort (· ≤ ·)).map
      (fun i => referenceLatticeCarrierSourceInsertion D (J i))).prod
    referenceLatticeCarrierReweightedSourceMoment D g vHat J S =
      (∑ r ∈ Finset.range B, ((r.factorial : ℂ)⁻¹ * g ^ r) *
        gaussianExpectation (referenceLatticeCarrierFullKernel D)
          (referenceLatticeCarrierFullKernelDet_ne_zero D) (I ^ r * A)) /
        referenceLatticeCarrierPartition D g vHat ∅ := by
  dsimp only
  unfold referenceLatticeCarrierReweightedSourceMoment grassmannExp finiteExp
  simp only [referenceLatticeCarrierInteraction_eq_smul D g vHat, smul_pow, smul_smul,
    Finset.sum_mul, ← gaussianExpectationLinearMap_apply, map_sum,
    smul_mul_assoc, map_smul, smul_eq_mul]

private theorem referenceLatticeCarrierPartition_empty_eq_expectation
    (D : ReferenceLatticeCarrierDatum) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ) :
    referenceLatticeCarrierPartition D g vHat ∅ =
      gaussianExpectation (referenceLatticeCarrierFullKernel D)
        (referenceLatticeCarrierFullKernelDet_ne_zero D)
        (grassmannExp (referenceLatticeCarrierInteraction D g vHat)
          (referenceLatticeCarrierInteraction_even_zeroScalar D g vHat).1
          (referenceLatticeCarrierInteraction_even_zeroScalar D g vHat).2) := by
  rw [referenceLatticeCarrierPartition_eq_insertedExponentials]
  simp only [grassmannExp_eq_nilpotent_exp, referenceLatticeCarrierSourceInsertion,
    Finset.sum_empty, IsNilpotent.exp_zero, mul_one]

theorem referenceLatticeCarrierReweightedSourceMoment_empty
    (D : ReferenceLatticeCarrierDatum) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ)
    {V : Type*} [LinearOrder V] (J : V → ReferenceDensityTorusSource)
    (hZ : referenceLatticeCarrierPartition D g vHat ∅ ≠ 0) :
    referenceLatticeCarrierReweightedSourceMoment D g vHat J ∅ = 1 := by
  unfold referenceLatticeCarrierReweightedSourceMoment
  simpa only [Finset.sort_empty, List.map_nil, List.prod_nil, mul_one,
    ← referenceLatticeCarrierPartition_empty_eq_expectation] using div_self hZ

/-- The mixed reference source coefficient in the logarithm of the normalized cutoff moments
is the ordered-partition sum of those actual Berezin moments. -/
theorem referenceLatticeCarrierReweightedSourceLog_eq_cumulant
    (D : ReferenceLatticeCarrierDatum) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ)
    {V : Type*} [Fintype V] [LinearOrder V] (J : V → ReferenceDensityTorusSource)
    (hZ : referenceLatticeCarrierPartition D g vHat ∅ ≠ 0) :
    letI : DecidableEq V := Classical.decEq V
    let M := referenceLatticeCarrierReweightedSourceMoment D g vHat J
    (firstSourceExternalLogMomentPolynomial M).coeff
      (firstSourceLabelDegree (Finset.univ : Finset V)) =
      ∑ r ∈ (Finset.range (Fintype.card V + 1)).erase 0,
        (((-1 : ℂ) ^ (r - 1)) / (r : ℂ)) •
          ∑ f : V → Fin r, if Function.Surjective f then
            (List.ofFn fun j => M (firstSourceLabelFibers f j)).prod else 0 := by
  classical
  dsimp only
  simpa only [smul_eq_mul] using firstSourceExternalLogMomentPolynomial_coefficient _
    (referenceLatticeCarrierReweightedSourceMoment_empty D g vHat J hZ)

/-- Wick expansion for an arbitrary ordered word of the actual retained density Fourier modes.
Each mode contributes one black and one white index. The determinant keeps the fermionic signs
and includes repeated indices (§5.7.3 [`sec:height-gaussianity`]). -/
theorem referenceLatticeCarrierDensityWord_wick
    (D : ReferenceLatticeCarrierDatum) (q : ℕ) (χ : Fin q → Bool)
    (p : Fin q → ℤ × ℤ) :
    let d := Fintype.card (ReferenceLatticeCarrierFieldMode D)
    let K := referenceLatticeCarrierFullKernel D
    let hK := referenceLatticeCarrierFullKernelDet_ne_zero D
    gaussianExpectation K hK
        (List.ofFn fun j => referenceLatticeCarrierDensityFourier D (χ j) (p j)).prod =
      ∑ a : Fin q → Fin d × Fin d,
        (∏ j, referenceLatticeCarrierDensityMatrix D (χ j) (p j) (a j).1 (a j).2) *
          (Matrix.of fun i j => K⁻¹ (a j).2 (a i).1).det := by
  dsimp only
  let d := Fintype.card (ReferenceLatticeCarrierFieldMode D)
  let K := referenceLatticeCarrierFullKernel D
  let hK := referenceLatticeCarrierFullKernelDet_ne_zero D
  let M (j : Fin q) := referenceLatticeCarrierDensityMatrix D (χ j) (p j)
  let F := (gaussianExpectationLinearMap K hK).compMultilinearMap
    (MultilinearMap.mkPiAlgebraFin ℂ q (Algebra d))
  have hF (z : Fin q → Algebra d) :
      F z = gaussianExpectation K hK (List.ofFn z).prod := by
    simp [F, gaussianExpectationLinearMap_apply]
  have hρ (j : Fin q) : referenceLatticeCarrierDensityFourier D (χ j) (p j) =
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
theorem referenceLatticeCarrierOccurrenceLog_eq_connectedWick
    (D : ReferenceLatticeCarrierDatum)
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + 0))
    (b w : Fin q → Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D)))
    (heven : ∀ v, Even (a.words v).length) :
    let K := referenceLatticeCarrierFullKernel D
    let e : Fin 0 → GeneratorSpace 0 := fun _ => 0
    let X := a.insertion (gaussianPhysicalSourceVectors b w e)
    let M := fun S : Finset V =>
      externalGaussianExpectation K (referenceLatticeCarrierFullKernelDet_ne_zero D)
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
  simp_rw [← externalCovarianceFunctional_eq _ (referenceLatticeCarrierFullKernelDet_ne_zero D)]
  rw [firstSourceGaussianExternalLog_coefficient]
  exact diracBerezinCumulant_wick_graph_sum a b w _ _ heven

/-! ### The general lattice -/

/-- The reweighted source moments of the reference model on `ℝ² / Bℤ²`. -/
@[expose] noncomputable def referenceLatticeTorusReweightedSourceMoment
    (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ)
    {V : Type*} [LinearOrder V] (J : V → ReferenceDensityTorusSource) (S : Finset V) : ℂ :=
  referenceLatticeCarrierReweightedSourceMoment (referenceLatticeDatum χ B hB N) g vHat J S

end TiltedIsing.Impl.RG
