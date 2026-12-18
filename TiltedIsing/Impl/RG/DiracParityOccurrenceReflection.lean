-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityOccurrenceLimit
import Mathlib.Tactic

/-! # Reflection of the actual bulk Berezin kernel

The kernel being reflected is the spatial sum of actual
Berezin cumulant coordinates, not an independently postulated graph sum.
Quartic vertex lengths imply the external parity by occurrence counting.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Negating every covariance entry multiplies a connected balanced
`q`-pair Gaussian coefficient by `(-1)^q`. -/
theorem diracReplicaConnectedMoment_neg {V : Type*} [Fintype V] [LinearOrder V]
    {q : ℕ} (b w : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ) :
    gaussianReplicaConnectedMoment b w (-C) = (-1 : ℂ) ^ q * gaussianReplicaConnectedMoment b w C := by
  have he (P : Setoid V) : gaussianReplicaMatrix P b w (-C) = -gaussianReplicaMatrix P b w C := by
    ext i j
    simp only [gaussianReplicaMatrix, Matrix.neg_apply]
    split_ifs <;> simp
  simp only [gaussianReplicaConnectedMoment, he, Matrix.det_neg, Fintype.card_fin,
    Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P hP
  ring

/-- Actual quartic occurrence families satisfy the source half-edge count;
there is no independent graph-count assumption. -/
theorem diracQuarticOccurrence_count
    {V : Type*} [Fintype V] [LinearOrder V] {q m : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + 2 * m))
    (hfour : ∀ v, (a.words v).length = 4) :
    2 * q + 2 * m = 4 * Fintype.card V := by
  have hlen := a.partition.length_eq
  simp only [List.length_flatten, List.map_map, Function.comp_def, List.length_finRange] at hlen
  simp_rw [hfour] at hlen
  simp at hlen
  omega

/-- Reflection of actual rooted vertex positions. -/
@[expose] def diracOccurrenceReflection {V : Type*} (root : V) :
    DiracOccurrencePositions root ≃ DiracOccurrencePositions root where
  toFun x := ⟨-x.val, by simp [x.property]⟩
  invFun x := ⟨-x.val, by simp [x.property]⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp

/-- The actual chirality-diagonal covariance is odd under simultaneous
reflection of its source positions, by actual propagator oddness. -/
theorem diracOccurrenceLatticeCovariance_reflection
    {V : Type*} [Fintype V] [LinearOrder V] {q t : ℕ}
    (root : V) (a : GaussianOccurrenceFamily V (q + q + t))
    (χ : Fin (q + q) → Fin 2) (g : Fin 2 → ℤ × ℤ → ℂ)
    (hodd : ∀ flavor z, g flavor (-z) = -g flavor z) (x : DiracOccurrencePositions root) :
    diracOccurrenceLatticeCovariance a χ g (diracOccurrenceReflection root x).val =
      -diracOccurrenceLatticeCovariance a χ g x.val := by
  ext i j
  simp only [diracOccurrenceLatticeCovariance, diracOccurrenceReflection, Equiv.coe_fn_mk,
    Pi.neg_apply, Matrix.neg_apply]
  split_ifs
  · change g (χ i) (-x.val (a.owner (Fin.castAdd t i)) - -x.val (a.owner (Fin.castAdd t j))) =
      -g (χ i) (x.val (a.owner (Fin.castAdd t i)) - x.val (a.owner (Fin.castAdd t j)))
    rw [show -x.val (a.owner (Fin.castAdd t i)) - -x.val (a.owner (Fin.castAdd t j)) =
      -(x.val (a.owner (Fin.castAdd t i)) - x.val (a.owner (Fin.castAdd t j))) by abel, hodd]
  · simp

/-- Ordered external coordinates of actual quartic Berezin cumulants have
the source reflection parity, with positions constrained by the actual
external occurrence owners. -/
theorem diracOccurrenceCoefficient_reflection
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q d m : ℕ}
    (root : V) (a : GaussianOccurrenceFamily V (q + q + 2 * m))
    (hfour : ∀ v, (a.words v).length = 4)
    (χ : Fin (q + q) → Fin 2) (g : Fin 2 → ℤ × ℤ → ℂ)
    (hodd : ∀ flavor z, g flavor (-z) = -g flavor z)
    (e : Fin (2 * m) → GeneratorSpace d) (s : Finset (Fin (2 * d)))
    (u : Fin (2 * m) → ℤ × ℤ) (x : DiracOccurrencePositions root) :
    diracOccurrenceCoefficient root a χ g e s (-u) (diracOccurrenceReflection root x) =
      (-1 : ℂ) ^ m * diracOccurrenceCoefficient root a χ g e s u x := by
  have heven (v : V) : Even (a.words v).length := by rw [hfour v]; exact ⟨2, rfl⟩
  have hc := diracOccurrenceLatticeCovariance_reflection root a χ g hodd x
  have hpar := diracQuarticGraph_edge_parity q m (Fintype.card V) (diracQuarticOccurrence_count a hfour)
  have hcsub : (diracOccurrenceLatticeCovariance a χ g (diracOccurrenceReflection root x).val).submatrix
      (Fin.castAdd q) (Fin.natAdd q) =
      -((diracOccurrenceLatticeCovariance a χ g x.val).submatrix (Fin.castAdd q) (Fin.natAdd q)) := by
    rw [hc]
    rfl
  have hcoordinate : (monomialBasis d).coord s (gaussianCovarianceJointCumulant
      (diracOccurrenceLatticeCovariance a χ g (diracOccurrenceReflection root x).val)
        (a.insertion (gaussianSourceVectors e))) =
      (-1 : ℂ) ^ m * (monomialBasis d).coord s (gaussianCovarianceJointCumulant
        (diracOccurrenceLatticeCovariance a χ g x.val) (a.insertion (gaussianSourceVectors e))) := by
    rw [a.source_cumulant e _ heven, a.source_cumulant e _ heven,
      hcsub, diracReplicaConnectedMoment_neg, hpar]
    simp only [map_smul, smul_eq_mul]
    ring
  unfold diracOccurrenceCoefficient
  rw [hcoordinate]
  have hind : (∀ i, (diracOccurrenceReflection root x).val
      (a.owner (Fin.natAdd (q + q) i)) = (-u) i) ↔
      (∀ i, x.val (a.owner (Fin.natAdd (q + q) i)) = u i) := by
    change (∀ i, -x.val (a.owner (Fin.natAdd (q + q) i)) = -u i) ↔ _
    simp only [neg_inj]
  simp only [hind]
  split_ifs <;> ring

/-- Actual bulk source coefficients inherit reflection parity after the
absolutely convergent spatial limit. -/
theorem diracOccurrenceBulkCoefficient_reflection
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q d m : ℕ}
    (root : V) (a : GaussianOccurrenceFamily V (q + q + 2 * m))
    (hfour : ∀ v, (a.words v).length = 4)
    (χ : Fin (q + q) → Fin 2) (g : Fin 2 → ℤ × ℤ → ℂ)
    (hodd : ∀ flavor z, g flavor (-z) = -g flavor z)
    (e : Fin (2 * m) → GeneratorSpace d) (s : Finset (Fin (2 * d)))
    (u : Fin (2 * m) → ℤ × ℤ) :
    diracOccurrenceBulkCoefficient root a χ g e s (-u) =
      (-1 : ℂ) ^ m * diracOccurrenceBulkCoefficient root a χ g e s u := by
  unfold diracOccurrenceBulkCoefficient
  rw [← (diracOccurrenceReflection root).tsum_eq
    (diracOccurrenceCoefficient root a χ g e s (-u))]
  simp_rw [diracOccurrenceCoefficient_reflection root a hfour χ g hodd e s u]
  exact tsum_mul_left

end TiltedIsing.Impl.RG
