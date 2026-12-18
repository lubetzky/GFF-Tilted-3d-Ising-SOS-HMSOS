-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityWickGraphs
public import TiltedIsing.Impl.RG.DiracParityBulkGraphs
import Mathlib.Tactic

/-! # Berezin-to-bulk incidence linkage

The incidence carrier is built from the actual connected
Wick permutation, rather than postulated independently. The resulting
summability statement applies to an actual external Berezin coefficient.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- A selected connected Wick graph supplies the actual oriented incidence
carrier used by the bulk summation theorem. -/
@[expose] noncomputable def diracWickConnectedIncidence
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (root : V) (b w : Fin q → V) (σ : Equiv.Perm (Fin q))
    (hconn : (diracWickContractionGraph b w σ).reachableSetoid = ⊤) :
    DiracConnectedIncidence V q where
  root := root
  source := b ∘ σ
  target := w
  connected := by
    intro v
    let R := fun u v => ∃ i, b (σ i) = u ∧ w i = v
    let P := Relation.EqvGen.setoid R
    have hle : (diracWickContractionGraph b w σ).reachableSetoid ≤ P :=
      (diracWickContractionGraph_partition b w σ P).mpr
        (fun i => Relation.EqvGen.rel _ _ ⟨i, rfl, rfl⟩)
    rw [hconn] at hle
    exact hle (show (⊤ : Setoid V) root v from trivial)

/-- The actual independent-flavor lattice covariance between the listed
black and white occurrences. Labels may repeat, as in the source Wick rule.
-/
@[expose] noncomputable def diracWickLatticeMatrix
    {V : Type*} {q : ℕ} (b w : Fin q → V) (χb χw : Fin q → Fin 2)
    (g : Fin 2 → ℤ × ℤ → ℂ) (x : V → ℤ × ℤ) : Matrix (Fin q) (Fin q) ℂ :=
  fun i j => if χb i = χw j then g (χb i) (x (b i) - x (w j)) else 0

/-- Absolute summability of the connected replica determinant itself.
Every graph in its exact Wick expansion is a genuine connected incidence
carrier with the original propagator product. -/
theorem diracReplicaLattice_absolute_summability
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (root : V) (b w : Fin q → V) (χb χw : Fin q → Fin 2)
    (g : Fin 2 → ℤ × ℤ → ℂ) (hg : ∀ flavor, Summable (fun z => ‖g flavor z‖)) :
    Summable (fun x : {x : V → ℤ × ℤ // x root = 0} =>
      ‖gaussianReplicaConnectedMoment b w (diracWickLatticeMatrix b w χb χw g x.val)‖) := by
  let term := fun (σ : Equiv.Perm (Fin q)) (x : {x : V → ℤ × ℤ // x root = 0}) =>
    if (diracWickContractionGraph b w σ).reachableSetoid = ⊤ then
      gaussianMomentCoefficient (diracWickLatticeMatrix b w χb χw g x.val) σ else 0
  have hterm (σ : Equiv.Perm (Fin q)) : Summable (term σ) := by
    by_cases hconn : (diracWickContractionGraph b w σ).reachableSetoid = ⊤
    · let G := diracWickConnectedIncidence root b w σ hconn
      let gs := fun (i : Fin q) (z : ℤ × ℤ) =>
        if χb (σ i) = χw i then g (χb (σ i)) z else 0
      have hgs (i : Fin q) : Summable (fun z => ‖gs i z‖) := by
        dsimp [gs]
        split_ifs
        · exact hg _
        · simp
      have hh := (diracConnectedGraph_absolute_summability G gs hgs).of_norm.mul_left
        ((Equiv.Perm.sign σ : ℤ) : ℂ)
      change Summable (fun x : {x : V → ℤ × ℤ // x root = 0} =>
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, gs i (x.val (b (σ i)) - x.val (w i))) at hh
      simpa only [term, if_pos hconn, gaussianMomentCoefficient, diracWickLatticeMatrix, gs] using hh
    · simp only [term, if_neg hconn]
      exact summable_zero
  have hsum (S : Finset (Equiv.Perm (Fin q))) : Summable (fun x => ∑ σ ∈ S, term σ x) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert σ S hσ ih =>
      simpa only [Finset.sum_insert hσ] using (hterm σ).add ih
  have hh := (hsum Finset.univ).norm
  simpa only [diracReplicaConnectedMoment_wick_graph_sum, term] using hh

/-- The covariance of the source integrated occurrences on their whole
physical-label carrier. It is diagonal in chirality and uses the actual
spatial separation of the owners of those occurrences. -/
@[expose] noncomputable def diracOccurrenceLatticeCovariance
    {V : Type*} [Fintype V] [LinearOrder V] {q t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t)) (χ : Fin (q + q) → Fin 2)
    (g : Fin 2 → ℤ × ℤ → ℂ) (x : V → ℤ × ℤ) :
    Matrix (Fin (q + q)) (Fin (q + q)) ℂ :=
  fun i j => if χ i = χ j then
    g (χ i) (x (a.owner (Fin.castAdd t i)) - x (a.owner (Fin.castAdd t j))) else 0

/-- The actual external Berezin coefficient has an absolutely convergent
anchored spatial sum. Connectivity is derived by Möbius cancellation,
and the Gaussian block-factorization bridge is the source cumulant
identity. No graph summability premise is added to the source coefficient.
-/
theorem diracBerezinOccurrence_absolute_summability
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q d t : ℕ}
    (root : V) (a : GaussianOccurrenceFamily V (q + q + t))
    (χ : Fin (q + q) → Fin 2) (g : Fin 2 → ℤ × ℤ → ℂ)
    (hg : ∀ flavor, Summable (fun z => ‖g flavor z‖))
    (heven : ∀ i, Even (a.words i).length) (e : Fin t → GeneratorSpace d)
    (s : Finset (Fin (2 * d))) :
    Summable (fun x : {x : V → ℤ × ℤ // x root = 0} =>
      ‖(monomialBasis d).coord s (gaussianCovarianceJointCumulant
        (diracOccurrenceLatticeCovariance a χ g x.val) (a.insertion (gaussianSourceVectors e)))‖) := by
  let b := fun i : Fin q => a.owner (Fin.castAdd t (Fin.castAdd q i))
  let w := fun i : Fin q => a.owner (Fin.castAdd t (Fin.natAdd q i))
  let χb := fun i : Fin q => χ (Fin.castAdd q i)
  let χw := fun i : Fin q => χ (Fin.natAdd q i)
  let E := (monomialBasis d).coord s (ExteriorAlgebra.ιMulti ℂ t e)
  have hh := (diracReplicaLattice_absolute_summability root b w χb χw g hg).of_norm.mul_left
    (a.wickSign * E)
  convert hh.norm using 1
  funext x
  rw [a.source_cumulant e _ heven, map_smul, smul_eq_mul]
  congr 1
  change (a.wickSign * gaussianReplicaConnectedMoment b w
    ((diracOccurrenceLatticeCovariance a χ g x.val).submatrix (Fin.castAdd q) (Fin.natAdd q))) * E = _
  have hm : (diracOccurrenceLatticeCovariance a χ g x.val).submatrix
      (Fin.castAdd q) (Fin.natAdd q) = diracWickLatticeMatrix b w χb χw g x.val := rfl
  rw [hm]
  ring

end TiltedIsing.Impl.RG
