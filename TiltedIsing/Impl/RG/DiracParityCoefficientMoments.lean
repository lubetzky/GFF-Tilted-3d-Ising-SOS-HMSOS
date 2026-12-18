-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityGraphMoments
public import TiltedIsing.Impl.RG.DiracParityFullQuartic
import Mathlib.Tactic

/-! # First moments of actual connected coefficients

Infrastructure for the paper. The connected Wick expansion and the
complete-word spanning theorem retain every integrated/external choice.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

theorem diracWeighted_summable_add {ι : Type*} (w : ι → ℝ) (hw : ∀ x, 0 ≤ w x)
    {f g : ι → ℂ} (hf : Summable (fun x => w x * ‖f x‖))
    (hg : Summable (fun x => w x * ‖g x‖)) :
    Summable (fun x => w x * ‖f x + g x‖) := by
  apply (hf.add hg).of_nonneg_of_le (fun x => mul_nonneg (hw x) (norm_nonneg _))
  intro x
  calc
    _ ≤ w x * (‖f x‖ + ‖g x‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw x)
    _ = _ := by ring

theorem diracWeighted_summable_cmul {ι : Type*} (w : ι → ℝ) {f : ι → ℂ}
    (hf : Summable (fun x => w x * ‖f x‖)) (c : ℂ) :
    Summable (fun x => w x * ‖c * f x‖) := by
  have h := hf.mul_left ‖c‖
  simpa only [norm_mul, mul_left_comm] using h

theorem diracReplicaLattice_firstMoment_summable
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (root v : V) (b w : Fin q → V) (χb χw : Fin q → Fin 2)
    (g : Fin 2 → ℤ × ℤ → ℂ)
    (hg : ∀ flavor, Summable (fun z => (1 + ‖z‖) * ‖g flavor z‖)) :
    Summable (fun x : DiracOccurrencePositions root => ‖x.val v‖ *
      ‖gaussianReplicaConnectedMoment b w (diracWickLatticeMatrix b w χb χw g x.val)‖) := by
  let term := fun (σ : Equiv.Perm (Fin q)) (x : DiracOccurrencePositions root) =>
    if (diracWickContractionGraph b w σ).reachableSetoid = ⊤ then
      gaussianMomentCoefficient (diracWickLatticeMatrix b w χb χw g x.val) σ else 0
  have hterm (σ : Equiv.Perm (Fin q)) : Summable (fun x => ‖x.val v‖ * ‖term σ x‖) := by
    by_cases hconn : (diracWickContractionGraph b w σ).reachableSetoid = ⊤
    · let G := diracWickConnectedIncidence root b w σ hconn
      let gs := fun (i : Fin q) (z : ℤ × ℤ) => if χb (σ i) = χw i then g (χb (σ i)) z else 0
      have hgs (i : Fin q) : Summable (fun z => (1 + ‖z‖) * ‖gs i z‖) := by
        dsimp [gs]
        split_ifs
        · exact hg _
        · simp
      have h := diracConnectedGraph_firstMoment_summable G v gs hgs
      have hh := diracWeighted_summable_cmul (fun x : DiracAnchoredPositions G => ‖x.val v‖)
        h ((Equiv.Perm.sign σ : ℤ) : ℂ)
      simpa only [term, if_pos hconn, gaussianMomentCoefficient, diracWickLatticeMatrix,
        gs, G, diracWickConnectedIncidence, DiracConnectedIncidence.increments,
        Function.comp_apply, DiracAnchoredPositions, DiracOccurrencePositions] using hh
    · simp only [term, if_neg hconn, norm_zero, mul_zero]
      exact summable_zero
  have hsum (S : Finset (Equiv.Perm (Fin q))) : Summable (fun x =>
      ‖x.val v‖ * ‖∑ σ ∈ S, term σ x‖) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert σ S hσ ih =>
      simpa only [Finset.sum_insert hσ] using diracWeighted_summable_add
        (fun x : DiracOccurrencePositions root => ‖x.val v‖) (fun _ => norm_nonneg _) (hterm σ) ih
  simpa only [diracReplicaConnectedMoment_wick_graph_sum, term] using hsum Finset.univ

/-- First moments of balanced actual separated words. -/
theorem diracConnectedFunctional_balanced_firstMoment
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {n d q t : ℕ}
    (root v : V) (owner : Fin n → V) (χ : Fin n → Fin 2)
    (g : Fin 2 → ℤ × ℤ → ℂ)
    (hg : ∀ flavor, Summable (fun z => (1 + ‖z‖) * ‖g flavor z‖))
    (b w : Fin q → Fin n) (e : Fin t → GeneratorSpace d) (s : Finset (Fin (2 * d))) :
    Summable (fun x : DiracOccurrencePositions root => ‖x.val v‖ *
      ‖(monomialBasis d).coord s (diracConnectedFunctional (diracSlotCovariance owner χ g x.val) owner
        (gaussianExternalWord b w e))‖) := by
  have h := diracReplicaLattice_firstMoment_summable root v (owner ∘ b) (owner ∘ w)
    (χ ∘ b) (χ ∘ w) g hg
  have hh := diracWeighted_summable_cmul (fun x : DiracOccurrencePositions root => ‖x.val v‖)
    h (pairNormalization q * (monomialBasis d).coord s (ExteriorAlgebra.ιMulti ℂ t e))
  convert hh using 1
  funext x
  rw [diracConnectedFunctional_balanced, map_smul, smul_eq_mul]
  have hm : (diracSlotCovariance owner χ g x.val).submatrix b w =
      diracWickLatticeMatrix (owner ∘ b) (owner ∘ w) (χ ∘ b) (χ ∘ w) g x.val := rfl
  rw [hm]
  congr 2
  ring

/-- First moments pass from pure separated words to the whole actual
joint exterior algebra, including all unbalanced integrated choices. -/
theorem diracConnectedFunctional_polynomial_firstMoment
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {n d : ℕ}
    (root v : V) (owner : Fin n → V) (χ : Fin n → Fin 2)
    (g : Fin 2 → ℤ × ℤ → ℂ)
    (hg : ∀ flavor, Summable (fun z => (1 + ‖z‖) * ‖g flavor z‖))
    (F : GaussianExternalAlgebra n d) (s : Finset (Fin (2 * d))) :
    Summable (fun x : DiracOccurrencePositions root => ‖x.val v‖ *
      ‖(monomialBasis d).coord s (diracConnectedFunctional (diracSlotCovariance owner χ g x.val) owner F)‖) := by
  have hF : F ∈ Submodule.span ℂ (gaussianExternalWordsOn (n := n) (d := d) Set.univ) := by
    rw [gaussianExternalWordsOn_univ_span]; trivial
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨r, a, t, b, w, e, _, _, rfl⟩ := hF
    by_cases hra : r = a
    · subst a
      exact diracConnectedFunctional_balanced_firstMoment root v owner χ g hg b w e s
    · simp only [diracConnectedFunctional_unbalanced _ _ _ _ _ hra, map_zero, norm_zero, mul_zero]
      exact summable_zero
  | zero => simp
  | add F G _ _ hF hG =>
    simpa only [map_add] using diracWeighted_summable_add
      (fun x : DiracOccurrencePositions root => ‖x.val v‖) (fun _ => norm_nonneg _) hF hG
  | smul c F _ hF =>
    simpa only [map_smul, smul_eq_mul] using diracWeighted_summable_cmul
      (fun x : DiracOccurrencePositions root => ‖x.val v‖) hF c

/-- Every coordinate of the actual full shifted quartic coefficient has
a summable first moment at each marked insertion vertex. -/
theorem diracFullQuarticCoefficient_firstMoment
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {n : ℕ}
    (root v : V) (E : (V × Fin 2) ≃ Fin n) (g : Fin 2 → ℤ × ℤ → ℂ)
    (hg : ∀ flavor, Summable (fun z => (1 + ‖z‖) * ‖g flavor z‖))
    (s : Finset (Fin (2 * n))) :
    Summable (fun x : DiracOccurrencePositions root => ‖x.val v‖ *
      ‖diracFullQuarticCoefficient E g s x.val‖) := by
  let owner := fun j : Fin n => (E.symm j).1
  let F := ((Finset.univ.sort (· ≤ ·)).map
    (fun v => diracShiftedQuartic (E (v, 0)) (E (v, 1)))).prod
  have h := diracConnectedFunctional_polynomial_firstMoment root v owner
    (fun j => (E.symm j).2) g hg F s
  have hr (C : Matrix (Fin n) (Fin n) ℂ) :
      gaussianCovarianceJointCumulant C (fun v => diracShiftedQuartic (E (v, 0)) (E (v, 1))) =
      diracConnectedFunctional C owner F := by
    have hr := gaussianCovarianceJointCumulant_eq_replica_of_supported C owner (fun _ : V => 4)
      (fun v => diracFullQuarticVectors (E (v, 0)) (E (v, 1)))
      (fun _ => ⟨2, rfl⟩) (diracFullQuartic_supported E)
    simp_rw [diracFullQuarticVectors_word] at hr
    simpa only [diracConnectedFunctional, LinearMap.sum_apply, LinearMap.smul_apply, F] using hr
  have hh := diracWeighted_summable_cmul (fun x : DiracOccurrencePositions root => ‖x.val v‖)
    h (Nat.factorial (Fintype.card V) : ℂ)⁻¹
  simpa only [diracFullQuarticCoefficient, hr] using hh

end TiltedIsing.Impl.RG
