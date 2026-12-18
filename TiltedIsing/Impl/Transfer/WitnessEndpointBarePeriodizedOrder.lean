-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareVacuumReadout
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import Mathlib.Tactic

/-! # Grouping the physical shell with a common periodized bulk input -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The position after all the unmarked vertices can be moved across the
marked vertex since its input comes from the insertion. -/
private theorem barePeriodizedDegreeBlock_greatestOrdinary
    {T : RGTorusShape} {k d r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (f : Fin (r + 2) → ℕ) (root : Fin (r + 2))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s : ℝ) (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (v : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d) :
    witnessEndpointBareMixedDegreeBlock y rB rW out Y f root (root.succAbove (Fin.last r))
      τ g κ ρ s U 0 v =
        witnessEndpointBareMixedDegreeBlock y rB rW out Y f root (Fin.last (r + 1))
          τ g κ ρ s U 0 v := by
  let err := root.succAbove (Fin.last r)
  have hle (i : Fin (r + 2)) (hi : i ≠ root) : i ≤ err := by
    by_cases hroot : root = Fin.last (r + 1)
    · subst root
      simp only [err, Fin.succAbove_last_apply]
      have h := Fin.lt_last_iff_ne_last.mpr hi
      exact Fin.le_iff_val_le_val.mpr (by simpa using Nat.le_of_lt_succ h)
    · simp only [err, Fin.succAbove_ne_last_last hroot]
      exact Fin.le_last i
  have hslot (j i : Fin (r + 2)) (hi : i ≤ j) :
      (if i = j then U - 0 else if i.val < j.val then U else 0) = U := by
    by_cases h : i = j
    · simp only [h, ite_true, sub_zero]
    · have hij : i < j := lt_of_le_of_ne hi h
      rw [ite_eq_right h, ite_eq_left (show i.val < j.val from hij)]
  unfold witnessEndpointBareMixedDegreeBlock
  refine Finset.sum_congr rfl fun z _ => ?_
  apply congrArg (fun a : ℂ => a • _)
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = root
  · simp only [ite_eq_left hi]
  · simp only [ite_eq_right hi, hslot (root.succAbove (Fin.last r)) i (hle i hi),
      hslot (Fin.last (r + 1)) i (Fin.le_last i)]

set_option backward.isDefEq.respectTransparency false in
/-- The physical nonlinear bare shell with every ordinary vertex
periodized has the finite even-degree expansion of the actual marked
Grassmann polynomial, including its scalar piece (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_barePeriodizedGrouped_eq_filteredDegreeBlocks
    {T : RGTorusShape} {k d r : ℕ}
    (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (root : Fin (r + 2))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hU : WitnessGridChartBalanced U)
    (g : Fin 2 → ℝ × ℝ → ℂ)
    (field : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d) :
    witnessEndpointBareMixedGrouped y rB rW out Y root (root.succAbove (Fin.last r)) τ κ ρ s U 0 g field =
      ∑ l : Fin (2 * k), ∑ f : Fin (r + 1) → Fin (2 * d),
        let degrees : Fin (r + 2) → ℕ := root.insertNth (l.val - 1) (fun j => (f j).val)
        @ite (Algebra d) (0 < l.val ∧ (∀ i, Even (degrees i + 2))) (Classical.propDecidable _)
          (witnessEndpointBareMixedDegreeBlock y rB rW out Y degrees root (Fin.last (r + 1)) τ g κ ρ s U 0 field) 0 := by
  have hz : WitnessGridChartBalanced (0 : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)) :=
    fun _ _ _ _ => rfl
  rw [witnessEndpoint_bareMixedGrouped_eq_filteredDegreeBlocks y rB rW out Y root
    (root.succAbove (Fin.last r)) (Fin.succAbove_ne root _) τ κ ρ s hρ hs U 0 hU hz g field]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun f _ => ?_
  let degrees : Fin (r + 2) → ℕ := root.insertNth (l.val - 1) (fun j => (f j).val)
  exact congrArg (fun A : Algebra d => @ite _ (0 < l.val ∧ ∀ i, Even (degrees i + 2))
    (Classical.propDecidable _) A 0)
    (barePeriodizedDegreeBlock_greatestOrdinary y rB rW out Y degrees root τ g κ ρ s U field)

set_option backward.isDefEq.respectTransparency false in
private theorem bareMixedDegreeBlock_map
    {T : RGTorusShape} {k d r : ℕ}
    (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (f : Fin (r + 1) → ℕ) (root err : Fin (r + 1))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ) (κ ρ s : ℝ)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (v : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d)
    (R : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) :
    ExteriorAlgebra.map R (witnessEndpointBareMixedDegreeBlock y rB rW out Y f root err
      τ g κ ρ s X U v) =
    witnessEndpointBareMixedDegreeBlock y rB rW out Y f root err τ g κ ρ s X U (R ∘ v) := by
  unfold witnessEndpointBareMixedDegreeBlock
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  apply congrArg (fun A : Algebra d => (_ : ℂ) • A)
  simp only [finiteVolumeBBFWordPolynomial, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs
  · simp only [finiteVolumeBBFChoicePolynomial, map_smul, ExteriorAlgebra.map_apply_ιMulti]
    rfl
  · exact map_zero _

/-- The active field substitution acts on the physical degree block
without changing its scalar coefficient, so the nonconstant difference
can be evaluated before or after projection (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareMixedDegreeBlock_project_nonconstant
    {T : RGTorusShape} {k d r : ℕ}
    (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (f : Fin (r + 1) → ℕ) (root err : Fin (r + 1))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ) (κ ρ s : ℝ)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (v : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d)
    (R : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) :
    let A := witnessEndpointBareMixedDegreeBlock y rB rW out Y f root err τ g κ ρ s X U v
    let B := witnessEndpointBareMixedDegreeBlock y rB rW out Y f root err τ g κ ρ s X U (R ∘ v)
    ExteriorAlgebra.map R (A - grassmannScalarPart d A • 1) =
      B - grassmannScalarPart d B • 1 := by
  intro A B
  have h : ExteriorAlgebra.map R A = B :=
    bareMixedDegreeBlock_map y rB rW out Y f root err τ g κ ρ s X U v R
  rw [map_sub, map_smul, map_one, ← h, grassmannScalarPart_exteriorMap]

end TiltedIsing.Impl.Transfer
