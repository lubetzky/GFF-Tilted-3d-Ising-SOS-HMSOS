-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointLiftedShellRows
public import TiltedIsing.Impl.Transfer.WitnessEndpointAnchoredShellSum
import TiltedIsing.Impl.Transfer.WitnessEndpointMarkedRow
import Mathlib.Tactic

/-! # Absolute shell rows and their mass at the marked pivot -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem impulseRow_weighted_hasSum {I X : Type*} [Fintype I]
    (atom : I → X) (amplitude : I → ℂ) (weight : X → ℝ) (hw : ∀ x, 0 ≤ weight x) :
    let row (x : X) := ∑ i, if x = atom i then amplitude i else 0
    Summable (fun x => weight x * ‖row x‖) ∧
      (∑' x, weight x * ‖row x‖) ≤ ∑ i, weight (atom i) * ‖amplitude i‖ := by
  intro row
  let mass (i : I) (x : X) := if x = atom i then weight (atom i) * ‖amplitude i‖ else 0
  have hs (i : I) : HasSum (mass i) (weight (atom i) * ‖amplitude i‖) := hasSum_ite_eq _ _
  have hsum := hasSum_sum (s := Finset.univ) (fun i _ => hs i)
  have hle (x : X) : weight x * ‖row x‖ ≤ ∑ i, mass i x := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw x)).trans_eq ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : x = atom i <;> simp [mass, h]
  have h := hsum.summable.of_nonneg_of_le (fun x => mul_nonneg (hw x) (norm_nonneg _)) hle
  exact ⟨h, (h.tsum_le_tsum hle hsum.summable).trans_eq hsum.tsum_eq⟩

/-- The marked vertex row at fixed degree on the physical shell lattice.
Each index describes a support, an ordering of its slots and a flavour
assignment. The ordering sign is included when the row is constructed.
Summing over lifts recovers its quotient coefficient. The lifted diameter
and absolute pivot charge can be summed inside the same row, even when
several atoms coincide (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_shellRow_of_orderedAtoms {I : Type*} [Fintype I]
    {m : ℕ} (Γ : AddSubgroup (ℤ × ℤ)) (p : Fin 2 → ℝ × ℝ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ z, ‖θ z‖ = 1)
    (label : I → Fin m → JetLeg) (base lift : I → Fin m → ℤ × ℤ)
    (amp coeff : I → ℂ)
    (hcoeff : ∀ i, (∏ j, witnessEndpointFlavourPhase p θ (label i j) (lift i j - base i j)) *
      amp i = coeff i)
    (pin : Fin m) (anchor : ℤ × ℤ) (κ ℓ s : ℝ) :
    let X := Fin m → JetLeg × (ℤ × ℤ)
    let project (v : X) := fun j => ((v j).1, ((v j).2 : Q[Γ]))
    let atom (i : I) : X := fun j => (label i j, lift i j)
    let phase (i : I) (v : X) :=
      ∏ j, witnessEndpointFlavourPhase p θ (label i j) ((v j).2 - base i j)
    let row (v : X) := ∑ i, phase i v * @ite ℂ (v = atom i) (Classical.propDecidable _) (amp i) 0
    let weight (v : X) := (s ^ 2)⁻¹ *
      (jetPositionWeight (κ + ℓ) s (fun j => (v j).2 - (v pin).2) *
        jetKernelOneStepLineWeight κ s (anchor - (v pin).2))
    (∀ z, HasSum (fun v : {v : X // project v = z} => row v.val)
        (∑ i, if project (atom i) = z then coeff i else 0) ∧
      Summable (fun v : {v : X // project v = z} => ‖row v.val‖)) ∧
    Summable (fun v => weight v * ‖row v‖) ∧
    (∑' v, weight v * ‖row v‖) ≤ ∑ i, weight (atom i) * ‖amp i‖ := by
  intro X project atom phase row weight
  have hphase (i : I) : phase i (atom i) * amp i = coeff i := hcoeff i
  refine ⟨fun z => ?_, ?_⟩
  · have h := witnessEndpoint_markedRow_hasSum project atom amp phase z
    simp only [hphase] at h
    exact ⟨h.1, h.2.1⟩
  · have hrow (v : X) : row v = ∑ i, @ite ℂ (v = atom i) (Classical.propDecidable _) (coeff i) 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : v = atom i <;> simp [h, hphase]
    have hw (v : X) : 0 ≤ weight v := by
      unfold weight jetPositionWeight jetKernelOneStepLineWeight
      positivity
    have hnorm (i : I) : ‖coeff i‖ = ‖amp i‖ := by
      rw [← hphase, norm_mul, show ‖phase i (atom i)‖ = 1 by
        simp [phase, norm_prod, witnessEndpointFlavourPhase_norm p θ hθ], one_mul]
    simpa only [hrow, hnorm] using impulseRow_weighted_hasSum atom coeff weight hw

/-- Reindex the absolute marked row by its pivot displacement from the
anchor. The two successive masses are the marked part of the hypothesis
of `witnessEndpoint_anchoredLift_defect_sum_le` (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_shellRow_pivotMass {m : ℕ}
    (row : (Fin m → JetLeg × (ℤ × ℤ)) → ℂ) (pin : Fin m)
    (anchor : ℤ × ℤ) (κ ℓ s : ℝ) :
    let X := Fin m → JetLeg × (ℤ × ℤ)
    let Y := {y : X // (y pin).2 = 0}
    let T (v : ℤ × ℤ) (y : Y) :=
      (s ^ 2)⁻¹ * jetPositionWeight (κ + ℓ) s (fun j => (y.val j).2) *
        (jetKernelOneStepLineWeight κ s (-v) *
          ‖row (fun j => ((y.val j).1, (y.val j).2 + (anchor + v)))‖)
    let M (z : X) := (s ^ 2)⁻¹ *
      (jetPositionWeight (κ + ℓ) s (fun j => (z j).2 - (z pin).2) *
        jetKernelOneStepLineWeight κ s (anchor - (z pin).2)) * ‖row z‖
    Summable M →
      (∀ v, Summable (T v)) ∧ Summable (fun v => ∑' y, T v y) ∧
        (∑' v, ∑' y, T v y) = ∑' z, M z := by
  intro X Y T M hM
  let E : (ℤ × ℤ) × Y ≃ X :=
    { toFun := fun p j => ((p.2.val j).1, (p.2.val j).2 + (anchor + p.1))
      invFun := fun z => ((z pin).2 - anchor, ⟨fun j => ((z j).1, (z j).2 - (z pin).2), sub_self _⟩)
      left_inv := by
        intro ⟨v,y⟩
        simp only [y.property, zero_add]
        refine Prod.ext (by abel) (Subtype.ext ?_)
        funext j
        exact Prod.ext rfl (by abel)
      right_inv := by
        intro z
        funext j
        refine Prod.ext rfl ?_
        change (z j).2 - (z pin).2 + (anchor + ((z pin).2 - anchor)) = (z j).2
        rw [add_comm anchor, sub_add_cancel, sub_add_cancel] }
  have hEq (p : (ℤ × ℤ) × Y) : M (E p) = T p.1 p.2 := by
    have hp : (E p pin).2 = anchor + p.1 := by simp [E, p.2.property]
    have hs (j : Fin m) : (E p j).2 - (E p pin).2 = (p.2.val j).2 := by
      rw [hp]
      exact add_sub_cancel_right _ _
    have hline : anchor - (E p pin).2 = -p.1 := by rw [hp]; abel
    simp only [M, T, hs, hline, mul_assoc]
    rfl
  have hsum := E.summable_iff.mpr hM
  change Summable (fun p => M (E p)) at hsum
  simp only [hEq] at hsum
  have hpos : 0 ≤ (fun p : (ℤ × ℤ) × Y => T p.1 p.2) := by
    intro p
    unfold T jetPositionWeight jetKernelOneStepLineWeight
    positivity
  obtain ⟨hi, ho⟩ := (summable_prod_of_nonneg hpos).mp hsum
  refine ⟨hi, ho, hsum.tsum_prod.symm.trans ?_⟩
  simpa only [hEq] using E.tsum_eq M

end TiltedIsing.Impl.Transfer
