-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesSourceSaturation
public import TiltedIsing.Impl.RG.TorusFirstTreesBulkSpatialTails
import Mathlib.Tactic

/-! # The marked Taylor norm of a single physical connected tuple -/

public section
open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The source-marked absolute Taylor mass is paid by the saturated
full-footprint mass. The root can belong to an input source or to the
external monomial. All occurrences of a repeated source edge keep
their factorials in the grouped absolute mass (eq. (5.10) [`eq:source-marked-norm`]; the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_markedTaylorTuple_le_saturated
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {r d : ℕ}
    (p : Fin r → TorusFirstTreesInput T F)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (root : QuotientHexVertex (rgPeriodLattice T.basis))
    (normCoeff : Finset (Fin (2*d)) → ℝ) (hcoeff : ∀ U, 0 ≤ normCoeff U)
    (s ρ : ℝ) (hs : 0 ≤ s) (hρ : 0 ≤ ρ) :
    let Γ := rgPeriodLattice T.basis
    let sites := Finset.univ.biUnion (fun i => torusFirstTreesInputSupport (p i))
    let sat := ∏ i, ‖torusFirstTreesInputSourceFactor (fun _ => (ρ : ℂ)) (p i)‖
    let full (U : Finset (Fin (2*d))) := ENNReal.ofReal (normCoeff U *
      Real.exp (2*s*torusFirstTreesQuotientTreeLength Γ Prod.fst (sites ∪ U.image out)))
    (∑' m : RGTorusEdgeOrbit T →₀ ℕ, ∑ U : Finset (Fin (2*d)),
      let footprint := rgTorusEdgeFamilySupport m.support ∪ U.image out
      if root ∈ footprint then ENNReal.ofReal (torusFirstTreesSourceCoefficient p m *
        ρ^(m.sum (fun _ k => k)) * normCoeff U *
          Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst footprint)) else 0) ≤
      ENNReal.ofReal sat *
        ((if root ∈ sites then ∑ U, full U else 0) +
          ∑ U, if out.symm root ∈ U then full U else 0) := by
  intro Γ sites sat full
  let mass (m : RGTorusEdgeOrbit T →₀ ℕ) :=
    torusFirstTreesSourceCoefficient p m * ρ^(m.sum (fun _ k => k))
  let charge (U : Finset (Fin (2*d))) :=
    (if root ∈ sites then full U else 0) + (if out.symm root ∈ U then full U else 0)
  have hmass m : 0 ≤ mass m :=
    mul_nonneg (torusFirstTrees_sourceCoefficient_nonneg p m) (pow_nonneg hρ _)
  have hsat : (∑' m, ENNReal.ofReal (mass m)) = ENNReal.ofReal sat := by
    have h := torusFirstTrees_sourceCoefficient_sat_hasSum p ρ hρ
    rw [← ENNReal.ofReal_tsum_of_nonneg hmass h.summable]
    exact congrArg ENNReal.ofReal h.tsum_eq
  calc
    _ ≤ ∑' m, ENNReal.ofReal (mass m) * ∑ U, charge U := by
      apply ENNReal.tsum_le_tsum
      intro m
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro U _
      let S := rgTorusEdgeFamilySupport m.support ∪ U.image out
      change (if root ∈ S then ENNReal.ofReal (mass m * normCoeff U *
        Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst S)) else 0) ≤ _
      by_cases hz : torusFirstTreesSourceCoefficient p m = 0
      · simp [mass, hz]
      by_cases hr : root ∈ S
      · have hsites : rgTorusEdgeFamilySupport m.support ⊆ sites := by
          intro x hx
          obtain ⟨i, hi⟩ := torusFirstTrees_regroupedSource_marks_on_input p m hz x hx
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
        have hS : S ⊆ sites ∪ U.image out := Finset.union_subset_union hsites (by rfl)
        have hlen := torusFirstTrees_quotientTreeLength_subset_le_twice Γ Prod.fst S
          (sites ∪ U.image out) ⟨root, hr⟩ hS
        simp only [hr, ite_true, mul_assoc]
        rw [ENNReal.ofReal_mul (hmass m)]
        apply mul_le_mul_of_nonneg_left _ bot_le
        calc
          _ ≤ full U := by
            apply ENNReal.ofReal_le_ofReal
            apply mul_le_mul_of_nonneg_left _ (hcoeff U)
            apply Real.exp_le_exp.mpr
            nlinarith [mul_le_mul_of_nonneg_left hlen hs]
          _ ≤ charge U := by
            rcases Finset.mem_union.mp hr with hm | ho
            · have hx : root ∈ sites := hsites hm
              exact le_add_of_nonneg_right (a := full U) (b := if out.symm root ∈ U then full U else 0) bot_le
                |>.trans_eq (by simp [charge, hx])
            · have hx : out.symm root ∈ U := by
                obtain ⟨j,hj,he⟩ := Finset.mem_image.mp ho
                simpa only [← he, Equiv.symm_apply_apply] using hj
              exact le_add_of_nonneg_left (a := full U) (b := if root ∈ sites then full U else 0) bot_le
                |>.trans_eq (by simp [charge, hx])
      · simp [hr]
    _ = _ := by
      rw [ENNReal.tsum_mul_right, hsat]
      congr 1
      simp only [charge, Finset.sum_add_distrib]
      split_ifs <;> simp_all

end TiltedIsing.Impl.RG
