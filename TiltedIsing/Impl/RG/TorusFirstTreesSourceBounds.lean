-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PropFermionInput
import Mathlib.Tactic

/-! # The separate free-source quadratic nodes on the torus -/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Lozenge.TorusPatterns

private theorem torusFreeSource_white_color {T : RGTorusShape} (e : RGTorusEdgeOrbit T) :
    (rgTorusEdgeWhiteEndpoint e).2 = false := by
  simp [rgTorusEdgeWhiteEndpoint, quotientNeighbor, e.1.2]

/-- At either endpoint a labelled edge orbit is determined by its orientation. The
argument keeps separate orientation labels even on tori with parallel edges. -/
theorem torusFirstTrees_freeSource_incident_card {T : RGTorusShape}
    (F : Finset (RGTorusEdgeOrbit T))
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) :
    (F.filter fun e => root ∈ rgTorusEdgeOrbitSupport e).card ≤ 3 := by
  have h := Finset.card_le_card_of_injOn
    (s := F.filter fun e => root ∈ rgTorusEdgeOrbitSupport e)
    (t := (Finset.univ : Finset (Fin 3))) Prod.snd (fun _ _ => Finset.mem_univ _)
    (by
      intro e he f hf horient
      have he' : root = e.1.val ∨ root = rgTorusEdgeWhiteEndpoint e := by
        simpa [rgTorusEdgeOrbitSupport] using (Finset.mem_filter.mp he).2
      have hf' : root = f.1.val ∨ root = rgTorusEdgeWhiteEndpoint f := by
        simpa [rgTorusEdgeOrbitSupport] using (Finset.mem_filter.mp hf).2
      apply Prod.ext _ horient
      apply Subtype.ext
      rcases he' with heB | heW <;> rcases hf' with hfB | hfW
      · exact heB.symm.trans hfB
      · have hcolor := congrArg Prod.snd (heB.symm.trans hfW)
        simp [e.1.2, torusFreeSource_white_color] at hcolor
      · have hcolor := congrArg Prod.snd (heW.symm.trans hfB)
        simp [f.1.2, torusFreeSource_white_color] at hcolor
      · apply (quotientNeighbor_involutive (rgPeriodLattice T.basis) e.2).injective
        simpa only [rgTorusEdgeWhiteEndpoint, horient] using heW.symm.trans hfW)
  simpa using h

/-- The actual quadratic free-source coefficients give an `O(ρ)` rooted sum and an
`O(ρ |F|)` coefficient mass. The size weight is inserted at each two-endpoint support
before applying a rooted-tree criterion (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_freeSource_weightedRootedAndMass_le
    {T : RGTorusShape} (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy : ∀ j, ‖y j‖ = 1)
    (F : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ)
    (ρ v : ℝ) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hA : ∀ e ∈ F, ‖A e‖ ≤ ρ) (hzero : ∀ e ∉ F, A e = 0)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) :
    (∑ e ∈ F, if root ∈ rgTorusEdgeOrbitSupport e then
      ‖rgBerezinEdgeCoefficient T w y e * (Complex.exp (A e) - 1)‖ *
        Real.exp (v * (rgTorusEdgeOrbitSupport e).card) else 0) ≤
      6 * Real.exp (2 * v) * ρ ∧
    rgBerezinFreeSourceVariationMass w y A ≤ 2 * ρ * F.card := by
  let m (e : RGTorusEdgeOrbit T) :=
    ‖rgBerezinEdgeCoefficient T w y e * (Complex.exp (A e) - 1)‖
  have hm (e : RGTorusEdgeOrbit T) (he : e ∈ F) : m e ≤ 2 * ρ :=
    rgFreeSourceEdgeBound (rgBerezinEdgeCoefficient T w y e) (A e) ρ
      (rgBerezinEdgeCoefficient_norm_le_one w y hy T e) (hA e he) hρ hρ₁
  have hsize (e : RGTorusEdgeOrbit T) : (rgTorusEdgeOrbitSupport e).card = 2 := by
    have hne : e.1.val ≠ rgTorusEdgeWhiteEndpoint e := by
      intro h
      have hcolor := congrArg Prod.snd h
      simp [e.1.2, torusFreeSource_white_color] at hcolor
    simp [rgTorusEdgeOrbitSupport, hne]
  constructor
  · change (∑ e ∈ F, if root ∈ rgTorusEdgeOrbitSupport e then
      m e * Real.exp (v * (rgTorusEdgeOrbitSupport e).card) else 0) ≤ _
    rw [← Finset.sum_filter]
    calc
      _ ≤ ∑ _ ∈ F.filter (fun e => root ∈ rgTorusEdgeOrbitSupport e),
          (2 * ρ) * Real.exp (2 * v) := by
        apply Finset.sum_le_sum
        intro e he
        rw [hsize e, Nat.cast_ofNat, mul_comm v 2]
        exact mul_le_mul_of_nonneg_right (hm e (Finset.mem_filter.mp he).1) (Real.exp_pos _).le
      _ = (F.filter fun e => root ∈ rgTorusEdgeOrbitSupport e).card *
          ((2 * ρ) * Real.exp (2 * v)) := by simp [nsmul_eq_mul]
      _ ≤ 3 * ((2 * ρ) * Real.exp (2 * v)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast torusFirstTrees_freeSource_incident_card F root
      _ = _ := by ring
  · change (∑ e ∈ rgBerezinEdges T, m e) ≤ _
    rw [show (∑ e ∈ rgBerezinEdges T, m e) = ∑ e ∈ F, m e by
      symm
      apply Finset.sum_subset
      · intro e he
        simp [rgBerezinEdges]
      · intro e _ he
        simp [m, hzero e he]]
    calc
      _ ≤ ∑ _ ∈ F, 2 * ρ := Finset.sum_le_sum hm
      _ = _ := by simp [nsmul_eq_mul, mul_comm]

end TiltedIsing.Impl.RG

end
