-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareDegreeReindex
import TiltedIsing.Impl.Transfer.WitnessEndpointBareLiftedBBF
import Mathlib.Tactic

/-! # Degree blocks for the physical mixed bare BBF term -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The mixed bare-shell summand at a marked vertex and a distinct error
vertex, in the exact signed grouping of the physical derivative, reindexes
into absolute root rows and relative-chart inputs. The order still has
one discrepancy (X-U), and the matrix and the external fields remain
the ones of the original BBF polynomial (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareMixedBBF_eq_degreeSum_of_distinct
    {T : RGTorusShape} {k m d r : ℕ}
    (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (root err : Fin (r + 1)) (hne : err ≠ root)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hX : WitnessGridChartBalanced X) (hU : WitnessGridChartBalanced U)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (black : JetLeg × Q[torusFirstStepModePeriodLattice T] → Bool)
    (idx : JetLeg × Q[torusFirstStepModePeriodLattice T] → Fin m)
    (field : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d) :
    let Γ := torusFirstStepModePeriodLattice T
    let I := FiniteVolumeBBFSiteWordIndex Γ d ⊕ WitnessBareSiteWords k
    let word : I → List (JetLeg × Q[Γ]) :=
      Sum.elim finiteVolumeBBFSiteWord (witnessBareSiteWord out)
    let u (j : Fin r) := if root.succAbove j = err then X - U
      else if (root.succAbove j).val < err.val then X else U
    let input (j : Fin r) : I → ℂ :=
      Sum.elim (finiteVolumeBBFSiteWordCoefficient Γ τ (finiteVolumeJetChartDecode Γ κ ρ s (u j))
        (fun n => (Fintype.card Q[Γ] : ℂ) / ((n + 2).factorial : ℂ))) (fun _ => 0)
    let mark := witnessBareSiteCoefficient y rB rW out Y
    let rootCoefficient (z : List (JetLeg × Q[Γ])) :=
      ∑ v, if witnessBareSiteWord out v = z then mark v else 0
    let K := fun words : Fin (r + 1) → List (JetLeg × Q[Γ]) =>
      let lab := firstTreeInputSlotLabel words
      finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily words) (black ∘ lab)
        (idx ∘ lab) (idx ∘ lab) (field ∘ lab)
    (∑ v : Fin r → I, ∑ z ∈ Finset.univ.image (witnessBareSiteWord out),
      (rootCoefficient z * ∏ j, input j (v j)) • K (root.insertNth z (word ∘ v))) =
      ∑ l : Fin (2 * k), ∑ z : Fin (l.val + 1) → JetLeg × Q[Γ],
        rootCoefficient (List.ofFn z) •
        (∑ f : Fin r → Fin (2 * d), ∑ x : (j : Fin r) → Fin ((f j).val + 2) → JetLeg × Q[Γ],
          (∏ j, (((f j).val + 2).factorial : ℂ)⁻¹ *
            finiteVolumeBBFPhysicalInput Γ τ κ ρ s (u j) (f j).val
              (fun i => decide ((x j i).1.1.val % 2 = 0)) (fun i => (x j i).1)
              (fun i => (x j i).2)) • K (root.insertNth (List.ofFn z) (fun j => List.ofFn (x j)))) := by
  intro Γ I word u input mark rootCoefficient K
  have hr : 0 < r := by
    by_contra! h
    have hzero : r = 0 := by omega
    subst r
    have hroot := root.isLt
    have herr := err.isLt
    exact hne (Fin.ext (by omega))
  have hu (j : Fin r) : WitnessGridChartBalanced (u j) := by
    dsimp only [u]
    split_ifs
    · intro n a ha x
      rw [lp.coeFn_sub, Pi.sub_apply, hX n a ha x, hU n a ha x, sub_zero]
    · exact hX
    · exact hU
  have heven (v : I) : Even (word v).length := by
    cases v with
    | inl a =>
        change Even (finiteVolumeBBFSiteWord a).length
        unfold finiteVolumeBBFSiteWord
        split_ifs with h
        · simpa only [List.length_ofFn] using h
        · simp
    | inr a =>
        change Even (witnessBareSiteWord out a).length
        unfold witnessBareSiteWord
        split_ifs with h
        · simpa only [List.length_ofFn] using h
        · simp
  let F (v : Fin r → I) (z : List (JetLeg × Q[Γ])) :=
    (∏ j, input j (v j)) • K (root.insertNth z (word ∘ v))
  have hF (v : Fin r → I) : F v [] = 0 := by
    have hEven : ∀ i, Even ((@Fin.insertNth r (fun _ => List (JetLeg × Q[Γ])) root [] (word ∘ v) i).length) := by
      intro i
      induction i using root.succAboveCases
      · rw [Fin.insertNth_apply_same]; simp
      · simpa only [Fin.insertNth_apply_succAbove, Function.comp_apply] using heven (v _)
    have hk : K (root.insertNth [] (word ∘ v)) = 0 :=
      bareBBFWordPolynomial_eq_zero_of_empty hr C _ hEven black idx field root
        (Fin.insertNth_apply_same _ _ _)
    simp only [F, hk, smul_zero]
  change (∑ v : Fin r → I, ∑ z ∈ Finset.univ.image (witnessBareSiteWord out),
    (rootCoefficient z * ∏ j, input j (v j)) • K (root.insertNth z (word ∘ v))) = _
  have hroot (v : Fin r → I) :
      (∑ z ∈ Finset.univ.image (witnessBareSiteWord out), rootCoefficient z • F v z) =
        ∑ l : Fin (2 * k), ∑ z : Fin (l.val + 1) → JetLeg × Q[Γ],
          rootCoefficient (List.ofFn z) • F v (List.ofFn z) :=
    witnessEndpoint_bareGroupedRoot_eq_degreeSum y rB rW out Y (F v) (hF v)
  simp only [mul_smul]
  change (∑ v : Fin r → I, ∑ z ∈ Finset.univ.image (witnessBareSiteWord out),
    rootCoefficient z • F v z) = _
  simp_rw [hroot]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp only [← Finset.smul_sum]
  congr 1
  exact witnessEndpoint_bareOrdinarySlots_eq_degreeSum (d := d) τ κ ρ s hρ hs u hu
    (witnessBareSiteWord out) (fun words => K (root.insertNth (List.ofFn z) words))

end TiltedIsing.Impl.Transfer
