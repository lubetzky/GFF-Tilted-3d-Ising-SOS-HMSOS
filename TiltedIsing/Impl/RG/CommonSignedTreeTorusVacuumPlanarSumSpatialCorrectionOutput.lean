-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionOrder
import Mathlib.Tactic

/-! # The retained exterior polynomial at the original output degree -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

private theorem vacuumPlanarSpatial_rawPolynomial_degreeSum
    {m : ℕ} (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V) (U : Raw) :
    vacuumPlanarSpatial_rawPolynomial V cut ix U =
      ∑ n : ↥((Finset.range (cut+1)).filter (fun n => 2 ≤ n ∧ Even n)),
        (n.val.factorial : ℂ)⁻¹ •
          ∑ α : Fin n.val → JetLeg, ∑ x : Fin n.val → V,
            U n.val α (Subtype.val ∘ x) •
              ExteriorAlgebra.ιMulti ℂ n.val
                (fun j => vacuumPlanarSpatial_jetGenerator ix (α j,x j)) := by
  classical
  unfold vacuumPlanarSpatial_rawPolynomial VacuumPlanarSpatialJetWord
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro n _
  let L := Equiv.arrowProdEquivProdArrow (Fin n.val) (fun _ => JetLeg) (fun _ => ↥V)
  rw [← L.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Finset.smul_sum, smul_smul, List.map_ofFn, ExteriorAlgebra.ιMulti_apply]
  rfl

/-- A row supported at its own positive even output degree contributes
exactly its factorial-normalized exterior polynomial. Beyond the field
cutoff, a retained word has a repeated section label and vanishes. -/
theorem vacuumPlanarSpatial_rawPolynomial_eq_singleDegree
    {m : ℕ} (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V)
    (hcut : Fintype.card (JetLeg × V) ≤ cut)
    (U : Raw) (n : ℕ) (hn : 2 ≤ n) (he : Even n)
    (hU : ∀ k (α : Fin k → JetLeg) (x : Fin k → Pt), k ≠ n → U k α x = 0) :
    vacuumPlanarSpatial_rawPolynomial V cut ix U =
      (n.factorial : ℂ)⁻¹ •
        ∑ α : Fin n → JetLeg, ∑ x : Fin n → V,
          U n α (Subtype.val ∘ x) •
            ExteriorAlgebra.ιMulti ℂ n (fun j => vacuumPlanarSpatial_jetGenerator ix (α j,x j)) := by
  classical
  rw [vacuumPlanarSpatial_rawPolynomial_degreeSum]
  let D := ↥((Finset.range (cut+1)).filter (fun n => 2 ≤ n ∧ Even n))
  let P (k : ℕ) :=
    (k.factorial : ℂ)⁻¹ • ∑ α : Fin k → JetLeg, ∑ x : Fin k → V,
      U k α (Subtype.val ∘ x) •
        ExteriorAlgebra.ιMulti ℂ k (fun j => vacuumPlanarSpatial_jetGenerator ix (α j,x j))
  have hz (k : ℕ) (hk : k ≠ n) : P k = 0 := by
    simp only [P, hU k _ _ hk, zero_smul, Finset.sum_const_zero, smul_zero]
  change (∑ k : D, P k.val) = P n
  by_cases hncut : n ≤ cut
  · let j : D := ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hncut),hn,he⟩⟩
    rw [Finset.sum_eq_single j]
    · intro k _ hk
      exact hz k.val (fun h => hk (Subtype.ext h))
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  · have hncard : Fintype.card (JetLeg × V) < n := lt_of_le_of_lt hcut (lt_of_not_ge hncut)
    have hW (α : Fin n → JetLeg) (x : Fin n → V) :
        ExteriorAlgebra.ιMulti ℂ n (fun j => vacuumPlanarSpatial_jetGenerator ix (α j,x j)) = 0 := by
      apply ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
      intro h
      let f (j : Fin n) : JetLeg × V := (α j,x j)
      have hinj : Function.Injective f := fun i j hij =>
        h (congrArg (vacuumPlanarSpatial_jetGenerator ix) hij)
      have hc := Fintype.card_le_of_injective f hinj
      rw [Fintype.card_fin] at hc
      exact (not_lt_of_ge hc) hncard
    have hP : P n = 0 := by
      simp only [P, hW, smul_zero, Finset.sum_const_zero]
    rw [hP]
    apply Finset.sum_eq_zero
    intro k _
    have hk : k.val ≤ cut := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp k.property).1)
    exact hz k.val (fun h => hncut (h ▸ hk))

end TiltedIsing.Impl.RG.Packet3

