-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorExteriorTable
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SiteKinetic

/-! # Exterior assembly of one positive-depth torus preparation window -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

private theorem exteriorEvaluation_eq_degree {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (degrees : Finset ℕ) (K : QuotientWord T → ℂ) (d : ℕ)
    (hK : ∀ v : QuotientWord T, v.1 ≠ d → K v = 0) :
    quotientExteriorEvaluation G A degrees K =
      if d ∈ degrees then
        (d.factorial : ℂ)⁻¹ • ∑ u : Fin d → JetLeg × Q[T],
          K ⟨d, u⟩ • ExteriorAlgebra.ιMulti ℂ d (physicalT3SiteGenerator G A ∘ u)
      else 0 := by
  unfold quotientExteriorEvaluation
  have hzero (n : ℕ) (hn : n ≠ d) :
      (∑ u : Fin n → JetLeg × Q[T], ((n.factorial : ℂ)⁻¹ * K ⟨n, u⟩) •
        ExteriorAlgebra.ιMulti ℂ n (physicalT3SiteGenerator G A ∘ u)) = 0 := by
    simp [fun u : Fin n → JetLeg × Q[T] => hK ⟨n, u⟩ hn]
  by_cases hd : d ∈ degrees
  · rw [ite_eq_left hd, Finset.sum_eq_single_of_mem d hd (fun n _ hn => hzero n hn)]
    simp only [Finset.smul_sum, mul_smul]
  · rw [ite_eq_right hd]
    exact Finset.sum_eq_zero (fun n hn => hzero n (ne_of_mem_of_not_mem hn hd))

/-- The complete diagonal site assignments give the physical signed
kinetic insertion in the new field units. Only the source-free degree-two
sector contains this insertion. -/
theorem preparedDiagonalExterior_eq_physicalKinetic
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (k : ℕ) (hk : k ≠ 0) (degrees : Finset ℕ) (w : SourceWord) :
    quotientExteriorEvaluation G A degrees
      (preparedDiagonalSiteCoefficient G (preparedKineticDiagonal G A V k) w) =
      if 2 ∈ degrees ∧ w = [] then
        fieldMap G A V k (bilinearForm G.modes (kineticSubtraction G A V k))
      else 0 := by
  by_cases hw : w = []
  · subst w
    let D := preparedKineticDiagonal G A V k
    have hdeg (v : QuotientWord T) (hv : v.1 ≠ 2) :
        preparedDiagonalSiteCoefficient G D [] v = 0 := by
      have hne (j : Fin G.modes) (x : Fin 2 → Q[T]) :
          (⟨2, physicalT3KineticSiteWord G j j x⟩ : QuotientWord T) ≠ v :=
        fun h => hv (congrArg Sigma.fst h).symm
      simp [preparedDiagonalSiteCoefficient, hne]
    rw [exteriorEvaluation_eq_degree G A degrees _ 2 hdeg]
    simp only [and_true, eq_self]
    by_cases h2 : 2 ∈ degrees
    · simp only [ite_eq_left h2]
      let W (u : Fin 2 → JetLeg × Q[T]) :=
        ExteriorAlgebra.ιMulti ℂ 2 (physicalT3SiteGenerator G A ∘ u)
      let L := kineticSubtraction G A V k
      have hsite := physicalT3PreparationFieldMap_bilinear_eq_siteWordSum G A k
        (KernelChart.z (PhysicalT2BulkHistory.state A V k).1) L
      simp only [physicalT3PreparationFieldMap, ite_eq_right hk] at hsite
      change _ = fieldMap G A V k (bilinearForm G.modes L)
      rw [show fieldMap G A V k (bilinearForm G.modes L) = _ from hsite]
      let B := fun (u : Fin 2 → JetLeg × Q[T]) =>
        preparedDiagonalSiteCoefficient G D [] ⟨2, u⟩
      have hB :
          (∑ u, B u • W u) =
            ∑ j : Fin G.modes, ∑ x : Fin 2 → Q[T],
              preparedDiagonalSiteWeight G D j x • W (physicalT3KineticSiteWord G j j x) := by
        simp only [B, preparedDiagonalSiteCoefficient, ite_true, Finset.sum_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        let y := physicalT3KineticSiteWord G j j x
        rw [Finset.sum_eq_single y]
        · simp [y]
        · intro u _ hu
          rw [ite_eq_right (fun h => hu (Sigma.mk.inj_iff.mp h.symm).2.eq), zero_smul]
        · simp
      change (((2 : ℕ).factorial : ℂ)⁻¹) • (∑ u, B u • W u) = _
      rw [hB]
      simp only [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hz (l : Fin G.modes) (hl : l ≠ j) :
          L j l = 0 := by simp [L, kineticSubtraction, Matrix.diagonal_apply_ne _ (Ne.symm hl)]
      rw [Finset.sum_eq_single j (fun l _ hl => by simp only [hz l hl, mul_zero, zero_mul,
        zero_smul, Finset.sum_const_zero]) (by simp)]
      apply Finset.sum_congr rfl
      intro x _
      simp only [smul_smul, W]
      congr 1
      norm_num [preparedDiagonalSiteWeight, D, preparedKineticDiagonal, L, Nat.factorial_two,
        ← mul_assoc]
    · simp only [ite_eq_right h2]
  · rw [ite_eq_right (fun h => hw h.2)]
    simp only [quotientExteriorEvaluation, preparedDiagonalSiteCoefficient, ite_eq_right hw,
      mul_zero, zero_smul, Finset.sum_const_zero]

private theorem preparedVertexExterior_eq_receiving {T : RGTorusShape}
    (F : QuotientProductionCutoff T) (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (z : ℂ) (degrees : Finset ℕ)
    (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (K : SourceWord → QuotientWord T → ℂ) (w : SourceWord) :
    quotientExteriorEvaluation G A degrees (F.preparedCoefficient G A k z g K w) =
      if F.degree ∈ degrees then
        (F.degree.factorial : ℂ)⁻¹ •
          ∑ u ∈ F.outgoing, ∑ y ∈ F.receiving,
            (F.coefficient g K w u * ∏ i, physicalT3PreparedSiteSlot G A k z (u i) (y i)) •
              ExteriorAlgebra.ιMulti ℂ F.degree
                (physicalT3SiteGenerator G A ∘ physicalT3PreparedReceivingWord u y)
      else 0 := by
  have hdeg (v : QuotientWord T) (hv : v.1 ≠ F.degree) :
      F.preparedCoefficient G A k z g K w v = 0 := by
    have hne (u : Fin F.degree → JetLeg × Q[T]) (y : Fin F.degree → Q[T]) :
        (⟨F.degree, physicalT3PreparedReceivingWord u y⟩ : QuotientWord T) ≠ v :=
      fun h => hv (congrArg Sigma.fst h).symm
    simp [QuotientProductionCutoff.preparedCoefficient, QuotientProductionCutoff.receivingWeight, hne]
  rw [exteriorEvaluation_eq_degree G A degrees _ F.degree hdeg,
    F.preparedCoefficient_exterior_eq_receivingSum G A k z g K w]

/-- Assemble the physical receiving windows and the signed kinetic
insertion in the same exterior algebra. The sums retain each cutoff
datum's own internal, output and receiving selections. -/
theorem preparedQuotientStepExterior_eq_windowSum
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (R : ℕ → QuotientShellCutoff T) (seed : SourceWord → QuotientWord T → ℂ)
    (k : ℕ) (degrees : Finset ℕ) (w : SourceWord) :
    let z := KernelChart.z (PhysicalT2BulkHistory.state A V (k+1)).1
    let g := quotientShellPairing G A V k
    let K := preparedQuotientCoefficient G A V R seed k
    quotientExteriorEvaluation G A degrees
      (preparedQuotientCoefficient G A V R seed (k+1) w) =
      (∑ F ∈ (R k).productions, if F.degree ∈ degrees then
        (F.degree.factorial : ℂ)⁻¹ •
          ∑ u ∈ F.outgoing, ∑ y ∈ F.receiving,
            (F.coefficient g K w u * ∏ i, physicalT3PreparedSiteSlot G A (k+1) z (u i) (y i)) •
              ExteriorAlgebra.ιMulti ℂ F.degree
                (physicalT3SiteGenerator G A ∘ physicalT3PreparedReceivingWord u y)
        else 0) +
      (if 2 ∈ degrees ∧ w = [] then
        fieldMap G A V (k+1) (bilinearForm G.modes (kineticSubtraction G A V (k+1)))
      else 0) := by
  intro z g K
  let b (F : QuotientProductionCutoff T) := F.preparedCoefficient G A (k+1) z g K w
  let d := preparedDiagonalSiteCoefficient G (preparedKineticDiagonal G A V (k+1)) w
  let eval := quotientExteriorEvaluation G A degrees
  have hAdd : eval (fun v => (∑ F ∈ (R k).productions, b F v) + d v) =
      (∑ F ∈ (R k).productions, eval (b F)) + eval d := by
    simp only [eval, quotientExteriorEvaluation, mul_add, add_smul, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_smul]
    exact congrArg (· + eval d) ((Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)).trans
      Finset.sum_comm)
  change eval (fun v => (∑ F ∈ (R k).productions, b F v) + d v) = _
  rw [hAdd]
  simp only [eval, b, d, preparedVertexExterior_eq_receiving,
    preparedDiagonalExterior_eq_physicalKinetic G A V (k+1) (Nat.succ_ne_zero k) degrees w]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

