-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBareEndpoint
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientParity
import Mathlib.Tactic

/-! # The uncontracted source endpoint -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
private theorem orderedAllRetained_eq_emptyBand
    {r q f : ℕ} (hf : f = 4*r+2*q) (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    referenceUV_torusOrderedCoefficient (r := r) L hL v χ α M h n j =
      referenceUV_torusOrderedCoefficient (r := r) L hL v χ α M h 0 j := by
  let A (s : {s // s ∈ referenceUV_bareSelections r q f}) :=
    referenceUV_bareSelectedCoefficient L v χ s j
  have hDensity (s : {s // s ∈ referenceUV_bareSelections r q f}) :
      (A s).logDensity L hL M h n = (A s).logDensity L hL M h 0 := by
    have hc := referenceUV_bareSelectedCoefficient_count L v χ s j
    change 2 * (A s).contractedPairs + f = 4*r+2*q at hc
    have hz : (A s).contractedPairs = 0 := by omega
    funext x
    let C (b : ℕ) := referenceUV_torusOccurrenceCovariance L hL M h b (A s).blackChirality
      (A s).whiteChirality ((A s).blackPosition x) ((A s).whitePosition x)
    have hC : C n = C 0 := by
      ext i k
      exact (Nat.not_lt_zero _ (lt_of_lt_of_eq i.isLt hz)).elim
    unfold ReferenceUVSelectedCoefficient.logDensity
    change (Grassmann.monomialBasis (A s).probeSize).coord (A s).monomial _ =
      (Grassmann.monomialBasis (A s).probeSize).coord (A s).monomial _
    have hh : referenceUV_torusOccurrenceCovariance L hL M h n (A s).blackChirality
        (A s).whiteChirality ((A s).blackPosition x) ((A s).whitePosition x) =
      referenceUV_torusOccurrenceCovariance L hL M h 0 (A s).blackChirality
        (A s).whiteChirality ((A s).blackPosition x) ((A s).whitePosition x) := hC
    rw [hh]
  unfold referenceUV_torusOrderedCoefficient referenceUV_anchoredCoefficient
  refine congrArg (_ • ·) ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  change (A s).anchoredLog L hL M h n j = (A s).anchoredLog L hL M h 0 j
  unfold ReferenceUVSelectedCoefficient.anchoredLog
  rw [hDensity s]

/-- An all-retained coefficient is independent of the integrated
band. No covariance enters the selected Gaussian logarithm. -/
theorem referenceUV_torusCoefficient_allRetained_eq_emptyBand
    {r q f : ℕ} (hf : f = 4*r+2*q) (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    referenceUV_torusCoefficient (r := r) L hL v χ α M h n j =
      referenceUV_torusCoefficient (r := r) L hL v χ α M h 0 j := by
  unfold referenceUV_torusCoefficient referenceUV_symmetrizeCoefficient
  simp_rw [orderedAllRetained_eq_emptyBand hf L hL v _ _ M h n]

/-- The coefficient of one source and two surviving fermions at
order zero in the coupling has no contracted fields. It is the bare
source for every integrated band. -/
theorem referenceUV_torusCoefficient_bareSource_eq_emptyBand
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin 2 ⊕ Fin 1) :
    referenceUV_torusCoefficient (r := 0) L hL v χ α M h n j =
      referenceUV_torusCoefficient (r := 0) L hL v χ α M h 0 j :=
  referenceUV_torusCoefficient_allRetained_eq_emptyBand (by decide) L hL v χ α M h n j

private theorem orderedBareSource_apply_eq_zero
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin 2 ⊕ Fin 1)
    (B : Set ((Fin 2 ⊕ Fin 1) → ℝ × ℝ)) (hB : MeasurableSet B) (h0 : 0 ∉ B) :
    referenceUV_torusOrderedCoefficient (r := 0) L hL v χ α M h n j B = 0 := by
  classical
  unfold referenceUV_torusOrderedCoefficient referenceUV_anchoredCoefficient
  rw [smul_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  have hz (s : {s // s ∈ referenceUV_bareSelections 0 1 2}) :
      (referenceUV_bareSelectedCoefficient L v χ s j).anchoredLog L hL M h n j B = 0 := by
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    have he : referenceUV_reanchor j ∘ A.positions = fun _ : ReferenceUVBarePositions 0 1 => 0 := by
      funext x i
      change x (referenceUV_bareOutputSites s i) - x (referenceUV_bareOutputSites s j) = 0
      rw [show referenceUV_bareOutputSites s i = referenceUV_bareOutputSites s j from
        (Fin.eq_zero _).trans (Fin.eq_zero _).symm, sub_self]
    change A.anchoredLog L hL M h n j B = _
    unfold ReferenceUVSelectedCoefficient.anchoredLog
    rw [he, VectorMeasure.map_apply _ measurable_const hB]
    have hempty : (fun _ : ReferenceUVBarePositions 0 1 => (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)) ⁻¹' B = ∅ := by
      ext x
      exact ⟨fun h => h0 h, False.elim⟩
    rw [hempty, VectorMeasure.empty]
  rw [Finset.sum_eq_zero (fun s _ => hz s), smul_zero]

/-- All three bare source slots coincide, so a measurable set missing
the common origin has zero measure in any pinned frame. -/
theorem referenceUV_torusCoefficient_bareSource_apply_eq_zero
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin 2 ⊕ Fin 1)
    (B : Set ((Fin 2 ⊕ Fin 1) → ℝ × ℝ)) (hB : MeasurableSet B) (h0 : 0 ∉ B) :
    referenceUV_torusCoefficient (r := 0) L hL v χ α M h n j B = 0 := by
  classical
  unfold referenceUV_torusCoefficient referenceUV_symmetrizeCoefficient
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply]
  suffices h : (∑ p : Equiv.Perm (Fin 2), ∑ t : Equiv.Perm (Fin 1),
      (p.sign : ℂ) • (referenceUV_torusOrderedCoefficient (r := 0) L hL v (χ ∘ t.symm) (α ∘ p.symm)
        M h n ((p.sumCongr t) j)).map (fun x => x ∘ p.sumCongr t) B) = 0 by
    rw [h, smul_zero]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun t _ => ?_
  let F := fun x : (Fin 2 ⊕ Fin 1) → ℝ × ℝ => x ∘ p.sumCongr t
  have hF : Measurable F := Measurable.of_eval fun _ => measurable_pi_apply _
  have hpre : 0 ∉ F ⁻¹' B := h0
  rw [VectorMeasure.map_apply _ hF hB,
    orderedBareSource_apply_eq_zero L hL v _ _ M h n _ _ (hF hB) hpre, smul_zero]

private theorem singleSite_measure_independent
    (L L' : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (v' : ReferenceUVSquareTorus L' → ℂ)
    (a : Fin (2*0+1)) :
    referenceUV_barePinnedMeasure (r := 0) (q := 1) L v a =
      referenceUV_barePinnedMeasure (r := 0) (q := 1) L' v' a := by
  have hFun (z : ℝ) : (fun i : Fin (2*0+1) => if i = a then Measure.dirac (0 : ℝ × ℝ)
      else volume.restrict (Metric.closedBall 0 (z/2))) =
    fun _ : Fin (2*0+1) => Measure.dirac 0 := by
    funext i
    rw [ite_eq_left ((Fin.eq_zero i).trans (Fin.eq_zero a).symm)]
  unfold referenceUV_barePinnedMeasure
  rw [hFun L, hFun L']
  simp only [Fin.prod_univ_zero]

private theorem selectedLogDensity_emptyContractions
    {X I V : Type*} [MeasurableSpace X] [Fintype V] [LinearOrder V]
    (A : ReferenceUVSelectedCoefficient X (ℝ × ℝ) I V) (hz : A.contractedPairs = 0)
    (L L' : ℝ) (hL : 0 < L) (hL' : 0 < L')
    (M M' : ℕ) (h h' : ℤ) (n n' : ℕ) :
    A.logDensity L hL M h n = A.logDensity L' hL' M' h' n' := by
  funext x
  have hC : referenceUV_torusOccurrenceCovariance L hL M h n A.blackChirality A.whiteChirality
      (A.blackPosition x) (A.whitePosition x) =
    referenceUV_torusOccurrenceCovariance L' hL' M' h' n' A.blackChirality A.whiteChirality
      (A.blackPosition x) (A.whitePosition x) := by
    ext i k
    exact (Nat.not_lt_zero _ (lt_of_lt_of_eq i.isLt hz)).elim
  unfold ReferenceUVSelectedCoefficient.logDensity
  rw [hC]

private theorem selectedCoefficient_change_measure
    {r q f : ℕ} (L L' : ℝ)
    (v : ReferenceUVSquareTorus L → ℂ) (v' : ReferenceUVSquareTorus L' → ℂ)
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    referenceUV_bareSelectedCoefficient L' v' χ s j =
      { referenceUV_bareSelectedCoefficient L v χ s j with
        measure := referenceUV_barePinnedMeasure L' v' (referenceUV_bareOutputSites s j) } := by
  unfold referenceUV_bareSelectedCoefficient
  rfl

private theorem selectedAnchoredLog_emptyContractions
    {X I V : Type*} [MeasurableSpace X] [Fintype V] [LinearOrder V]
    (A : ReferenceUVSelectedCoefficient X (ℝ × ℝ) I V) (hz : A.contractedPairs = 0)
    (L L' : ℝ) (hL : 0 < L) (hL' : 0 < L')
    (M M' : ℕ) (h h' : ℤ) (n n' : ℕ) (j : I) :
    A.anchoredLog L hL M h n j = A.anchoredLog L' hL' M' h' n' j := by
  unfold ReferenceUVSelectedCoefficient.anchoredLog
  rw [selectedLogDensity_emptyContractions A hz L L' hL hL' M M' h h' n n']

private theorem selectedBareSource_geometryIndependent
    (L L' : ℝ) (hL : 0 < L) (hL' : 0 < L')
    (v : ReferenceUVSquareTorus L → ℂ) (v' : ReferenceUVSquareTorus L' → ℂ)
    (χ : Fin 1 → Bool)
    (M M' : ℕ) (h h' : ℤ) (n n' : ℕ) (j : Fin 2 ⊕ Fin 1)
    (s : {s // s ∈ referenceUV_bareSelections 0 1 2}) :
    (referenceUV_bareSelectedCoefficient L v χ s j).anchoredLog L hL M h n j =
      (referenceUV_bareSelectedCoefficient L' v' χ s j).anchoredLog L' hL' M' h' n' j := by
  let A := referenceUV_bareSelectedCoefficient L v χ s j
  let A' := referenceUV_bareSelectedCoefficient L' v' χ s j
  have hc := referenceUV_bareSelectedCoefficient_count L v χ s j
  change 2 * A.contractedPairs + 2 = 4*0+2*1 at hc
  have hz : A.contractedPairs = 0 := by omega
  have hA : A = A' := by
    have H := selectedCoefficient_change_measure L L' v v' χ s j
    change A' = { A with measure := referenceUV_barePinnedMeasure L' v' (referenceUV_bareOutputSites s j) } at H
    rw [← singleSite_measure_independent L L' v v' (referenceUV_bareOutputSites s j)] at H
    exact H.symm
  change A.anchoredLog L hL M h n j = A'.anchoredLog L' hL' M' h' n' j
  rw [← hA]
  exact selectedAnchoredLog_emptyContractions A hz L L' hL hL' M M' h h' n n' j

private theorem orderedBareSource_geometryIndependent
    (L L' : ℝ) (hL : 0 < L) (hL' : 0 < L')
    (v : ReferenceUVSquareTorus L → ℂ) (v' : ReferenceUVSquareTorus L' → ℂ)
    (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool)
    (M M' : ℕ) (h h' : ℤ) (n n' : ℕ) (j : Fin 2 ⊕ Fin 1) :
    referenceUV_torusOrderedCoefficient (r := 0) L hL v χ α M h n j =
      referenceUV_torusOrderedCoefficient (r := 0) L' hL' v' χ α M' h' n' j := by
  unfold referenceUV_torusOrderedCoefficient referenceUV_anchoredCoefficient
  refine congrArg (_ • ·) ?_
  exact Finset.sum_congr rfl fun s _ => selectedBareSource_geometryIndependent
    L L' hL hL' v v' χ M M' h h' n n' j s

/-- The bare source has only one density site. Its coefficient is
independent of the geometry and potential as well as of both cutoffs. -/
theorem referenceUV_torusCoefficient_bareSource_geometryIndependent
    (L L' : ℝ) (hL : 0 < L) (hL' : 0 < L')
    (v : ReferenceUVSquareTorus L → ℂ) (v' : ReferenceUVSquareTorus L' → ℂ)
    (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool)
    (M M' : ℕ) (h h' : ℤ) (n n' : ℕ) (j : Fin 2 ⊕ Fin 1) :
    referenceUV_torusCoefficient (r := 0) L hL v χ α M h n j =
      referenceUV_torusCoefficient (r := 0) L' hL' v' χ α M' h' n' j := by
  unfold referenceUV_torusCoefficient referenceUV_symmetrizeCoefficient
  simp_rw [orderedBareSource_geometryIndependent L L' hL hL' v v' _ _ M M' h h' n n']

end TiltedIsing.Impl.RG
