-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageBulkReserve
public import TiltedIsing.Impl.RG.TorusFirstStepImageExceptional
import Mathlib.Tactic

/-! # The absolute bulk bound of the comparison contract (MI-1)

The physical bulk rows of `TorusFirstStepCommonBBFImageIdentification` are
bounded in a weighted row norm by the rooted planar budget of the actual bulk
support coefficients, summed over all external degrees. The weight of a
quotient row may be any weight dominated by `(n+2)!⁻¹` times a support weight
of each of its planar lifts. This is the degree-size-moment estimate
`torusFirstStep_bulkImageTuple_degreeSizeMoment_of_rootedSupport` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]), instantiated with such a weight.
-/

public section
open scoped BigOperators Classical ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The boundary characters have unit modulus. -/
theorem torusFirstStepImageBoundaryCharacter_norm (T : RGTorusShape) (y : Fin 3 → ℂ)
    (b : Bool) (γ : rgPeriodLattice T.basis) :
    ‖torusFirstStepImageBoundaryCharacter T y b γ‖ = 1 := by
  unfold torusFirstStepImageBoundaryCharacter
  split_ifs
  · rw [AddChar.inv_apply]
    exact torusFirstStepOrientationCharacter_norm y _
  · exact torusFirstStepOrientationCharacter_norm y _

/-- The planar lift of a physical row: the root at the origin, the other legs
at their lifts, each output at the occurrence of its physical colour. -/
@[expose] noncomputable def torusFirstStepImagePhysicalLiftRow {Γ : AddSubgroup HexCoord} {n : ℕ}
    (q : TorusFirstStepImageRow Γ n) (γ : Fin (n + 1) → Γ) : Fin (n + 2) → FieldOccurrence :=
  fun j => torusFirstStepImageOutputOccurrence
    ((Fin.cons (α := fun _ => HexCoord) 0 (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, γ))) j,
      q.1 j)

/-- The physical bulk row is bounded, before cancellation, by the moduli of
its lifted canonical tuple terms. -/
theorem torusFirstStep_physicalBulkRow_enorm_le
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) :
    ‖torusFirstStepImagePhysicalBulkRow T y (initialEndpoint_bulkSignedKernel Q L M D.cutoff
        (fun _ => 1) D.profile.toFun D.cutoff.d.val sites) n q‖ₑ ≤
      ∑' γ, ∑' i, ‖torusFirstStepBulkOrderedTuple Q D L M sites
        (torusFirstStepImagePhysicalLiftRow q γ) i‖ₑ := by
  unfold torusFirstStepImagePhysicalBulkRow finiteVolumeRelativePeriodization
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun γ => ?_)
  have hphase : ‖∏ j, torusFirstStepImageTwist T y n q.1 j (γ j)‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun j _ => torusFirstStepImageBoundaryCharacter_norm T y _ _
  rw [enorm_mul, ← ofReal_norm (∏ j, _), hphase, ENNReal.ofReal_one, one_mul]
  change ‖initialEndpoint_orderedSupport _ (torusFirstStepImagePhysicalLiftRow q γ)‖ₑ ≤ _
  rw [torusFirstStep_bulkOrdered_eq_tsum_tuples]
  exact enorm_tsum_le_tsum_enorm

/-- **MI-1.** Weighted absolute bound of the physical bulk rows over all
external degrees. The row weight is dominated by `(n+2)!⁻¹` times a
nonnegative support weight `W` of each planar lift, and the rooted planar
budget of the actual bulk support coefficients with the reserve `e^{c·size}`
(`c ≥ 0`) and the weight `W` is finite. -/
theorem torusFirstStep_physicalBulkRow_weightedMass_le
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (W : Finset FieldOccurrence → ℝ) (hW : ∀ S, 0 ≤ W S)
    (weight : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → ℝ)
    (hweight₀ : ∀ n q, 0 ≤ weight n q)
    (hweight : ∀ n q γ, weight n q ≤
      ((n + 2).factorial : ℝ)⁻¹ * W (Finset.univ.image (torusFirstStepImagePhysicalLiftRow q γ))) :
    let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
    let K := initialEndpoint_bulkSignedKernel Q L M D.cutoff (fun _ => 1)
      D.profile.toFun D.cutoff.d.val sites
    let budget (S : Finset FieldOccurrence) := ∑' i : I, ENNReal.ofReal
      (W S * Real.exp (c * firstSourceTupleSize i) *
        ‖firstTreeSourceGlobalCoefficient Q L M D.cutoff (fun _ => 1)
          D.profile.toFun D.cutoff.d.val 1 sites i S‖)
    (∑' n, ∑' q, ENNReal.ofReal (weight n q *
        ‖torusFirstStepImagePhysicalBulkRow T y K n q‖)) ≤
      ∑' S : Finset FieldOccurrence, ∑' α : Fin 4, if (α, 0) ∈ S then budget S else 0 := by
  intro I K budget
  let Γ := rgPeriodLattice T.basis
  have hdeg := torusFirstStep_bulkImageTuple_degreeSizeMoment_of_rootedSupport Q D L M sites Γ c
    (fun _ _ _ => 1) (fun _ _ _ _ => by simp) W hW
  dsimp only at hdeg
  refine le_trans ?_ hdeg
  apply ENNReal.tsum_le_tsum
  intro n
  let flip : TorusFirstStepImageRow Γ n ≃ TorusFirstStepImageRow Γ n :=
    { toFun := torusFirstStepImageColourFlip
      invFun := torusFirstStepImageColourFlip
      left_inv := fun q => by simp [torusFirstStepImageColourFlip]
      right_inv := fun q => by simp [torusFirstStepImageColourFlip] }
  let rowL (q : TorusFirstStepImageRow Γ n) (γ : Fin (n + 1) → Γ) : Fin (n + 2) → FieldOccurrence :=
    let x : Fin (n + 2) → HexCoord :=
      Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, γ))
    fun j => firstTreePlanarOccurrence (x j, q.1 j)
  have hrow (q : TorusFirstStepImageRow Γ n) (γ : Fin (n + 1) → Γ) :
      torusFirstStepImagePhysicalLiftRow q γ = rowL (flip q) γ := rfl
  let massL (q : TorusFirstStepImageRow Γ n) (γ : Fin (n + 1) → Γ) (i : I) :=
    ENNReal.ofReal (W (Finset.univ.image (rowL q γ)) * Real.exp (c * firstSourceTupleSize i) *
      ‖(∏ j, (1 : AddChar Γ ℂ) (γ j)) * torusFirstStepBulkOrderedTuple Q D L M sites (rowL q γ) i‖)
  have hq (q : TorusFirstStepImageRow Γ n) :
      ENNReal.ofReal (weight n q * ‖torusFirstStepImagePhysicalBulkRow T y K n q‖) ≤
        ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' γ, ∑' i, massL (flip q) γ i := by
    rw [ENNReal.ofReal_mul (hweight₀ n q), ofReal_norm]
    refine (mul_le_mul_of_nonneg_left
      (torusFirstStep_physicalBulkRow_enorm_le Q D L M sites T y n q) (zero_le)).trans ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro γ
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro i
    have hfac : (0 : ℝ) < ((n + 2).factorial : ℝ) := by positivity
    have hinv : ((n + 2).factorial : ℝ≥0∞)⁻¹ = ENNReal.ofReal (((n + 2).factorial : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hfac, ENNReal.ofReal_natCast]
    rw [hinv, ← ofReal_norm, ← ENNReal.ofReal_mul (hweight₀ n q),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simp only [AddChar.one_apply, Finset.prod_const_one, one_mul]
    rw [hrow]
    have hexp : 1 ≤ Real.exp (c * firstSourceTupleSize i) :=
      Real.one_le_exp (mul_nonneg hc (Nat.cast_nonneg _))
    have hw := hweight n q γ
    rw [hrow] at hw
    calc weight n q * ‖torusFirstStepBulkOrderedTuple Q D L M sites (rowL (flip q) γ) i‖
        ≤ (((n + 2).factorial : ℝ)⁻¹ * W (Finset.univ.image (rowL (flip q) γ))) *
            ‖torusFirstStepBulkOrderedTuple Q D L M sites (rowL (flip q) γ) i‖ :=
          mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ ≤ (((n + 2).factorial : ℝ)⁻¹ * W (Finset.univ.image (rowL (flip q) γ))) *
            (Real.exp (c * firstSourceTupleSize i) *
              ‖torusFirstStepBulkOrderedTuple Q D L M sites (rowL (flip q) γ) i‖) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) hexp)
            (mul_nonneg (inv_nonneg.mpr hfac.le) (hW _))
      _ = _ := by ring
  calc (∑' q, ENNReal.ofReal (weight n q * ‖torusFirstStepImagePhysicalBulkRow T y K n q‖))
      ≤ ∑' q, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' γ, ∑' i, massL (flip q) γ i :=
        ENNReal.tsum_le_tsum hq
    _ = ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' γ, ∑' i, massL q γ i := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact flip.tsum_eq (fun q => ∑' γ, ∑' i, massL q γ i)
    _ = _ := rfl

/-- The weighted finite-size estimate of the contract (the hypothesis `hdegree`
of `torusFirstStep_commonBBFImageIdentification_of_weightedDifference`) follows
from the three estimates of the proof of `lem:finite-size-source-kernels`
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]): the absolute bulk bound (MI-1), the regular difference with
the winding rate (MI-2), and the exceptional families charged with the rate
(MI-3). The rows are split into regular and exceptional parts by any exact
decomposition, e.g. the size splits
`torusFirstStep_imageTorusRow_eq_splitBBFSum_of_finiteConclusion` and
`torusFirstStep_bulkImageRow_eq_splitBBFSum_of_sizeMoment`. -/
theorem torusFirstStep_weightedDifference_of_split {Row : ℕ → Type*} [∀ n, Fintype (Row n)]
    (A P Areg Preg Aexc Pexc : (n : ℕ) → Row n → ℂ)
    (hA : ∀ n q, A n q = Areg n q + Aexc n q) (hP : ∀ n q, P n q = Preg n q + Pexc n q)
    (weight : (n : ℕ) → Row n → ℝ) (hweight : ∀ n q, 0 ≤ weight n q) (rate : ℝ)
    (Bbulk Breg Bexc : ℕ → ℝ)
    (hbulk : ∀ n, (∑ q, weight n q * ‖P n q‖) ≤ Bbulk n)
    (hreg : ∀ n, (∑ q, weight n q * (rate * ‖Areg n q - Preg n q‖)) ≤ Breg n)
    (hexc : ∀ n, (∑ q, weight n q * (rate * (‖Aexc n q‖ + ‖Pexc n q‖))) ≤ Bexc n)
    (hrate : 0 ≤ rate) :
    ∀ n, (∑ q, weight n q * (‖P n q‖ + rate * ‖A n q - P n q‖)) ≤
      Bbulk n + Breg n + Bexc n := by
  intro n
  have hpt (q : Row n) : weight n q * (‖P n q‖ + rate * ‖A n q - P n q‖) ≤
      weight n q * ‖P n q‖ + weight n q * (rate * ‖Areg n q - Preg n q‖) +
        weight n q * (rate * (‖Aexc n q‖ + ‖Pexc n q‖)) := by
    have hd : A n q - P n q = (Areg n q - Preg n q) + (Aexc n q - Pexc n q) := by
      rw [hA, hP]; ring
    have hn : ‖A n q - P n q‖ ≤ ‖Areg n q - Preg n q‖ + (‖Aexc n q‖ + ‖Pexc n q‖) := by
      rw [hd]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn hrate) (hweight n q)
    nlinarith
  calc (∑ q, weight n q * (‖P n q‖ + rate * ‖A n q - P n q‖))
      ≤ ∑ q, (weight n q * ‖P n q‖ + weight n q * (rate * ‖Areg n q - Preg n q‖) +
        weight n q * (rate * (‖Aexc n q‖ + ‖Pexc n q‖))) := Finset.sum_le_sum fun q _ => hpt q
    _ = (∑ q, weight n q * ‖P n q‖) + (∑ q, weight n q * (rate * ‖Areg n q - Preg n q‖)) +
        ∑ q, weight n q * (rate * (‖Aexc n q‖ + ‖Pexc n q‖)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add (add_le_add (hbulk n) (hreg n)) (hexc n)

end TiltedIsing.Impl.RG
