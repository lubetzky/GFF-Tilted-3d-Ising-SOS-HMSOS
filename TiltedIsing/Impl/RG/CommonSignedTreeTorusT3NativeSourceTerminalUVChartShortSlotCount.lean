-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortLine
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleDegreeReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeSlots
import TiltedIsing.Impl.RG.TorusFirstStepImageSelectedLineBudget
import Mathlib.Tactic

/-! # Short covariance sums with a price at every emitted slot -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

namespace UVNativeTupleHistory

variable {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
  {P : Fin (k+1) → TorusFirstTreesInput T J}

/-- Count the native histories with one patch price per emitted slot and
one per selected line. The slot prices enter the degree reserve and
the line prices enter the rooted support mass. -/
private theorem mass_sum_le_of_fullSlotPrices
    (α : ℝ) (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    (mass : UVNativeTupleHistory P → ℝ≥0∞)
    (activity : TorusFirstTreesInput T J → ℝ≥0∞)
    {t K : ℝ} (ht : 0 ≤ t) (hK : 1 ≤ K)
    (hMass : ∀ h, mass h ≤ selectedMass α C h *
      (ENNReal.ofReal (K^(h.degree + k)) * ∏ i, activity (P i))) :
    (∑ h : UVNativeTupleHistory P, ENNReal.ofReal (t^h.degree) * mass h) ≤
      firstTreePatternTupleWeight torusFirstTreesInputSupport
        (fun p => ENNReal.ofReal (Real.exp ((t*K) * ((physicalTorusOuterWords
          (fun _ : Fin 1 => p) 0).length : ℝ))) * activity p)
        (fun x y => ENNReal.ofReal K * (2 * vacuumTorusSelectedSupportLine T α C x y)) P := by
  let word := physicalTorusOuterWords P
  let colour j := (firstTreeInputSlotLabel word j).2 != 0
  let degree (c : UVNativeTupleChoice P) := firstTreeRoleCount (firstTreeChoiceRole colour c.val) .external
  let support i := torusFirstTreesInputSupport (P i)
  let line x y := 2 * vacuumTorusSelectedSupportLine T α C x y
  let trees (line' : _ → _ → ℝ≥0∞) := ∑ S : {S : Finset (ForestPair (Fin (k+1))) // S ∈ wickSpanningTrees},
    ∏ j : Fin k, firstTreeSupportEdge line' (support (firstTreeLabelledParent S j)) (support j.succ)
  let A := ENNReal.ofReal (K^k) * ∏ i, activity (P i)
  let r := t*K / Real.exp 1
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hr : 0 ≤ r := div_nonneg (mul_nonneg ht hK₀) (Real.exp_nonneg _)
  have hre : r * Real.exp 1 = t*K := div_mul_cancel₀ _ (Real.exp_ne_zero _)
  have hfibre (c : UVNativeTupleChoice P) :
      (∑ z : UVNativeTupleChoiceHistory P c, mass ⟨c,z⟩) ≤
        ENNReal.ofReal (K^degree c) * (A * trees line) := by
    have hpoint (z : UVNativeTupleChoiceHistory P c) : mass ⟨c,z⟩ ≤
        (ENNReal.ofReal (K^degree c) * A) * selectedMass α C (⟨c,z⟩ : UVNativeTupleHistory P) := by
      refine (hMass ⟨c,z⟩).trans ?_
      change selectedMass α C (⟨c,z⟩ : UVNativeTupleHistory P) *
        (ENNReal.ofReal (K^(degree c + k)) * ∏ i, activity (P i)) ≤ _
      rw [pow_add, ENNReal.ofReal_mul (pow_nonneg hK₀ _)]
      apply le_of_eq
      dsimp only [A]
      ac_rfl
    calc
      _ ≤ ∑ z : UVNativeTupleChoiceHistory P c, (ENNReal.ofReal (K^degree c) * A) *
          selectedMass α C (⟨c,z⟩ : UVNativeTupleHistory P) := Finset.sum_le_sum fun _ _ => hpoint _
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_assoc]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (choice_selectedMass_le α C c))
  have htrees : trees (fun x y => ENNReal.ofReal K * line x y) =
      ENNReal.ofReal (K^k) * trees line := by
    unfold trees
    simp_rw [firstTreeSupportEdge_smul (ENNReal.ofReal K) line, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hK₀, Finset.mul_sum]
  have hrad (d : ℕ) : ENNReal.ofReal (t^d) * ENNReal.ofReal (K^d) =
      ENNReal.ofReal (r^d) * ENNReal.ofReal (Real.exp (d : ℝ)) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg ht _), ← ENNReal.ofReal_mul (pow_nonneg hr _),
      ← mul_pow, show (d : ℝ) = (d : ℝ)*1 by ring, Real.exp_nat_mul, ← mul_pow, hre]
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ c : UVNativeTupleChoice P, ENNReal.ofReal (t^degree c) *
        ∑ z : UVNativeTupleChoiceHistory P c, mass ⟨c,z⟩ := by simp only [Finset.mul_sum, degree, UVNativeTupleHistory.degree, colour, word]
    _ ≤ ∑ c : UVNativeTupleChoice P, ENNReal.ofReal (r^degree c) *
        (ENNReal.ofReal (Real.exp (degree c : ℝ)) * (A * trees line)) := by
      apply Finset.sum_le_sum
      intro c _
      refine (mul_le_mul' le_rfl (hfibre c)).trans_eq ?_
      rw [← mul_assoc, hrad, mul_assoc]
    _ ≤ ENNReal.ofReal (Real.exp ((t*K) * (Fintype.card (FirstTreeInputSlot word)))) *
        (A * trees line) := by
      simpa only [hre] using uvPlaneChoice_massRadius_le_of_degreeBound colour
        (fun c => ENNReal.ofReal (Real.exp (degree c : ℝ)) * (A * trees line))
        (A * trees line) hr (fun _ => le_rfl)
    _ = _ := by
      have hcard : Fintype.card (FirstTreeInputSlot word) = ∑ i, (word i).length := by
        simp only [FirstTreeInputSlot, Fintype.card_sigma, Fintype.card_fin]
      rw [hcard, Nat.cast_sum, Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
      unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
      rw [← Finset.mul_sum, Finset.prod_mul_distrib]
      change _ = ((∏ i, _) * ∏ i, activity (P i)) * trees (fun x y => ENNReal.ofReal K * line x y)
      rw [htrees]
      dsimp only [A, word, physicalTorusOuterWords]
      ac_rfl

/-- Sum short marks after attaching the emitter weight to the selected
lines. The raised spatial rate enters the rooted support budget as
a weighted image sum, with the same degree price in each slot. -/
theorem shortWeightedMass_sum_le_of_fullSlotPrices
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    {P : Fin (k+1) → TorusFirstTreesInput T J}
    (f : HexCoord → ℝ) (hf : ∀ x, 0 ≤ f x)
    {α : ℝ} (hα : 0 ≤ α)
    (hSummable : Summable (fun x => firstIntegrationSpatialWeight α x * f x))
    (mass : UVNativeTupleHistory P → ℝ≥0∞)
    (activity : TorusFirstTreesInput T J → ℝ≥0∞)
    {t K : ℝ} (ht : 0 ≤ t) (hK : 1 ≤ K) :
    let C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) _ ℂ :=
      fun i j => (vacuumShortQuotientLine T f (rgBerezinCoordinateIndex T i)
        (rgBerezinCoordinateIndex T j) : ℂ)
    (∀ h, mass h ≤ h.selectedMass α C *
      (ENNReal.ofReal (K^(h.degree + k)) * ∏ i, activity (P i))) →
    (∑ h : UVNativeTupleHistory P, ENNReal.ofReal (t^h.degree) * mass h) ≤
      firstTreePatternTupleWeight torusFirstTreesInputSupport
        (fun p => ENNReal.ofReal (Real.exp ((t*K) * ((physicalTorusOuterWords
          (fun _ : Fin 1 => p) 0).length : ℝ))) * activity p)
        (fun x y => ENNReal.ofReal K *
          (2 * vacuumShortSupportLine T (fun x => firstIntegrationSpatialWeight α x * f x) x y)) P := by
  intro C hMass
  have hLines := vacuumTorusSelectedSupportLine_short_le_weighted T f hf hα hSummable
  refine (mass_sum_le_of_fullSlotPrices α C mass activity ht hK hMass).trans ?_
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  apply Finset.sum_le_sum
  intro tree _
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply Finset.prod_le_prod
  intro edge _
  unfold firstTreeSupportEdge
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hLines x y))

end UVNativeTupleHistory

end TiltedIsing.Impl.RG.Packet3
