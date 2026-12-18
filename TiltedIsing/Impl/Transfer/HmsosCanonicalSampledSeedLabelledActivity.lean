-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedLabelledHistorySum
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletTupleReserve
import Mathlib.Tactic

/-! # The activity cost of a signed mixed ultraviolet tuple -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- Sum the signed history errors of one labelled mixed tuple, including
the common physical patch prefactors and the single connected factorial.
The external slot cost goes into the same reserve as the selected Gram
columns, with one source factor per input. At this stage the same complex
prefactor multiplies both rows, using the slot-phase transport before
applying this estimate (Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVLabelledHistorySum_le_nodeBudgets_of_selectedMass
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {m : ℕ} (p : Fin (m + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (cut : TorusFirstStepCutoff) (member : ι)
    (hw : D.weights = cut.cutoff.weights) (hd : C.scale = cut.cutoff.d.1)
    (hm : ∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k)
    (cD c₀ Cg ε r reserve : ℝ) (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hre : r * lastMode_ultravioletExteriorCost C * Real.sqrt C.scale ≤ ε)
    (hcD : 2 * cD ≤ C.externalExponent)
    (bare det : Fin (m + 1) → ℂ)
    (phase : Fin (m + 1) → ℂ) (hphase : ∀ v, ‖phase v‖ = 1)
    (sourceCost : Fin (m + 1) → ℝ) (hsource : ∀ v, 0 ≤ sourceCost v) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let colour j := (label j).2
    let Γ := torusFirstStepModePeriodLattice T
    let support v := (firstTreePatchSupport (patch v)).image (quotientHex Γ)
    let edge := lastMode_movingVacuumSupportEdge D Γ
    let R := Real.sqrt (1 + c₀ ^ 2)
    let B (i : Σ v, Fin (n v)) :=
      if (patch i.1).IsWhiteInterior i.2 then 1 else max 1 (max (3 * C.ordinaryMass) Cg / c₀)
    let leg (i : FirstTreePatchLabel n) := Real.exp (2 * cD) *
      (if i.2 then
        firstNodeWhiteExternalCost cut.cutoff.weights cut.profile.toFun cut.cutoff.d.1 (2 * cD) r
      else firstNodeBlackExternalCost (patch i.1.1) cut.cutoff.weights cut.profile.toFun
        cut.cutoff.d.1 (2 * cD) r i.1.2)
    let fast j := if colour j then R else B (label j).1
    let exterior j := leg (label j)
    let choice := {P : Finset (Fin (Fintype.card (FirstTreeInputSlot words))) //
        firstTreeRoleCount (firstTreeChoiceRole colour P) .fastWhite =
          firstTreeRoleCount (firstTreeChoiceRole colour P) .fastBlack}
    let role (P : choice) := firstTreeChoiceRole colour P.val
    let q (P : choice) := firstTreeRoleCount (role P) .fastBlack
    let black (P : choice) i := (label (firstTreeRoleBlackSlot (role P) P.property i)).1
    let white (P : choice) i := (label (firstTreeRoleWhiteSlot (role P) P.property i)).1
    let ext (P : choice) := firstTreeRoleExternalSlot (role P) P.property
    let occ (P : choice) := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum (role P) P.property)
    let histories (P : choice) (S : Finset (ForestPair (Fin (m + 1)))) :=
      compatibleContractionHistories S.toList (occ P).blackVertex (occ P).whiteVertex
    let line (P : choice) (i j : Fin (q P)) := ∑' γ : Γ,
      let z := firstBalanceBlackCentre (patch (white P j).1) (white P j).2 -
        torusFirstStepModeCoordinates (-(patch (black P i).1).white (black P i).2) + γ.val
      firstIntegrationTreeSpatialWeight C.rowExponent z * D.envelope z
    let mass (P : choice) (S : Finset (ForestPair (Fin (m + 1))))
        (h : ContractionHistory (q P) S.toList.length) :=
      (∏ i : Fin S.toList.length, line P
        ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
        ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i))) *
      (((∏ _ : Fin (q P - S.toList.length), R) *
        ∏ i, B (white P (contractionResidualWhite h i))) * ∏ i, exterior (ext P i))
    let prefactor := ∏ v, phase v * (bare v / det v)
    let size := ∏ v, Real.exp (reserve * (rgPlanarPatternSize (p v).1 : ℝ))
    let source := ∏ v, sourceCost v
    let B₀ := max 1 (max (3 * C.ordinaryMass) Cg / c₀)
    let tree := ∑ S : {S : Finset (ForestPair (Fin (m + 1))) // S ∈ wickSpanningTrees},
      ∏ j : Fin m, firstTreeSupportEdge (fun x y => 2 * edge x y)
        (support (firstTreeLabelledParent S j)) (support j.succ)
    ∀ {O : Type*} (outputs : Finset O) (weight : O → ℝ) (_ : ∀ U ∈ outputs, 0 ≤ weight U)
      (torus plane : ∀ (P : choice) (S : Finset (ForestPair (Fin (m + 1)))),
        ContractionHistory (q P) S.toList.length → O → ℂ)
      (rate : ℝ) (_ : 0 ≤ rate),
      (∀ P S, S ∈ wickSpanningTrees → ∀ h ∈ histories P S,
        (∑ U ∈ outputs, weight U * ‖torus P S h U - plane P S h U‖) ≤
          (rate * source * size) * mass P S h) →
    let f := (↑((m + 1).factorial) : ℂ)⁻¹ * prefactor
    ENNReal.ofReal (∑ U ∈ outputs, weight U *
      ‖f * (∑ P, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories P S, torus P S h U) -
        f * (∑ P, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories P S, plane P S h U)‖) ≤
      ENNReal.ofReal rate * ((ENNReal.ofReal (∏ v, sourceCost v *
        lastMode_movingVacuumNodeBudget (patch v) (bare v) (det v) c₀
          (B₀ + lastMode_ultravioletBoundaryCost C r) (reserve + 2 * ε)) * tree) /
          ((m + 1).factorial : ℝ≥0∞)) := by
  intro n patch words label colour Γ support edge R B leg fast exterior choice role q black white ext occ histories
    line mass prefactor size source B₀ tree O outputs weight hweight torus plane rate hrate hlocal f
  have hsource' : 0 ≤ source := Finset.prod_nonneg fun v _ => hsource v
  have hsize : 0 ≤ size := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hfactor : 0 ≤ rate * source * size := mul_nonneg (mul_nonneg hrate hsource') hsize
  have hraw := hmsosSampledUVLabelledHistorySum_le_of_selectedBudget T L M p hi D cut cD c₀ Cg
    r r hr hr outputs weight hweight torus plane (rate * source * size) hfactor hlocal
  let charter v := lastMode_movingVacuumNodeBudget (patch v) (bare v) (det v) c₀
    (B₀ + lastMode_ultravioletBoundaryCost C r) (reserve + 2 * ε)
  have hfold := (lastMode_movingUltravioletTupleCosts_le_reserve D ε r hε hr hre member cut
    hw hd hm cD hcD).2 L M p bare det c₀ B₀ reserve (le_max_left _ _)
  have hprefactor : ‖prefactor‖ =
      ‖∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) * (bare v / det v)‖ := by
    simp only [prefactor, norm_prod, norm_mul, hphase, norm_pow, norm_neg, norm_one, one_pow,
      firstTreeCanonicalWordPhase_norm, one_mul]
  dsimp only at hfold
  rw [← hprefactor] at hfold
  change ‖prefactor‖ * size * (∏ j, (fast j + exterior j)) ≤ ∏ v, charter v at hfold
  let R₀ : ℝ := ((m + 1).factorial : ℝ)
  have hR : 0 < R₀ := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hf : ‖f‖ = R₀⁻¹ * ‖prefactor‖ := by
    simp only [f, norm_mul, norm_inv, Complex.norm_natCast, R₀]
  have hscalar : ENNReal.ofReal (R₀⁻¹) = ((m + 1).factorial : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hR, ENNReal.ofReal_natCast]
  let slotMass := ∏ j, (fast j + exterior j)
  have hfold' : ENNReal.ofReal (source * (‖prefactor‖ * size * slotMass)) ≤
      ENNReal.ofReal (∏ v, sourceCost v * charter v) := by
    rw [Finset.prod_mul_distrib]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hfold hsource')
  let err U := ‖(∑ P, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories P S, torus P S h U) -
      ∑ P, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories P S, plane P S h U‖
  have heq : (∑ U ∈ outputs, weight U *
      ‖f * (∑ P, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories P S, torus P S h U) -
        f * (∑ P, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories P S, plane P S h U)‖) =
      ‖f‖ * ∑ U ∈ outputs, weight U * err U := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U _
    rw [← mul_sub, norm_mul]
    exact mul_left_comm _ _ _
  rw [heq, ENNReal.ofReal_mul (norm_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hraw bot_le).trans ?_
  change ENNReal.ofReal ‖f‖ * (ENNReal.ofReal (rate * source * size) *
    (ENNReal.ofReal slotMass * tree)) ≤ _
  rw [hf, ENNReal.ofReal_mul (inv_nonneg.mpr hR.le), hscalar, div_eq_mul_inv]
  rw [show ENNReal.ofReal (rate * source * size) = ENNReal.ofReal rate *
      (ENNReal.ofReal source * ENNReal.ofReal size) by
    rw [mul_assoc, ENNReal.ofReal_mul hrate, ENNReal.ofReal_mul hsource']]
  have hs : ENNReal.ofReal source *
      (ENNReal.ofReal ‖prefactor‖ * ENNReal.ofReal size * ENNReal.ofReal slotMass) ≤
      ENNReal.ofReal (∏ v, sourceCost v * charter v) := by
    rw [← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) hsize), ← ENNReal.ofReal_mul hsource']
    exact hfold'
  let scalar : ℝ≥0∞ := ((m + 1).factorial : ℝ≥0∞)⁻¹
  let R₁ := ENNReal.ofReal rate
  let majorant := ENNReal.ofReal (∏ v, sourceCost v * charter v)
  let nodeMass := ENNReal.ofReal source *
    (ENNReal.ofReal ‖prefactor‖ * ENNReal.ofReal size * ENNReal.ofReal slotMass)
  change scalar * ENNReal.ofReal ‖prefactor‖ *
    (R₁ * (ENNReal.ofReal source * ENNReal.ofReal size) * (ENNReal.ofReal slotMass * tree)) ≤
    R₁ * (majorant * tree * scalar)
  calc
    _ = R₁ * (nodeMass * tree * scalar) := by dsimp only [nodeMass]; ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hs le_rfl) le_rfl)

end TiltedIsing.Impl.Transfer

end
