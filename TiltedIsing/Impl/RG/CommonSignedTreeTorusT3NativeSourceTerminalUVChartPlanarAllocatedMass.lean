-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarAbsorbedDegree
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSplitActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTupleBound
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarTuple

/-! # The absorbed all-degree mass on the literal allocated planar tuple -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal

/-- The degree and any extra primitive weight multiply each original
thin, fat and free activity. The source activity is paid with the
original allocation, including its multiplicities. -/
theorem physicalFieldBarePlanar_absorbedAllocatedMass_le_of_patchGram
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights z (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup F z) O j w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup F z) O j w q‖
        ∂(volume.prod volume)) ≤ m)
    {r n : ℕ} (e : Fin (n+1) → CoefficientRgEdge) (owner : Fin (n+1) → Fin (r+1))
    (p : VacuumPlanarTuple T e owner) {t : ℝ} (ht : 0 ≤ t) (selected : Pt → ℂ)
    (weight : TorusFirstTreesPlanarInput → ℝ≥0∞) :
    let marks := vacuumLiftedSourceEdge T e p.val.2
    let amp v := vacuumPlanarAllocatedAmplitude D β ξ K.weights (p.val.1 v)
      (sourceAllocatedDirections owner marks v)
    let act P := weight P * ENNReal.ofReal (Real.exp (2 * (t * Real.exp 1) * P.edges.card)) *
      ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P
    let fast := physicalVacuumNativeLatticeRow F z O j
    (∏ v, weight (p.val.1 v)) * ENNReal.ofReal (a^(n+1) * ∏ v, ‖amp v‖) *
      (∑' h : UVPlaneFastTupleHistory p.val.1, h.mass fast selected t) ≤
    firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support act
      (vacuumPlanarAbsorbedLine selected) p.val.1 := by
  intro marks amp act fast
  let P := p.val.1
  let price v := weight (P v) * ENNReal.ofReal (Real.exp (2 * (t * Real.exp 1) * (P v).edges.card))
  let H := ∑' h : UVPlaneFastTupleHistory P, h.mass fast selected t
  let trees := ∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
    ∏ j : Fin r, firstTreeSupportEdge (vacuumPlanarAbsorbedLine selected)
      (P (firstTreeLabelledParent S j)).support (P j.succ).support
  let patch v c := (vacuumPlanarInputPatch L M c (P v)).2.2
  let det v c := ‖(selectedPatchMatrix (patch v c) K.weights).det‖
  let cost v c := vacuumPlanarPatchGramCost (u := u) (M := m) (patch v c) K.weights B
  let R v : ℝ := if (P v).isRight then a else 1
  let b v c := R v * vacuumPlanarSplitCoefficient Q K.weights c (P v)
  have hR v : 0 ≤ R v := by unfold R; split <;> positivity
  have hb v c : 0 ≤ b v c := mul_nonneg (hR v) (vacuumPlanarSplitCoefficient_nonneg Q _ _ _)
  have hcost v c : 0 ≤ cost v c := by unfold cost vacuumPlanarPatchGramCost; positivity
  have hcancel v c : ENNReal.ofReal (det v c) *
      (ENNReal.ofReal (b v c) / ENNReal.ofReal (det v c)) = ENNReal.ofReal (b v c) := by
    by_cases hz : vacuumPlanarSplitCoefficient Q K.weights c (P v) = 0
    · simp [b, hz]
    · have hd : 0 < det v c := norm_pos_iff.mpr (hdet _ _ hz)
      rw [← ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_mul hd.le, mul_div_cancel₀ _ hd.ne']
  have hactivity v c :
      ENNReal.ofReal (b v c) / ENNReal.ofReal (det v c) * ENNReal.ofReal (cost v c) =
        vacuumPlanarSplitActivity Q K.weights L M B u m a c (P v) := by
    by_cases hd : 0 < det v c
    · rw [← ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_mul (div_nonneg (hb v c) hd.le)]
      rfl
    · have hz : det v c = 0 := le_antisymm (le_of_not_gt hd) (norm_nonneg _)
      have hb₀ : b v c = 0 := by
        have hc : vacuumPlanarSplitCoefficient Q K.weights c (P v) = 0 := by
          by_contra hh
          exact (hdet _ _ hh) (norm_eq_zero.mp hz)
        simp [b, hc]
      change _ = ENNReal.ofReal (b v c / det v c * cost v c)
      simp [hb₀]
  have hamps : ENNReal.ofReal (a^(n+1) * ∏ v, ‖amp v‖) ≤ ∏ v, ∑ c, ENNReal.ofReal (b v c) := by
    have ha' := vacuumPlanar_orderedAmplitude_prod_le_of_freeReserve D β ξ K.weights P owner marks ha ha₁
    have hx := (le_div_iff₀ (pow_pos ha _)).mp ha'
    rw [mul_comm] at hx
    refine (ENNReal.ofReal_le_ofReal hx).trans ?_
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => mul_nonneg (hR _) (norm_nonneg _))]
    apply Finset.prod_le_prod
    intro v _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => hb v c), ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (vacuumPlanar_allocatedAmplitude_norm_le_sum_split Q K.weights (P v)
        (sourceAllocatedDirections owner marks v)) (hR v))
  change (∏ v, weight (P v)) * _ * H ≤ _
  -- Supply the owner weights separately, so the degree reserve is charged exactly once.
  have hbTree : ∀ tag : Fin (r+1) → Bool,
      ((∏ v, weight (P v)) * H) * ∏ v, ENNReal.ofReal (det v (tag v)) ≤
        (∏ v, price v * ENNReal.ofReal (cost v (tag v))) * trees := by
    intro tag
    have hg := physicalFieldBarePlanar_absorbedTupleDegreeMass_le F z O j K hK u W B hGram L M tag
      P m hm hlocal hmass ht selected
    change H * ENNReal.ofReal (∏ v, det v (tag v)) ≤
      ENNReal.ofReal (Real.exp ((t * Real.exp 1) * Fintype.card (FirstTreeInputSlot (vacuumBarePlanarWords P)))) *
        (ENNReal.ofReal (∏ v, cost v (tag v)) * trees) at hg
    rw [uvPlaneTuple_degreeReserve_eq_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
      ENNReal.ofReal_prod_of_nonneg (fun v _ => show 0 ≤ det v (tag v) from norm_nonneg _),
      ENNReal.ofReal_prod_of_nonneg (fun v _ => hcost v (tag v))] at hg
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hg bot_le).trans_eq ?_
    simp only [price, Finset.prod_mul_distrib]
    ac_rfl
  have hsplit := ennreal_mul_prod_split_le ((∏ v, weight (P v)) * H) trees
    (fun v c => ENNReal.ofReal (b v c)) (fun v c => ENNReal.ofReal (det v c))
    (fun v c => price v * ENNReal.ofReal (cost v c)) hbTree hcancel
  calc
    _ = ((∏ v, weight (P v)) * H) * ENNReal.ofReal (a^(n+1) * ∏ v, ‖amp v‖) := by ac_rfl
    _ ≤ _ := (mul_le_mul_of_nonneg_left hamps bot_le).trans (hsplit.trans_eq (by
      simp_rw [mul_left_comm (_ / _) (price _), hactivity, ← Finset.mul_sum]
      unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm trees
      rw [Finset.mul_sum]))

end TiltedIsing.Impl.RG.Packet3
