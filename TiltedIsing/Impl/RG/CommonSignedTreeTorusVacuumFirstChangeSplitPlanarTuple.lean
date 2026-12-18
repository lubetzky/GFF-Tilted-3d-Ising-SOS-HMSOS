-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTupleBound
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitCount
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeOmittedReserve
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTupleBound
import Mathlib.Tactic

/-! # Ordinary planar patch bounds for a general labelled source word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Matrix MeasureTheory Lozenge Transfer Weak51
open scoped Classical ENNReal

/-- At most one free input per source label spends the free activity
reserve. Contact allocations can assign several labels to the same input. -/
theorem vacuumPlanar_orderedAmplitude_prod_le_of_freeReserve
    {Ξ : Type} {V : Type*} {n : ℕ} [TopologicalSpace Ξ] [Fintype V] [DecidableEq V]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (w : LiquidHoneycombWeights)
    (P : V → TorusFirstTreesPlanarInput) (owner : Fin n → V) (e : Fin n → CoefficientRgEdge)
    {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    let u v := ‖vacuumPlanarAllocatedAmplitude D β ξ w (P v) (sourceAllocatedDirections owner e v)‖
    (∏ v, u v) ≤ (∏ v, (if (P v).isRight then a else 1) * u v) / a ^ n := by
  classical
  intro u
  by_cases hprod : (∏ v, u v) = 0
  · rw [hprod]
    apply div_nonneg _ (pow_nonneg ha.le _)
    apply Finset.prod_nonneg
    intro v _
    exact mul_nonneg (by split_ifs <;> positivity) (norm_nonneg _)
  let J : Finset V := Finset.univ.filter (fun v => (P v).isRight)
  have hJ : J ⊆ Finset.univ.image owner := by
    intro v hv
    have hPv : (P v).isRight = true := (Finset.mem_filter.mp hv).2
    by_contra h
    have howner (j : Fin n) : owner j ≠ v := fun hj => h (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
    have hnil : sourceAllocatedDirections owner e v = [] := by
      rw [sourceAllocatedDirections, List.filterMap_eq_nil_iff]
      intro p hp
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      simp [howner j]
    have hz : u v = 0 := by simp [u, vacuumPlanarAllocatedAmplitude, hPv, hnil]
    exact hprod (Finset.prod_eq_zero (Finset.mem_univ v) hz)
  have hcount : J.card ≤ n := (Finset.card_le_card hJ).trans (by simpa using
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := owner)))
  have hp : (∏ v, if (P v).isRight then a else 1) = a ^ J.card := by
    rw [← Finset.prod_filter]
    exact Finset.prod_const a
  rw [Finset.prod_mul_distrib, hp, le_div_iff₀ (pow_pos ha _), mul_comm (∏ v, u v)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha.le ha₁ hcount)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- The bare planar tuple at either absorbed cutoff, with its actual
unmixed determinant, patch factor, and both original factorials. -/
theorem physicalVacuumBarePlanarCutoff_orderedTupleBound_of_localMass
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
        ∂(volume.prod volume)) ≤ m)
    {n : ℕ} (e : Fin (n+1) → CoefficientRgEdge) (r : ℕ) (owner : Fin (n+1) → Fin (r+1))
    (p : VacuumPlanarTuple T e owner) :
    let f := physicalVacuumNativeLatticeRow S.family S.member O j
    let A P := ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P
    (∑' h : VacuumBarePlanarHistory p.val.1, ENNReal.ofReal
      ‖((a ^ (n+1) : ℝ) : ℂ) * physicalVacuumBarePlanarCutoffRow D β ξ K.weights S O e owner p h j‖) ≤
      firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support A (vacuumPlanarAbsorbedLine f) p.val.1 /
        ((r+1).factorial : ℝ≥0∞) / ((n+1).factorial : ℝ≥0∞) := by
  classical
  intro f A
  let P := p.val.1
  let marks := vacuumLiftedSourceEdge T e p.val.2
  let amp v := vacuumPlanarAllocatedAmplitude D β ξ K.weights (P v) (sourceAllocatedDirections owner marks v)
  let words := vacuumBarePlanarWords P
  let label := firstTreeInputSlotLabel words
  let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun i k =>
    f (torusFirstStepModeCoordinates (label i).1 - torusFirstStepModeCoordinates (label k).1)
  let entry (i : VacuumBarePlanarHistory P) :=
    torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily words)
      (fun l => !(label l).2) id id (fun _ => 0) ∅ i
  let mass := ∑' i, ‖entry i‖
  let trees := ∑ t : {t : Finset (ForestPair (Fin (r+1))) // t ∈ wickSpanningTrees},
    ∏ k : Fin r, firstTreeSupportEdge (vacuumPlanarAbsorbedLine f)
      (P (firstTreeLabelledParent t k)).support (P k.succ).support
  let patch v c := (vacuumPlanarInputPatch L M c (P v)).2.2
  let R v : ℝ := if (P v).isRight then a else 1
  let w v c := R v * vacuumPlanarSplitCoefficient Q K.weights c (P v)
  let det v c := ‖(selectedPatchMatrix (patch v c) K.weights).det‖
  let cost v c := vacuumPlanarPatchGramCost (u := u) (M := m) (patch v c) K.weights B
  have hR (v : Fin (r+1)) : 0 ≤ R v := by unfold R; split <;> positivity
  have hw v c : 0 ≤ w v c := mul_nonneg (hR _) (vacuumPlanarSplitCoefficient_nonneg Q _ _ _)
  have hcost v c : 0 ≤ cost v c := by unfold cost vacuumPlanarPatchGramCost; positivity
  have hmass₀ : 0 ≤ mass := tsum_nonneg fun _ => norm_nonneg _
  have htree (tag : Fin (r+1) → Bool) :
      ENNReal.ofReal mass * (∏ v, ENNReal.ofReal (det v (tag v))) ≤
      (∏ v, ENNReal.ofReal (cost v (tag v))) * trees := by
    have h := vacuumPlanar_bbfTuplePatchMass_of_localMass S.family S.member O j K hK
      u W B hGram L M tag P m hm hlocal hmass
    rw [← ENNReal.ofReal_prod_of_nonneg (fun v _ => norm_nonneg ((selectedPatchMatrix
      (patch v (tag v)) K.weights).det)), ← ENNReal.ofReal_mul hmass₀,
      ← ENNReal.ofReal_prod_of_nonneg (fun v _ => hcost v (tag v))]
    exact h
  have hcancel (v : Fin (r+1)) (c : Bool) :
      ENNReal.ofReal (det v c) * (ENNReal.ofReal (w v c) / ENNReal.ofReal (det v c)) =
        ENNReal.ofReal (w v c) := by
    by_cases hz : vacuumPlanarSplitCoefficient Q K.weights c (P v) = 0
    · simp [w,hz]
    · have hd : 0 < det v c := norm_pos_iff.mpr (hdet (P v) c hz)
      rw [← ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_mul hd.le,
        mul_div_cancel₀ (w v c) hd.ne']
  have hprod := ennreal_mul_prod_split_le (ENNReal.ofReal mass) trees
    (fun v c => ENNReal.ofReal (w v c)) (fun v c => ENNReal.ofReal (det v c))
    (fun v c => ENNReal.ofReal (cost v c)) htree hcancel
  have hactivity (v : Fin (r+1)) (c : Bool) :
      ENNReal.ofReal (w v c) / ENNReal.ofReal (det v c) * ENNReal.ofReal (cost v c) =
        vacuumPlanarSplitActivity Q K.weights L M B u m a c (P v) := by
    by_cases hz : det v c = 0
    · have hc : vacuumPlanarSplitCoefficient Q K.weights c (P v) = 0 := by
        by_contra hh
        exact (hdet _ _ hh) (norm_eq_zero.mp hz)
      simp [w, hc, vacuumPlanarSplitActivity]
    · have hd : 0 < det v c := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      rw [← ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_mul (div_nonneg (hw v c) hd.le)]
      rfl
  simp_rw [hactivity] at hprod
  have hamps : a ^ (n+1) * (∏ v, ‖amp v‖) ≤ ∏ v, ∑ c, w v c := by
    have hsmall := vacuumPlanar_orderedAmplitude_prod_le_of_freeReserve D β ξ K.weights P owner marks ha ha₁
    have hs := (le_div_iff₀ (pow_pos ha _)).mp hsmall
    rw [mul_comm] at hs
    exact hs.trans (Finset.prod_le_prod₀ (s := Finset.univ) (fun v _ => mul_nonneg (hR _) (norm_nonneg _))
      (fun v _ => by
        simp only [w, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (vacuumPlanar_allocatedAmplitude_norm_le_sum_split Q K.weights (P v)
            (sourceAllocatedDirections owner marks v)) (hR v)))
  have hnorm (i : VacuumBarePlanarHistory P) :
      ‖((a ^ (n+1) : ℝ) : ℂ) * physicalVacuumBarePlanarCutoffRow D β ξ K.weights S O e owner p i j‖ =
        (a ^ (n+1) * (∏ v, ‖amp v‖)) * (((n+1).factorial : ℝ)⁻¹ * (((r+1).factorial : ℝ)⁻¹)) * ‖entry i‖ := by
    change ‖((a ^ (n+1) : ℝ) : ℂ) * (((Nat.factorial (n+1) : ℕ) : ℂ)⁻¹ *
      (((r+1).factorial : ℕ) : ℂ)⁻¹ * (∏ v, amp v) * entry i)‖ = _
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha.le _),
      norm_inv, Complex.norm_natCast, norm_prod]
    ring
  simp_rw [hnorm, ENNReal.ofReal_mul (by positivity : 0 ≤ (a ^ (n+1) * (∏ v, ‖amp v‖)) *
    (((n+1).factorial : ℝ)⁻¹ * (((r+1).factorial : ℝ)⁻¹))), ENNReal.tsum_mul_left]
  have hsum : (∑' i : VacuumBarePlanarHistory P, ENNReal.ofReal ‖entry i‖) = ENNReal.ofReal mass := by
    have hm' : mass = ∑ i : VacuumBarePlanarHistory P, ‖entry i‖ := tsum_fintype _
    rw [hm', tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  rw [hsum]
  have hfac : ENNReal.ofReal (((n+1).factorial : ℝ)⁻¹ * (((r+1).factorial : ℝ)⁻¹)) =
      ((r+1).factorial : ℝ≥0∞)⁻¹ * ((n+1).factorial : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (n+1).factorial),
      ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (r+1).factorial)]
    simp only [ENNReal.ofReal_natCast, mul_comm]
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ a ^ (n+1) * ∏ v, ‖amp v‖)]
  calc
    _ = (ENNReal.ofReal mass * ENNReal.ofReal (a ^ (n+1) * ∏ v, ‖amp v‖)) *
        ENNReal.ofReal (((n+1).factorial : ℝ)⁻¹ * (((r+1).factorial : ℝ)⁻¹)) := by ac_rfl
    _ ≤ (ENNReal.ofReal mass * ENNReal.ofReal (∏ v, ∑ c, w v c)) *
        (((r+1).factorial : ℝ≥0∞)⁻¹ * ((n+1).factorial : ℝ≥0∞)⁻¹) := by
      rw [hfac]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hamps) bot_le) bot_le
    _ ≤ _ := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun v _ => Finset.sum_nonneg fun c _ => hw v c)]
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => hw _ c)]
      simp only [div_eq_mul_inv, mul_assoc]
      rw [← mul_assoc (ENNReal.ofReal mass)]
      apply mul_le_mul_of_nonneg_right _ bot_le
      have hp : (∏ v, A (P v)) * trees =
          firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support A (vacuumPlanarAbsorbedLine f) P := by
        unfold trees firstTreePatternTupleWeight firstTreePatternUnrootedTerm
        rw [Finset.mul_sum]
      rw [← hp]
      exact hprod

/-- The bare planar histories of a fixed word and allocation reduce to
an endpoint-rooted tree sum. The source incidence reserve spends the
local degree factorials against the original source factorial. -/
theorem vacuumTreeSplit_planarAllocated_mass_le_of_tupleBounds
    (T : RGTorusShape) {m k : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (owner : Fin (m+1) → Fin (k+1))
    (row : (u : VacuumPlanarTuple T e owner) → VacuumBarePlanarHistory u.val.1 → ℂ)
    (activity : TorusFirstTreesPlanarInput → ℝ≥0∞) (line : HexVertex → HexVertex → ℝ≥0∞)
    {δ : ℝ} (hδ : 0 < δ)
    (hrow : ∀ u : VacuumPlanarTuple T e owner,
      (∑' h : VacuumBarePlanarHistory u.val.1, ENNReal.ofReal ‖row u h‖) ≤
        firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support activity line u.val.1 /
          ((k+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞)) :
    let reserved p := ENNReal.ofReal (Real.exp (δ * p.edges.card)) * activity p
    let mass := ∑' p : Fin (k+1) → TorusFirstTreesPlanarInput,
      (firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support reserved line p /
        ((k+1).factorial : ℝ≥0∞)) *
        (if blackVertex (e 0).1 ∈ (p (owner 0)).support then 1 else 0)
    (∑' u : VacuumPlanarTuple T e owner, ∑' h : VacuumBarePlanarHistory u.val.1, ENNReal.ofReal ‖row u h‖) ≤
      mass * ENNReal.ofReal (δ⁻¹ ^ m * sourceAllocationFactor owner) := by
  intro reserved mass
  let F (p : TorusFirstTreesPlanarInput) := Real.exp (δ * p.edges.card)
  let t (p : Fin (k+1) → TorusFirstTreesPlanarInput) :=
    firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support activity line p / ((k+1).factorial : ℝ≥0∞)
  let r (p : Fin (k+1) → TorusFirstTreesPlanarInput) : ℝ≥0∞ :=
    if blackVertex (e 0).1 ∈ (p (owner 0)).support then 1 else 0
  let M := ENNReal.ofReal (δ⁻¹ ^ m * sourceAllocationFactor owner)
  refine ((ENNReal.tsum_le_tsum hrow).trans
    (vacuumFirstChange_planarAllocated_root_le T e owner
      (fun p => t p / ((m+1).factorial : ℝ≥0∞)))).trans ?_
  change (∑' p, (t p / ((m+1).factorial : ℝ≥0∞)) * r p *
    ∏ j : Fin m, ((p (owner j.succ)).edges.card : ℝ≥0∞)) ≤ mass * M
  rw [← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro p
  have h := vacuumTreeSplit_sourceImageChoices_le_of_sizeReserve owner
    (fun v => (p v).edges.card) hδ
  have hF : (∏ v, ENNReal.ofReal (F (p v))) = ENNReal.ofReal (∏ v, F (p v)) :=
    (ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)).symm
  have hchoose :
      (∏ j : Fin m, ((p (owner j.succ)).edges.card : ℝ≥0∞)) / ((m+1).factorial : ℝ≥0∞) ≤
        (∏ v, ENNReal.ofReal (F (p v))) * M := by
    rw [hF, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)]
    have hfac : (0 : ℝ) < ((m+1).factorial : ℝ) := by positivity
    have hnum : ENNReal.ofReal (∏ j : Fin m, ((p (owner j.succ)).edges.card : ℝ)) =
        ∏ j : Fin m, ((p (owner j.succ)).edges.card : ℝ≥0∞) := by
      simp only [ENNReal.ofReal_prod_of_nonneg (fun _ _ => Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [← hnum, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hfac]
    exact ENNReal.ofReal_le_ofReal (by simpa only [mul_assoc] using h)
  have hweight : firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support reserved line p /
      ((k+1).factorial : ℝ≥0∞) =
      (∏ v, ENNReal.ofReal (F (p v))) * t p := by
    unfold t
    rw [vacuumFirstChange_tupleWeight_mul_endpointFactors, mul_div_assoc]
  calc
    _ = t p * r p * ((∏ j : Fin m, ((p (owner j.succ)).edges.card : ℝ≥0∞)) /
        ((m+1).factorial : ℝ≥0∞)) := by simp only [div_eq_mul_inv]; ac_rfl
    _ ≤ t p * r p * ((∏ v, ENNReal.ofReal (F (p v))) * M) :=
      mul_le_mul_of_nonneg_left hchoose bot_le
    _ = _ := by rw [hweight]; dsimp only [r]; ac_rfl

end TiltedIsing.Impl.RG.Packet3

