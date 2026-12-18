-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneCountedPatchFactorial
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarTuple
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSplitActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWeightedTupleBound
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTupleBound
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTreeLength
import Mathlib.Tactic

/-! # Weighted bare planar field tuples with their original split activities -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal

/-- The native patch estimate leaves one length reserve and one small
per-occurrence reserve on each original child. Both factorials and the independent cutoff are retained at every
positive source order. -/
theorem physicalFieldBarePlanarCutoff_weightedOrderedTupleBound_of_localMass_with_factorial
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (j : Fin 2)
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
    (internal : TorusFirstTreesPlanarInput → ℝ) (hInternal : ∀ P, 0 ≤ internal P)
    {κ s η : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hs₁ : s ≤ 1) (hη : 0 < η)
    (hJet : ∀ i, ‖physicalTorusUVJetFactor G S O j i - 1‖ ≤ 1/2)
    (out : Finset (Fin (2*G.modes))) (hOut : out.Nonempty)
    {n : ℕ} (e : Fin (n+1) → CoefficientRgEdge) (r : ℕ) (owner : Fin (n+1) → Fin (r+1))
    (p : VacuumPlanarTuple T e owner) :
    let f := physicalVacuumNativeLatticeRow S.family S.member O j
    let weight P := Real.exp (κ * Real.sqrt (s * internal P) + 2*η*P.edges.card)
    let A P := (∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P) * ENNReal.ofReal (weight P)
    let fw (x : HexCoord) := (firstIntegrationSpatialWeight (κ * Real.sqrt s) x : ℂ) * f x
    let length (h : PhysicalFieldBarePlanarHistory p.val.1 G.modes) :=
      (∑ v, internal (p.val.1 v)) + physicalFieldBarePlanarLineLength p.val.1 h
    let CE := max 5 (2 * Real.exp 1 / η)
    (∑' h : PhysicalFieldBarePlanarHistory p.val.1 G.modes, ENNReal.ofReal
      ‖(((a ^ (n+1)) * Real.exp (κ * Real.sqrt (s * length h)) : ℝ) : ℂ) *
        physicalFieldBarePlanarCutoffRow D β ξ K.weights G S O e owner p h j out‖) ≤
      ENNReal.ofReal ((out.card.factorial : ℝ) * CE^out.card / (Real.sqrt s)^out.card) *
        (firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support A (vacuumPlanarAbsorbedLine fw) p.val.1 /
          ((r+1).factorial : ℝ≥0∞) / ((n+1).factorial : ℝ≥0∞)) := by
  intro f weight A fw length CE
  let P := p.val.1
  let marks := vacuumLiftedSourceEdge T e p.val.2
  let amp v := vacuumPlanarAllocatedAmplitude D β ξ K.weights (P v) (sourceAllocatedDirections owner marks v)
  let words := vacuumBarePlanarWords P
  let label := firstTreeInputSlotLabel words
  let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun i k =>
    f (torusFirstStepModeCoordinates (label i).1 - torusFirstStepModeCoordinates (label k).1)
  let wave := physicalFieldBarePlanarRetainedWave G S O j ∘ label
  let Cw : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun i k =>
    fw (torusFirstStepModeCoordinates (label i).1 - torusFirstStepModeCoordinates (label k).1)
  let weighted (i : PhysicalFieldBarePlanarHistory P G.modes) :=
    physicalFieldBareWeightedCoordinateMass C Cw (firstTreeInputWordFamily words) (fun l => !(label l).2) wave out i
  let mass := ∑' i, weighted i
  let weight₀ P := Real.exp (κ * Real.sqrt (s * internal P))
  let N := Fintype.card (FirstTreeInputSlot words)
  let Z := (out.card.factorial : ℝ) * CE^out.card / (Real.sqrt s)^out.card
  have hZ : 0 ≤ Z := by unfold Z CE; positivity
  let trees := ∑ t : {t : Finset (ForestPair (Fin (r+1))) // t ∈ wickSpanningTrees},
    ∏ k : Fin r, firstTreeSupportEdge (vacuumPlanarAbsorbedLine fw)
      (P (firstTreeLabelledParent t k)).support (P k.succ).support
  let patch v c := (vacuumPlanarInputPatch L M c (P v)).2.2
  let R v : ℝ := if (P v).isRight then a else 1
  let w v c := (weight (P v) * R v) * vacuumPlanarSplitCoefficient Q K.weights c (P v)
  let det v c := ‖(selectedPatchMatrix (patch v c) K.weights).det‖
  let cost v c := vacuumPlanarPatchGramCost (u := u) (M := m) (patch v c) K.weights B
  have hR (v : Fin (r+1)) : 0 ≤ R v := by unfold R; split <;> positivity
  have hw v c : 0 ≤ w v c := mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hR _)) (vacuumPlanarSplitCoefficient_nonneg Q _ _ _)
  have hcost v c : 0 ≤ cost v c := by unfold cost vacuumPlanarPatchGramCost; positivity
  have hweighted (i : PhysicalFieldBarePlanarHistory P G.modes) : 0 ≤ weighted i := by
    unfold weighted physicalFieldBareWeightedCoordinateMass
    positivity
  have hmass₀ : 0 ≤ mass := tsum_nonneg hweighted
  have hSlots : N = ∑ v, (words v).length := by
    simp only [N, FirstTreeInputSlot, Fintype.card_sigma, Fintype.card_fin]
  have hLengthWord (v) : (words v).length = 2*(P v).edges.card := by
    simp [words, vacuumBarePlanarWords, List.length_flatMap, Nat.mul_comm]
  have hWeightProd : (∏ v, weight (P v)) =
      (∏ v, weight₀ (P v)) * Real.exp (η*N) := by
    unfold weight weight₀
    simp only [Real.exp_add, Finset.prod_mul_distrib]
    rw [← Real.exp_sum, ← Finset.mul_sum, hSlots, Nat.cast_sum]
    congr 3
    rw [← Real.exp_sum, Finset.mul_sum]
    apply congrArg Real.exp
    apply Finset.sum_congr rfl
    intro v _
    rw [hLengthWord, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have htree (tag : Fin (r+1) → Bool) :
      ENNReal.ofReal (mass * (Z * Real.exp (η*N))⁻¹) *
          (∏ v, ENNReal.ofReal (det v (tag v))) ≤
      (∏ v, ENNReal.ofReal (cost v (tag v))) * trees := by
    have h := physicalFieldBarePlanar_weightedCountedPatchMass_le_with_factorial G S O j K hK
      u W B hGram L M tag P m hm hlocal hmass hJet out hOut fw hs hs₁ hη
    have hPos : 0 < Z * Real.exp (η*N) := by unfold Z CE; positivity
    let factor := Z * Real.exp (η*N)
    have hBound :
        ENNReal.ofReal (mass * ∏ v, det v (tag v)) ≤
          ENNReal.ofReal (∏ v, cost v (tag v)) * trees * ENNReal.ofReal factor := h
    have hInv : 0 ≤ factor⁻¹ := inv_nonneg.mpr hPos.le
    calc
      _ = ENNReal.ofReal (mass * ∏ v, det v (tag v)) * (ENNReal.ofReal factor)⁻¹ := by
        rw [← ENNReal.ofReal_inv_of_pos hPos,
          ← ENNReal.ofReal_prod_of_nonneg (fun v _ => norm_nonneg ((selectedPatchMatrix
            (patch v (tag v)) K.weights).det)),
          ← ENNReal.ofReal_mul (mul_nonneg hmass₀ hInv),
          ← ENNReal.ofReal_mul (mul_nonneg hmass₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _))]
        congr 1
        ring
      _ ≤ _ := by
        have hr := mul_le_mul_of_nonneg_right hBound (show 0 ≤ (ENNReal.ofReal factor)⁻¹ from bot_le)
        rw [mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hPos).ne'
          ENNReal.ofReal_ne_top, mul_one] at hr
        rwa [ENNReal.ofReal_prod_of_nonneg (fun v _ => hcost v (tag v))] at hr
  have hcancel (v : Fin (r+1)) (c : Bool) :
      ENNReal.ofReal (det v c) * (ENNReal.ofReal (w v c) / ENNReal.ofReal (det v c)) =
        ENNReal.ofReal (w v c) := by
    by_cases hz : vacuumPlanarSplitCoefficient Q K.weights c (P v) = 0
    · simp [w,hz]
    · have hd : 0 < det v c := norm_pos_iff.mpr (hdet (P v) c hz)
      rw [← ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_mul hd.le,
        mul_div_cancel₀ (w v c) hd.ne']
  have hprod := ennreal_mul_prod_split_le (ENNReal.ofReal (mass * (Z * Real.exp (η*N))⁻¹)) trees
    (fun v c => ENNReal.ofReal (w v c)) (fun v c => ENNReal.ofReal (det v c))
    (fun v c => ENNReal.ofReal (cost v c)) htree hcancel
  have hactivity (v : Fin (r+1)) (c : Bool) :
      ENNReal.ofReal (w v c) / ENNReal.ofReal (det v c) * ENNReal.ofReal (cost v c) =
        vacuumPlanarSplitActivity Q K.weights L M B u m a c (P v) * ENNReal.ofReal (weight (P v)) := by
    by_cases hz : det v c = 0
    · have hc : vacuumPlanarSplitCoefficient Q K.weights c (P v) = 0 := by
        by_contra hh
        exact (hdet _ _ hh) (norm_eq_zero.mp hz)
      simp [w, hc, vacuumPlanarSplitActivity]
    · have hd : 0 < det v c := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      rw [← ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_mul (div_nonneg (hw v c) hd.le)]
      let coeff := vacuumPlanarSplitCoefficient Q K.weights c (P v)
      have hcost₀ : 0 ≤ (R v * coeff) / det v c * cost v c :=
        mul_nonneg (div_nonneg (mul_nonneg (hR _) (vacuumPlanarSplitCoefficient_nonneg Q _ _ _)) hd.le)
          (hcost _ _)
      change ENNReal.ofReal ((weight (P v) * R v * coeff) / det v c * cost v c) =
        ENNReal.ofReal ((R v * coeff) / det v c * cost v c) * ENNReal.ofReal (weight (P v))
      rw [← ENNReal.ofReal_mul hcost₀]
      congr 1
      ring
  have hAeq (v : Fin (r+1)) :
      (∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c (P v) * ENNReal.ofReal (weight (P v))) =
        A (P v) := by unfold A; exact (Finset.sum_mul ..).symm
  simp_rw [hactivity, hAeq] at hprod
  let U := ∏ v, weight₀ (P v)
  have hU : 0 ≤ U := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hamps : (U * Real.exp (η*N)) * (a ^ (n+1) * (∏ v, ‖amp v‖)) ≤ ∏ v, ∑ c, w v c := by
    change (∏ v, weight₀ (P v)) * Real.exp (η*N) * _ ≤ _
    rw [← hWeightProd]
    have hProdWeight : 0 ≤ ∏ v, weight (P v) := Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)
    have hsmall := vacuumPlanar_orderedAmplitude_prod_le_of_freeReserve D β ξ K.weights P owner marks ha ha₁
    have hs := (le_div_iff₀ (pow_pos ha _)).mp hsmall
    rw [mul_comm] at hs
    have hA (v : Fin (r+1)) :
        R v * ‖amp v‖ ≤ R v * ∑ c, vacuumPlanarSplitCoefficient Q K.weights c (P v) :=
      mul_le_mul_of_nonneg_left
        (vacuumPlanar_allocatedAmplitude_norm_le_sum_split Q K.weights (P v)
          (sourceAllocatedDirections owner marks v)) (hR v)
    calc
      _ ≤ (∏ v, weight (P v)) * ∏ v, R v * ∑ c, vacuumPlanarSplitCoefficient Q K.weights c (P v) :=
        mul_le_mul_of_nonneg_left (hs.trans (Finset.prod_le_prod₀
          (fun v _ => mul_nonneg (hR v) (norm_nonneg _)) (fun v _ => hA v))) hProdWeight
      _ = _ := by
        unfold w
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro v _
        rw [← Finset.mul_sum, mul_assoc]
  let entry (i : PhysicalFieldBarePlanarHistory P G.modes) :=
    torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily words)
      (fun l => !(label l).2) id id wave out i
  have hline (i : PhysicalFieldBarePlanarHistory P G.modes) :
      Real.exp (κ * Real.sqrt (s * length i)) * ‖entry i‖ ≤ U * weighted i := by
    have h := physicalFieldBarePlanar_lineLength_weight_le_weightedCoordinateMass P i f hκ hs.le (physicalFieldBarePlanarRetainedWave G S O j) out
    have hsum := vacuumPlanar_sqrt_sum_le (Finset.univ : Finset (Fin (r+1)))
      (fun v => s * internal (P v)) (fun v => mul_nonneg hs.le (hInternal _))
    rw [← Finset.mul_sum] at hsum
    have hlen : 0 ≤ s * physicalFieldBarePlanarLineLength P i := by
      exact mul_nonneg hs.le (physicalFieldBarePlanarLineLength_nonneg P i)
    let A := Real.exp (κ * Real.sqrt (s * physicalFieldBarePlanarLineLength P i))
    have hexp : Real.exp (κ * Real.sqrt (s * length i)) ≤ U * A := by
      unfold A U weight₀
      rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, ← mul_add]
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hκ
      unfold length
      rw [mul_add]
      exact (vacuumPlanar_sqrt_add_le (mul_nonneg hs.le (Finset.sum_nonneg fun v _ => hInternal _)) hlen).trans
        (add_le_add_left hsum _)
    exact ((mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans_eq (mul_assoc _ _ _)).trans
      (mul_le_mul_of_nonneg_left h hU)
  let fac : ℝ := ((n+1).factorial : ℝ)⁻¹ * (((r+1).factorial : ℝ)⁻¹)
  let amps : ℝ := U * (a ^ (n+1) * ∏ v, ‖amp v‖)
  have hnorm (i : PhysicalFieldBarePlanarHistory P G.modes) :
      ‖(((a ^ (n+1)) * Real.exp (κ * Real.sqrt (s * length i)) : ℝ) : ℂ) *
        physicalFieldBarePlanarCutoffRow D β ξ K.weights G S O e owner p i j out‖ ≤
        (amps * fac) * weighted i := by
    change ‖(((a^(n+1)) * Real.exp (κ * Real.sqrt (s * length i)) : ℝ) : ℂ) *
      (((Nat.factorial (n+1) : ℕ) : ℂ)⁻¹ * (((r+1).factorial : ℕ) : ℂ)⁻¹ * (∏ v, amp v) * entry i)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [norm_mul, norm_inv, Complex.norm_natCast, norm_prod]
    have hnonneg : 0 ≤ a^(n+1) * fac * ∏ v, ‖amp v‖ := by unfold fac; positivity
    refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left (hline i) hnonneg).trans_eq ?_)
    · unfold fac
      ring
    · unfold amps
      ring
  have hsum :
      (∑' i : PhysicalFieldBarePlanarHistory P G.modes, ENNReal.ofReal ((amps * fac) * weighted i)) =
        ENNReal.ofReal (amps * fac) * ENNReal.ofReal mass := by
    have hnonneg : 0 ≤ amps * fac := by unfold amps fac; positivity
    simp_rw [ENNReal.ofReal_mul hnonneg, ENNReal.tsum_mul_left]
    congr 1
    rw [show mass = ∑ i : PhysicalFieldBarePlanarHistory P G.modes, weighted i from tsum_fintype _, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hweighted i)]
  refine (ENNReal.tsum_le_tsum (fun i => ENNReal.ofReal_le_ofReal (hnorm i))).trans ?_
  rw [hsum]
  have hfac : ENNReal.ofReal fac =
      ((r+1).factorial : ℝ≥0∞)⁻¹ * ((n+1).factorial : ℝ≥0∞)⁻¹ := by
    unfold fac
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (n+1).factorial),
      ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (r+1).factorial)]
    simp only [ENNReal.ofReal_natCast,mul_comm]
  have hA₀ : 0 ≤ amps := by unfold amps; positivity
  rw [ENNReal.ofReal_mul hA₀]
  have hpos : 0 < Z * Real.exp (η*N) := by unfold Z CE; positivity
  have hmul :
      ENNReal.ofReal mass * ENNReal.ofReal amps =
        ENNReal.ofReal Z *
          (ENNReal.ofReal (mass * (Z * Real.exp (η*N))⁻¹) * ENNReal.ofReal (Real.exp (η*N) * amps)) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hmass₀ (inv_nonneg.mpr hpos.le)),
      ← ENNReal.ofReal_mul hZ, ← ENNReal.ofReal_mul hmass₀]
    congr 1
    field_simp
    have hz : Z ≠ 0 := by unfold Z CE; positivity
    exact (mul_div_cancel_right₀ (mass * amps) hz).symm
  have hamps' : Real.exp (η*N) * amps ≤ ∏ v, ∑ c, w v c := by
    unfold amps
    calc
      _ = (U * Real.exp (η*N)) * (a^(n+1) * ∏ v, ‖amp v‖) := by ring
      _ ≤ _ := hamps
  calc
    _ = (ENNReal.ofReal mass * ENNReal.ofReal amps) * ENNReal.ofReal fac := by ac_rfl
    _ ≤ ENNReal.ofReal Z *
        ((ENNReal.ofReal (mass * (Z * Real.exp (η*N))⁻¹) *
          ENNReal.ofReal (∏ v, ∑ c, w v c)) * (((r+1).factorial : ℝ≥0∞)⁻¹ * ((n+1).factorial : ℝ≥0∞)⁻¹)) := by
      rw [hmul, mul_assoc,hfac]
      apply mul_le_mul_of_nonneg_left _ bot_le
      exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hamps')) le_rfl
    _ ≤ _ := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun v _ => Finset.sum_nonneg fun c _ => hw v c)]
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => hw _ c)]
      change _ ≤ ENNReal.ofReal Z *
        (firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support A
          (vacuumPlanarAbsorbedLine fw) P / ((r+1).factorial : ℝ≥0∞) /
          ((n+1).factorial : ℝ≥0∞))
      simp only [div_eq_mul_inv,mul_assoc]
      rw [← mul_assoc (ENNReal.ofReal (mass * (Z * Real.exp (η*N))⁻¹))]
      apply mul_le_mul_of_nonneg_left _ bot_le
      apply mul_le_mul_of_nonneg_right _ bot_le
      have hp : (∏ v, A (P v)) * trees =
          firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support A (vacuumPlanarAbsorbedLine fw) P := by
        unfold trees firstTreePatternTupleWeight firstTreePatternUnrootedTerm
        rw [Finset.mul_sum]
      rw [← hp]
      exact hprod

end TiltedIsing.Impl.RG.Packet3

