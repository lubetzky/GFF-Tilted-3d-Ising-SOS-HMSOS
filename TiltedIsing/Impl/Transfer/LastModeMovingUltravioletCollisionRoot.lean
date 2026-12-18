-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCollisionTuple
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarDensity
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedLift

/-! # The physical mass of colliding planar ultraviolet lifts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers
open scoped Classical ENNReal

/-- Colliding lifts of one regular labelled vacuum tuple, rooted at an
actual input of the lift, pay the winding factor in the original planar
root weights and with the original factorial (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_collidingLabelledRoot_le_of_patchDet
    (F : DressedDispersionSourceFastFamily) :
    ∀ (a Cg : ℝ), 0 ≤ a →
    ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      {T : RGTorusShape} (_hT : T ∈ A.tori)
      {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
      (p : Fin (m + 1) → FirstTreeCanonicalInput)
      (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex)),
    (∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) →
    ∀ (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
    ∀ {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁) (a₁ : ι),
      D.weights = cut.cutoff.weights →
      (∀ x, D.covariance.kernel a₁ x = dressedSourceFastSpatialMatrixElement F z x) →
      2 * a ≤ C₁.rowExponent →
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    let w := cut.cutoff.weights
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let coeff v := firstTreeCanonicalInputCoefficient Q w y (p v)
    (∀ v, firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (p v) ≠ 0 →
      (selectedPatchMatrix (patch v) w).det ≠ 0) →
    ∀ (root : Fin (m + 1)) (x : HexCoord),
    let G := rgPeriodLattice T.basis
    let qx := QuotientAddGroup.mk' G
    let cells := (rgPlanarPatternSupportFinset (p root).1).image Prod.fst
    qx x ∈ cells.image qx →
    let RootedLift := {Z : Fin (m + 1) → G //
      x ∈ @Finset.image HexCoord HexCoord (fun u v => Classical.propDecidable (u = v))
        (fun v => v + (Z root).val) cells}
    let pZ (Z : RootedLift) : FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
      ⟨m, fun i => firstBulkInputTranslation (Z.val i).val (p i)⟩
    let Colliding := {Z : RootedLift // ¬ Set.InjOn qx (witnessFirstStepPlanarVacuumCells (pZ Z) : Set HexCoord)}
    let Γ := torusFirstStepModePeriodLattice T
    let support v := (firstTreePatchSupport (patch v)).image (quotientHex Γ)
    let edge := lastMode_movingVacuumSupportEdge D Γ
    ∀ (c₀ η : ℝ), 0 < c₀ → 0 ≤ η →
    let B₀ := max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
    let budget v := lastMode_movingVacuumNodeBudget (patch v) (coeff v) (K v).det c₀ B₀ (2 * a + η)
    let planar (Z : Colliding) := lastMode_movingPlanarVacuumRootTerm Q L M D a₁ x (pZ Z.val)
    (∑' Z, ENNReal.ofReal ‖planar Z‖) ≤
      ENNReal.ofReal (Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))) *
        firstTreePatternTupleWeight support (fun v => ENNReal.ofReal (budget v))
          (fun u v => 2 * edge u v) id / ((m + 1).factorial : ℝ≥0∞) := by
  intro a Cg ha Ξ _ A T hT β hβ ξ hξ Q m L M p hi hsmall cut y hy₀ hy₁ hy₂ z
    ι C₁ D a₁ hweight hkernel hExpo n patch w ST K coeff hdetP root x G qx cells hx RootedLift
    pZ Colliding Γ support edge c₀ η hc₀ hη B₀ budget planar
  let words := firstTreePatchWord n
  let label := firstTreeInputSlotLabel words
  let idx := firstTreePatchSlotIndex n
  let role := firstTreeChoiceRole (fun j => (label j).2) Finset.univ
  let counts := lastMode_movingVacuum_fullChoice_roleCounts n
  let q := firstTreeRoleCount role .fastBlack
  let hbal := counts.1
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words) (firstTreeBalancedRoleEnum role hbal)
  let vacuum := cast (congrArg (fun t => GaussianOccurrenceFamily (Fin (m + 1)) (q + q + t)) counts.2.1) f
  let trees : Finset (Finset (ForestPair (Fin (m + 1)))) := wickSpanningTrees
  let histories (S : Finset (ForestPair (Fin (m + 1)))) :=
    compatibleContractionHistories S.toList vacuum.blackVertex vacuum.whiteVertex
  let rows i := idx (firstTreeRoleBlackSlot role hbal i)
  let columns j := idx (firstTreeRoleWhiteSlot role hbal j)
  let cov (Z : Colliding) := firstStepFamilyPatchCovariance
    (fun v => (patch v).translate (Z.val.val v).val) D a₁
  let factorP := ∏ v, firstTreeCanonicalWordPhase L M (p v) *
      (firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (p v) /
        (selectedPatchMatrix (patch v) w).det)
  let termP (S : Finset (ForestPair (Fin (m + 1)))) (h : ContractionHistory q S.toList.length)
      (Z : Colliding) :=
    factorP * torusFirstStepBBFCoordinateSummand (d := 0) vacuum ((cov Z).submatrix rows columns) Fin.elim0 ∅ S h Fin.elim0
  have hxMem (Z : Colliding) : x ∈ witnessFirstStepPlanarVacuumCells (pZ Z.val) := by
    change x ∈ witnessFirstStepPlanarVacuumCells ⟨m, fun i => firstBulkInputTranslation (Z.val.val i).val (p i)⟩
    rw [lastMode_movingVacuumCells_independentTranslation]
    obtain ⟨v, hv, hvx⟩ := (@Finset.mem_image HexCoord HexCoord
      (fun u v => Classical.propDecidable (u = v)) _ _ _).mp Z.val.property
    exact Finset.mem_biUnion.mpr ⟨root, Finset.mem_univ root, Finset.mem_image.mpr ⟨v, hv, hvx⟩⟩
  have hplanar (Z : Colliding) :
      planar Z = (∑ S ∈ trees, ∑ h ∈ histories S, termP S h Z) /
        ((m + 1).factorial : ℂ) / ((witnessFirstStepPlanarVacuumCells (pZ Z.val)).card : ℂ) := by
    have hbbf := lastMode_movingPlanarVacuumRootTerm_lift_eq_bbfSum_of_patchDet Q L M D a₁ x ⟨m, p⟩
      (fun v => (Z.val.val v).val) (pZ Z.val).2
      (fun v => firstBulkTranslatePattern_set _ (p v).1) (fun _ => rfl) (hxMem Z)
      (fun v hv => by simpa only [hweight] using hdetP v (by simpa only [hweight] using hv))
    have hexp := (lastMode_movingVacuum_canonicalBBF_eq_fullHistories (d := 0) n (cov Z) idx idx
      (fun _ => 0)).2.2
    unfold planar
    rw [hbbf, hexp]
    simp only [termP, ← Finset.mul_sum]
    rw [hweight]
    rfl
  obtain ⟨_, _, hcmp⟩ := lastMode_movingVacuum_collidingTuple_le_of_matchedKernel F a Cg ha
    A hT Q L M p hi hsmall cut y hy₀ hy₁ hy₂ z D a₁ hweight hkernel hExpo root x hx
  have hcov (Z : Colliding) :
      (cov Z).submatrix rows columns = fun i j =>
        ∑ l, selectedPatchMatrix (patch ((firstTreePatchEnum n) (columns j)).1) w l
            ((firstTreePatchEnum n) (columns j)).2 *
          dressedSourceFastSpatialMatrixElement F z
            (torusFirstStepModeCoordinates
              (((patch ((firstTreePatchEnum n) (rows i)).1).white ((firstTreePatchEnum n) (rows i)).2 +
                (Z.val.val ((firstTreePatchEnum n) (rows i)).1).val) -
               ((patch ((firstTreePatchEnum n) (columns j)).1).black l +
                (Z.val.val ((firstTreePatchEnum n) (columns j)).1).val))) := by
    ext i j
    exact (lastMode_movingPlanarVacuum_liftedCovariance_apply patch (fun v => (Z.val.val v).val) D a₁
      (dressedSourceFastSpatialMatrixElement F z) hkernel (rows i) (columns j)).trans (by rw [hweight])
  have hterms := hcmp c₀ η hc₀ hη
  have hterms' :
      (∀ S ∈ trees, ∀ h ∈ histories S, Summable (fun Z : Colliding => ‖termP S h Z‖)) ∧
      ENNReal.ofReal (∑ S ∈ trees, ∑ h ∈ histories S, ∑' Z, ‖termP S h Z‖) ≤
        ENNReal.ofReal (Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))) *
          firstTreePatternTupleWeight support (fun v => ENNReal.ofReal (budget v))
            (fun u v => 2 * edge u v) id := by
    simp only [termP, hcov]
    exact hterms
  have hrow (Z : Colliding) : ENNReal.ofReal ‖planar Z‖ ≤
      ENNReal.ofReal (∑ S ∈ trees, ∑ h ∈ histories S, ‖termP S h Z‖) /
        ((m + 1).factorial : ℝ≥0∞) := by
    have hcard : 1 ≤ ((witnessFirstStepPlanarVacuumCells (pZ Z.val)).card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨x, hxMem Z⟩)
    rw [hplanar, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    refine (ENNReal.ofReal_le_ofReal (div_le_self (by positivity) hcard)).trans ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
    apply ENNReal.div_le_div_right
    apply ENNReal.ofReal_le_ofReal
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => norm_sum_le _ _)
  refine (ENNReal.tsum_le_tsum hrow).trans ?_
  let mass (Z : Colliding) := ENNReal.ofReal (∑ S ∈ trees, ∑ h ∈ histories S, ‖termP S h Z‖)
  let denominator : ℝ≥0∞ := (m + 1).factorial
  have he : (∑' Z, mass Z / denominator) = (∑' Z, mass Z) / denominator := by
    simp only [div_eq_mul_inv]
    exact ENNReal.tsum_mul_right
  change (∑' Z, mass Z / denominator) ≤ _ / denominator
  rw [he]
  apply ENNReal.div_le_div_right
  unfold mass
  refine le_trans ?_ hterms'.2
  have hs : Summable (fun Z : Colliding => ∑ S ∈ trees, ∑ h ∈ histories S, ‖termP S h Z‖) :=
    summable_sum fun S hS => summable_sum fun h hh => hterms'.1 S hS h hh
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs,
    Summable.tsum_finsetSum (fun S hS => summable_sum fun h hh => hterms'.1 S hS h hh)]
  apply ENNReal.ofReal_le_ofReal
  exact Finset.sum_le_sum fun S hS => le_of_eq (Summable.tsum_finsetSum (fun h hh => hterms'.1 S hS h hh))

end TiltedIsing.Impl.Transfer
