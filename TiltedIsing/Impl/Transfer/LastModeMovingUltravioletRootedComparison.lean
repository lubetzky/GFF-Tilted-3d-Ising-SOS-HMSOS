-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletEmbeddedTuple
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarDensity
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedLift
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalBBF

/-! # Comparison of one rooted moving ultraviolet tuple -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers
open scoped Classical ENNReal

/-- Compare the physical vacuum root coefficient of one labelled tuple
with its embedded planar root terms. Both sides have the original log
factorial and share the same root normalization because the lift is
injective on the full footprint (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_labelledRoot_le_of_patchDet_and_fastBounds
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast) :
    let Cg := 3 * (Cfast + 1)
    ∀ a : ℝ, 0 < a → a ≤ a₀ →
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
      (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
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
    (∀ v, coeff v ≠ 0 → (K v).det ≠ 0) →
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
    let Embedded := {Z : RootedLift // Set.InjOn qx (witnessFirstStepPlanarVacuumCells (pZ Z) : Set HexCoord)}
    let tp := torusFirstStepCanonicalTupleProject T ⟨m, p⟩ hi
    let rootCard := (witnessFirstStepVacuumCells tp).card
    let Γ := torusFirstStepModePeriodLattice T
    let support v := (firstTreePatchSupport (patch v)).image (quotientHex Γ)
    let edge := lastMode_movingVacuumSupportEdge D Γ
    ∀ (d : ℕ) (out : Fin (2 * d) → QuotientHexVertex G) (rB rW c₀ η : ℝ), 0 < c₀ → 0 < η →
    let B₀ := max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
    let budget v := lastMode_movingVacuumNodeBudget (patch v) (coeff v) (K v).det c₀ B₀ (2 * a + η)
    let torus := (monomialBasis d).coord ∅ (gaussianCovarianceJointCumulant
      (witnessMovingPhysicalSiteCovariance T F z y)
      (fun v => torusFirstTreesPhysicalSiteInput cut y rB rW out
        (torusFirstTrees_projectPlanarPattern T (p v).1 (hi v))
        ((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * coeff v))) /
        ((m + 1).factorial : ℂ) / (rootCard : ℂ)
    let planar (Z : Embedded) := lastMode_movingPlanarVacuumRootTerm Q L M D a₁ x (pZ Z.val)
    Summable planar ∧ ENNReal.ofReal ‖torus - ∑' Z, planar Z‖ ≤
      ENNReal.ofReal ((C₀ * (2 / η ^ 2) + 1) *
        Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))) *
        firstTreePatternTupleWeight support (fun v => ENNReal.ofReal (budget v))
          (fun u v => 2 * edge u v) id / ((m + 1).factorial : ℝ≥0∞) := by
  intro Cg
  have hC₀ := hfast.column_pos
  have hcompare := lastMode_movingVacuum_embeddedTuple_le_of_matchedKernel_and_fastBounds F hfast
  intro a ha haa Ξ _ A T hT β hβ ξ hξ Q m L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    ι C₁ D a₁ hweight hkernel hExpo n patch w ST K coeff hdetT hdetP root x G qx cells hx RootedLift
    pZ Embedded tp rootCard Γ support edge d out rB rW c₀ η hc₀ hη B₀ budget torus planar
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
  let CT := torusFirstTreesSelectedCovariance K (witnessMovingPhysicalPatchCovariance ST F z y)
  let rows i := idx (firstTreeRoleBlackSlot role hbal i)
  let columns j := idx (firstTreeRoleWhiteSlot role hbal j)
  let cov (Z : Embedded) := firstStepFamilyPatchCovariance
    (fun v => (patch v).translate (Z.val.val v).val) D a₁
  let factorT := ∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
      (((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * coeff v) / (K v).det)
  let factorP := ∏ v, firstTreeCanonicalWordPhase L M (p v) *
      (firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (p v) /
        (selectedPatchMatrix (patch v) w).det)
  let termT (S : Finset (ForestPair (Fin (m + 1)))) (h : ContractionHistory q S.toList.length) :=
    factorT * torusFirstStepBBFCoordinateSummand (d := d) vacuum (CT.submatrix rows columns) Fin.elim0 ∅ S h Fin.elim0
  let termP (S : Finset (ForestPair (Fin (m + 1)))) (h : ContractionHistory q S.toList.length)
      (Z : Embedded) :=
    factorP * torusFirstStepBBFCoordinateSummand (d := 0) vacuum ((cov Z).submatrix rows columns) Fin.elim0 ∅ S h Fin.elim0
  let rootDen := ((m + 1).factorial : ℂ) * (rootCard : ℂ)
  have hcard (Z : Embedded) : (witnessFirstStepPlanarVacuumCells (pZ Z.val)).card = rootCard := by
    have hcells :
        (witnessFirstStepPlanarVacuumCells (pZ Z.val)).image qx = witnessFirstStepVacuumCells tp := by
      rw [witnessFirstStepVacuumCells_project T ⟨m, p⟩ hi]
      rw [lastMode_movingVacuumCells_independentTranslation p (fun v => (Z.val.val v).val)]
      unfold qx
      rw [Finset.biUnion_image]
      conv_rhs => unfold witnessFirstStepPlanarVacuumCells
      simp only [Finset.biUnion_image]
      apply Finset.biUnion_congr rfl
      intro i _
      simp only [Finset.image_image]
      apply Finset.image_congr
      intro u _
      have hz : (QuotientAddGroup.mk' G) (Z.val.val i).val = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr (Z.val.val i).property
      rw [Function.comp_apply, Function.comp_apply, map_add, hz, add_zero]
      rfl
    change (witnessFirstStepPlanarVacuumCells (pZ Z.val)).card = (witnessFirstStepVacuumCells tp).card
    rw [← hcells, Finset.card_image_of_injOn Z.property]
  have hxMem (Z : Embedded) : x ∈ witnessFirstStepPlanarVacuumCells (pZ Z.val) := by
    change x ∈ witnessFirstStepPlanarVacuumCells ⟨m, fun i => firstBulkInputTranslation (Z.val.val i).val (p i)⟩
    rw [lastMode_movingVacuumCells_independentTranslation]
    obtain ⟨v, hv, hvx⟩ := (@Finset.mem_image HexCoord HexCoord
      (fun u v => Classical.propDecidable (u = v)) _ _ _).mp Z.val.property
    exact Finset.mem_biUnion.mpr ⟨root, Finset.mem_univ root, Finset.mem_image.mpr ⟨v, hv, hvx⟩⟩
  have htorus : torus = (∑ S ∈ trees, ∑ h ∈ histories S, termT S h) / rootDen := by
    have hdet (v : Fin (m + 1)) (hne : ((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * coeff v) ≠ 0) :
        (K v).det ≠ 0 := hdetT v (fun hz => hne (by rw [hz, mul_zero]))
    have hbbf := lastMode_movingVacuum_canonicalCoordinate_eq_bbfSum T L M cut F z y rB rW out
      p (fun v => (-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * coeff v) hi hdet
    let e := torusFirstTreesTransformExternal K (torusFirstTreesPhysicalExternalVector ST cut y rB rW out)
    have hexp := (lastMode_movingVacuum_canonicalBBF_eq_fullHistories n CT idx idx (e ∘ label)).2.2
    unfold torus
    rw [hbbf, hexp, div_div]
    simp only [termT, ← Finset.mul_sum]
    rfl
  have hplanar (Z : Embedded) : planar Z = (∑ S ∈ trees, ∑ h ∈ histories S, termP S h Z) / rootDen := by
    have hbbf := lastMode_movingPlanarVacuumRootTerm_lift_eq_bbfSum_of_patchDet Q L M D a₁ x ⟨m, p⟩
      (fun v => (Z.val.val v).val) (pZ Z.val).2
      (fun v => firstBulkTranslatePattern_set _ (p v).1) (fun _ => rfl) (hxMem Z)
      (fun v hv => by simpa only [hweight] using hdetP v (by simpa only [hweight] using hv))
    have hexp := (lastMode_movingVacuum_canonicalBBF_eq_fullHistories (d := 0) n (cov Z) idx idx (fun _ => 0)).2.2
    unfold planar
    rw [hbbf, hexp, hcard, div_div]
    simp only [termP, ← Finset.mul_sum]
    rw [hweight]
    rfl
  obtain ⟨_, _, hcmp⟩ := hcompare a ha haa A hT Q L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    D a₁ hweight hkernel hExpo root x hx
  have hcov (Z : Embedded) :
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
  have hterms := hcmp d c₀ η hc₀ hη
  -- Keep the history weights folded while changing the planar matrix.
  have hterms' :
      (∀ S ∈ trees, ∀ h ∈ histories S, Summable (termP S h)) ∧
      ENNReal.ofReal (∑ S ∈ trees, ∑ h ∈ histories S, ‖termT S h - ∑' Z, termP S h Z‖) ≤
        ENNReal.ofReal ((C₀ * (2 / η ^ 2) + 1) *
          Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))) *
          firstTreePatternTupleWeight support (fun v => ENNReal.ofReal (budget v))
            (fun u v => 2 * edge u v) id := by
    simp only [termT, termP, hcov]
    simpa only [Function.comp_def, Equiv.symm_apply_apply] using hterms
  have hsum : Summable (fun Z => ∑ S ∈ trees, ∑ h ∈ histories S, termP S h Z) :=
    summable_sum fun S hS => summable_sum fun h hh => hterms'.1 S hS h hh
  have hnorm : ENNReal.ofReal ‖(∑ S ∈ trees, ∑ h ∈ histories S, termT S h) -
      ∑' Z, ∑ S ∈ trees, ∑ h ∈ histories S, termP S h Z‖ ≤
      ENNReal.ofReal (∑ S ∈ trees, ∑ h ∈ histories S, ‖termT S h - ∑' Z, termP S h Z‖) := by
    rw [Summable.tsum_finsetSum (fun S hS => summable_sum fun h hh => hterms'.1 S hS h hh)]
    have hinner (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ trees) :
        (∑' Z, ∑ h ∈ histories S, termP S h Z) = ∑ h ∈ histories S, ∑' Z, termP S h Z :=
      Summable.tsum_finsetSum (fun h hh => hterms'.1 S hS h hh)
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_sub_distrib]
    apply ENNReal.ofReal_le_ofReal
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact norm_sum_le _ _
  have hpos : 0 < rootCard := by
    unfold rootCard
    rw [witnessFirstStepVacuumCells_project T ⟨m, p⟩ hi]
    obtain ⟨v, hv, _⟩ := Finset.mem_image.mp hx
    apply Finset.card_pos.mpr
    use qx v
    exact Finset.mem_image.mpr ⟨v, by
      unfold witnessFirstStepPlanarVacuumCells
      rw [Finset.biUnion_image]
      exact Finset.mem_biUnion.mpr ⟨root, Finset.mem_univ root, hv⟩, rfl⟩
  have hpositive : 0 < ((m + 1).factorial : ℝ) * (rootCard : ℝ) :=
    mul_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast hpos)
  refine ⟨hsum.div_const rootDen |>.congr (fun Z => (hplanar Z).symm), ?_⟩
  simp only [hplanar, htorus, tsum_div_const, ← sub_div, norm_div, rootDen, norm_mul, Complex.norm_natCast]
  rw [ENNReal.ofReal_div_of_pos hpositive]
  refine (ENNReal.div_le_div_right (hnorm.trans hterms'.2) _).trans ?_
  refine ENNReal.div_le_div_left ?_ _
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  exact le_mul_of_one_le_right bot_le (by exact_mod_cast hpos)

end TiltedIsing.Impl.Transfer
