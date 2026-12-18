-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedComparison
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedFibre
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalBudget
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedCount
public import TiltedIsing.Impl.RG.TorusFirstStepImageInputCoefficient
import TiltedIsing.Impl.RG.FirstTreesVertexWeights

/-! # The regular moving ultraviolet fibre comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann Filter
open scoped Classical ENNReal Topology

private theorem tupleWeight_mono_activity {J X : Type*} {m : ℕ}
    (support : J → Finset X) (A B : J → ℝ≥0∞) (edge : X → X → ℝ≥0∞)
    (p : Fin (m + 1) → J) (h : ∀ j, A j ≤ B j) :
    firstTreePatternTupleWeight support A edge p ≤ firstTreePatternTupleWeight support B edge p := by
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod (fun j _ => h (p j))) bot_le

private theorem tupleWeight_sum_labels {X : Type*} {m : ℕ}
    (support : Fin (m + 1) → Finset X) (A : Fin (m + 1) → Bool → ℝ≥0∞)
    (edge : X → X → ℝ≥0∞) :
    (∑ b : Fin (m + 1) → Bool,
      firstTreePatternTupleWeight support (fun v => A v (b v)) edge id) =
        firstTreePatternTupleWeight support (fun v => ∑ b, A v b) edge id := by
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro tree _
  simp only [id_eq, ← Finset.sum_mul, Fintype.prod_sum]

/-- The torus rooted vacuum contribution of one regular tuple differs
from the sum over its actual embedded planar fibre by the winding rate.
The activity on a projected input is the sum of its thin and fat size
envelopes, whose coefficients use the same patches as the BBF expansion
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_regularFibre_uniform_of_fastBounds
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₁ : FirstStepFamilyConstants)
    (a₀ C₀ Cfast : ℝ) (ha₀ : 0 < a₀) (hC₀ : 0 < C₀) (hCfast : 0 ≤ Cfast) :
    ∃ L : ℕ+, ∃ matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching, ∃ a B K₀ : ℝ, 0 < a ∧ 0 < B ∧ 1 ≤ K₀ ∧
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (w : LiquidHoneycombWeights), pressure ≤ freeDimerPressure w →
      ∀ (F : DressedDispersionSourceFastFamily)
      (_ : LastModeMovingFastBounds F a₀ C₀ Cfast)
      {ι : Type*} (D : FirstStepFamilyData ι C₁),
      D.weights = w →
      let M := matching w
      ∀ {T : RGTorusShape} (hT : T ∈ A.tori)
      {m : ℕ} (P : Fin (m + 1) → RGPlanarPattern)
      (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset (P v) : Set HexVertex)),
      (∀ v, (rgPlanarPatternSize (P v) : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) →
      (∀ v, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (P v)) : Set HexCoord)) →
      (∀ v, (rgTorusPatternSize (torusFirstTrees_projectPlanarPattern T (P v) (hi v)) : ℝ) <
        A.cstar * (T.scale : ℝ)) →
      ∀ (cut : TorusFirstStepCutoff), cut.cutoff.weights = w →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
        (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ (member : ι), (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement F z x) →
      ∀ (root : Fin (m + 1)) (x : HexCoord),
      let G := rgPeriodLattice T.basis
      let qx := QuotientAddGroup.mk' G
      let cells := (rgPlanarPatternSupportFinset (P root)).image Prod.fst
      qx x ∈ cells.image qx →
      Summable (lastMode_movingPlanarVacuumRootTerm Q L M D member x) →
      ∀ {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex G) (c : ℝ),
      let P' v := torusFirstTrees_projectPlanarPattern T (P v) (hi v)
      let t : FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅) := ⟨m, fun v => .inl (P' v)⟩
      let E := torusFirstStep_canonicalTupleFibreEquiv T m (fun v => .inl (P' v))
      let Embedded (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
        x ∈ witnessFirstStepPlanarVacuumCells i ∧
          Set.InjOn qx (witnessFirstStepPlanarVacuumCells i : Set HexCoord)
      let planar := ∑' g : {g // Embedded (E g).val},
        lastMode_movingPlanarVacuumRootTerm Q L M D member x (E g.val).val
      let X v coef := torusFirstTreesPhysicalSiteInput cut y
        (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1) out (P' v) coef
      let coef v := torusFirstTreesPatchInputSign (P' v) *
        torusFirstTreesInputBaseScalar A β ξ hT w y (t.2 v) *
          torusFirstTreesInputSourceFactor (fun _ => 0) (t.2 v)
      let torus := grassmannScalarPart d
        (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T F z y)
          (fun v => X v (coef v))) / ((m + 1).factorial : ℂ) /
        ((witnessFirstStepVacuumCells t).card : ℂ)
      let Γ := torusFirstStepModePeriodLattice T
      let support (p : RGPlanarPattern) := ((rgPlanarPatternSupportFinset p).image
        firstTreePatchVertexEquiv).image (quotientHex Γ)
      let activity := lastMode_movingVacuumActiveActivity Q K₀ pressure
      let edge u v := 2 * lastMode_movingVacuumSupportEdge D Γ u v
      ENNReal.ofReal ‖torus - planar‖ ≤
        ENNReal.ofReal (B * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))) *
          firstTreePatternTupleWeight support activity edge P / ((m + 1).factorial : ℝ≥0∞) := by
  let Cg := 3 * (Cfast + 1)
  let c₀ := Real.sqrt (pressure / 16)
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  let B₀ := max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
  let η := pressure / 32
  have hη : 0 < η := by dsimp only [η]; positivity
  let a := min a₀ (min (C₁.rowExponent / 2) (pressure / 64))
  have ha : 0 < a := lt_min ha₀ (lt_min (by linarith [C₁.rowExponent_pos]) (by positivity))
  have haa : a ≤ a₀ := min_le_left _ _
  have hexp : 2 * a ≤ C₁.rowExponent := by
    have he : a ≤ C₁.rowExponent / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hreserve : 2 * a + η ≤ pressure / 16 := by
    have he : a ≤ pressure / 64 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [η]
    linarith
  let B := C₀ * (2 / η ^ 2) + 1
  obtain ⟨L, K₀, hK₀, matching, hbudget⟩ :=
    lastMode_movingVacuum_canonicalBudget_uniform_of_pressureFloor
      A hexistence hparity pressure hp B₀ (le_max_left _ _)
  refine ⟨L, matching, a, B, K₀, ha, by dsimp only [B]; positivity, hK₀, ?_⟩
  filter_upwards [hbudget] with β hbudget
  intro hβ ξ hξ Q w hpressure F hfast ι D hweights M T hT m P hi hsmall hchart hcstar cut hcut y hy₀ hy₁ hy₂ z hbare
    member hkernel root x G qx cells hx hplanar d out c P' t E Embedded planar X coef torus Γ support activity edge
  have hcompare := lastMode_movingVacuum_labelledRoot_le_of_patchDet_and_fastBounds F hfast
  let Label := Fin (m + 1) → Bool
  let p (b : Label) (v : Fin (m + 1)) : FirstTreeCanonicalInput := (P v, b v)
  let Shift := {Z : Fin (m + 1) → G // x ∈ @Finset.image HexCoord HexCoord
    (fun u v => Classical.propDecidable (u = v)) (fun v => v + (Z root).val) cells}
  let trans (Z : Shift) (b : Label) : FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
    ⟨m, fun v => firstBulkInputTranslation (Z.val v).val (p b v)⟩
  let good (Z : Shift) := Set.InjOn qx (witnessFirstStepPlanarVacuumCells (trans Z (fun _ => false)) : Set HexCoord)
  let Lift := {Z : Shift // good Z}
  let F₀ (g : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
    lastMode_movingPlanarVacuumRootTerm Q L M D member x g
  let partP (b : Label) := ∑' Z : Lift, F₀ (trans Z.val b)
  let labelCoeff (b : Label) v := (-1 : ℂ) ^ rgPlanarPatternSize (P v) *
    firstTreeCanonicalInputCoefficient Q w y (p b v)
  let read (u : Fin (m + 1) → ℂ) := grassmannScalarPart d
      (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T F z y)
        (fun v => X v (u v))) / ((m + 1).factorial : ℂ) / ((witnessFirstStepVacuumCells t).card : ℂ)
  let partT (b : Label) := read (labelCoeff b)
  have hP : planar = ∑ b : Label, partP b := by
    let Shift' := {Z : Fin (m + 1) → G // x ∈ cells.image (fun v => v + (Z root).val)}
    let eS : Shift' ≃ Shift := Equiv.subtypeEquivRight fun Z => by
      have heq : (inferInstance : DecidableEq HexCoord) =
          (fun u v : HexCoord => Classical.propDecidable (u = v)) := Subsingleton.elim _ _
      exact Iff.of_eq (congrArg (fun inst =>
        x ∈ @Finset.image HexCoord HexCoord inst (fun v => v + (Z root).val) cells) heq)
    let trans' (Z : Shift') (b : Label) : FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
      ⟨m, fun v => firstBulkInputTranslation (Z.val v).val (p b v)⟩
    let Lift' := {Z : Shift' // Set.InjOn qx (witnessFirstStepPlanarVacuumCells
      (trans' Z (fun _ => false)) : Set HexCoord)}
    let e : Lift' ≃ Lift := Equiv.subtypeEquiv eS fun Z => Iff.rfl
    have he (Z : Lift') (b : Label) : trans' Z.val b = trans (e Z).val b := rfl
    calc
      planar = ∑ b : Label, ∑' Z : Lift', F₀ (trans' Z.val b) :=
        lastMode_movingPlanarVacuum_regularFibre_eq_sum_lifts_of_summable Q L M D member T hT
          P hsmall hi root x hplanar hx
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b _
        simp only [he, partP]
        exact e.tsum_eq (fun Z : Lift => F₀ (trans Z.val b))
  have hTsplit : torus = ∑ b : Label, partT b := by
    let localCoeff v (b : Bool) := (-1 : ℂ) ^ rgPlanarPatternSize (P v) *
      firstTreeCanonicalInputCoefficient Q w y (P v, b)
    have hcoef (v : Fin (m + 1)) : coef v = ∑ b, localCoeff v b := by
      rw [show (∑ b, localCoeff v b) =
        (-1 : ℂ) ^ rgPlanarPatternSize (P v) *
          ∑ b : Bool, firstTreeCanonicalInputCoefficient Q w y (P v, b) from
            (Finset.mul_sum ..).symm]
      exact torusFirstStepImageTorusBase_projected A T hT (hβ := hβ) (hξ := hξ) Q w y
        (P v) (hchart v) (hi v) (hcstar v)
    have hread (u : Fin (m + 1) → ℂ) : read u = (∏ v, u v) * read (fun _ => 1) := by
      have hsmul v : X v (u v) = u v • X v 1 := by
        simp only [X, torusFirstTreesPhysicalSiteInput, smul_smul, mul_one]
      simp only [read, hsmul, firstTreeCovarianceCumulant_smul_inputs, map_smul, smul_eq_mul,
        mul_div_assoc]
    change read coef = ∑ b : Label, read (labelCoeff b)
    rw [hread coef]
    have hterms : (∑ b : Label, read (labelCoeff b)) =
        ∑ b : Label, (∏ v, labelCoeff b v) * read (fun _ => 1) :=
      Finset.sum_congr rfl fun b _ => hread (labelCoeff b)
    rw [hterms, ← Finset.sum_mul]
    apply congrArg (· * read (fun _ => 1))
    simp only [hcoef]
    exact Fintype.prod_sum localCoeff
  let activityB (v : Fin (m + 1)) (b : Bool) :=
    if b then
      if Q.planarFatPart (P v) = 0 then 0
      else ENNReal.ofReal (Real.exp ((-pressure / 2) * (rgPlanarPatternSize (P v) : ℝ)))
    else firstTreeThinPatternActivity A β K₀ (P v)
  let rate := ENNReal.ofReal (B * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))))
  let fac : ℝ≥0∞ := (m + 1).factorial
  have hpart (b : Label) : ENNReal.ofReal ‖partT b - partP b‖ ≤
      rate * firstTreePatternTupleWeight (support ∘ P) (fun v => activityB v (b v)) edge id / fac := by
    have hlocal v := hbudget hβ ξ hξ Q w hpressure hT (p b v) (hi v) (hsmall v) y hy₀ hy₁ hy₂
      (2 * a + η) hreserve
    have hdetT v := (hlocal v).1
    have hdetP v := (hlocal v).2.1
    have hD : D.weights = cut.cutoff.weights := hweights.trans hcut.symm
    have hcmp := hcompare a ha haa A hT Q L M (p b) hi hsmall cut y hy₀ hy₁ hy₂ z
      hbare D member hD hkernel hexp (by simpa only [hcut] using hdetT)
      (by simpa only [hcut] using hdetP) root x hx d out
      (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1) c₀ η hc₀ hη
    let patch v := (firstTreeCanonicalInputData L M (p b v)).2.2
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p b v) (hi v)
    let K (weights : LiquidHoneycombWeights) v :=
      rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T weights y)
    let budget (weights : LiquidHoneycombWeights) v := ENNReal.ofReal (lastMode_movingVacuumNodeBudget
      (patch v) (firstTreeCanonicalInputCoefficient Q weights y (p b v)) (K weights v).det
      c₀ B₀ (2 * a + η))
    let supportB v := (firstTreePatchSupport (patch v)).image (quotientHex Γ)
    let cT (weights : LiquidHoneycombWeights) := read (fun v =>
      (-1 : ℂ) ^ rgPlanarPatternSize (P v) * firstTreeCanonicalInputCoefficient Q weights y (p b v))
    have hsupport : supportB = support ∘ P := by
      funext v
      change supportB v = support (P v)
      unfold supportB
      rw [show patch v = (firstTreeCanonicalInputData L M (p b v)).2.2 from rfl,
        firstTreeCanonicalInputData_support]
    have hbound : ENNReal.ofReal ‖cT cut.cutoff.weights - partP b‖ ≤
        rate * firstTreePatternTupleWeight supportB (budget cut.cutoff.weights) edge id / fac := hcmp.2
    rw [hcut, hsupport] at hbound
    refine hbound.trans (ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left ?_ bot_le) _)
    apply tupleWeight_mono_activity (support ∘ P) (budget w) (fun v => activityB v (b v)) edge id
    intro v
    have hb : budget w v ≤
        if b v then firstTreeFatPatternActivity A β ξ pressure (P v)
        else firstTreeThinPatternActivity A β K₀ (P v) := (hlocal v).2.2
    by_cases hlabel : b v = true
    · by_cases hactive : Q.planarFatPart (P v) = 0
      · have hzero : firstTreeCanonicalInputCoefficient Q w y (p b v) = 0 := by
          simp [firstTreeCanonicalInputCoefficient, p, hlabel, hactive]
        simp [budget, hzero, lastMode_movingVacuumNodeBudget, activityB, hlabel, hactive]
      · have hfat := Q.planar_fat_support (P v) hactive
        simpa only [activityB, ite_eq_left hlabel, ite_eq_right hactive, firstTreeFatPatternActivity,
          ite_eq_left hfat] using hb
    · simpa only [activityB, ite_eq_right hlabel] using hb
  have htuple : (∑ b : Label,
      firstTreePatternTupleWeight (support ∘ P) (fun v => activityB v (b v)) edge id) =
        firstTreePatternTupleWeight support activity edge P := by
    have he (v : Fin (m + 1)) : (∑ b : Bool, activityB v b) = activity (P v) := by
      simp [activityB, activity, lastMode_movingVacuumActiveActivity, add_comm]
    rw [tupleWeight_sum_labels (support ∘ P) activityB edge, show (fun v => ∑ b, activityB v b) =
      activity ∘ P from funext he]
    rfl
  calc
    _ ≤ ∑ b : Label, ENNReal.ofReal ‖partT b - partP b‖ := by
      rw [hTsplit, hP, ← Finset.sum_sub_distrib, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _ ≤ ∑ b : Label, rate * firstTreePatternTupleWeight (support ∘ P) (fun v => activityB v (b v)) edge id / fac :=
      Finset.sum_le_sum fun b _ => hpart b
    _ = _ := by simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, htuple, rate, fac]

end TiltedIsing.Impl.Transfer
