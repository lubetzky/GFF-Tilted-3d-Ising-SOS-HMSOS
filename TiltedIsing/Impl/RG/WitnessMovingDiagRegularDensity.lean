-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularDensityBound
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedComparison
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedFibre
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalBudget
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedCount
public import TiltedIsing.Impl.RG.TorusFirstStepImageInputCoefficient
public import TiltedIsing.Impl.RG.FirstTreesVertexWeights
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularFibreBound
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedSeries
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarChart
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarUniform
public import TiltedIsing.Impl.RG.FirstTreesPatternConvolution
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularCarrier
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularSum
public import TiltedIsing.Impl.RG.WitnessMovingDiagRootedSeries
import Mathlib.Tactic

/-! # Regular fibre, sum and density on the diagonal slices (port of `...RegularFibreBound`, `...RegularSum`, `...RegularDensityBound`) -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach
open RG Lozenge Dimers Grassmann Filter
open scoped Classical ENNReal Topology

noncomputable section

theorem tupleWeight_mono_activity_cp {J X : Type*} {m : ℕ}
    (support : J → Finset X) (A B : J → ℝ≥0∞) (edge : X → X → ℝ≥0∞)
    (p : Fin (m + 1) → J) (h : ∀ j, A j ≤ B j) :
    firstTreePatternTupleWeight support A edge p ≤ firstTreePatternTupleWeight support B edge p := by
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod (fun j _ => h (p j))) bot_le

theorem tupleWeight_sum_labels_cp {X : Type*} {m : ℕ}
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
theorem lastMode_movingVacuum_regularFibre_uniform_of_fastBounds_diag
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₁ : FirstStepFamilyConstants)
    (a₀ C₀ Cfast : ℝ) (ha₀ : 0 < a₀) (hC₀ : 0 < C₀) (hCfast : 0 ≤ Cfast) :
    ∃ L : ℕ+, ∃ matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching, ∃ a B K₀ : ℝ, 0 < a ∧ 0 < B ∧ 1 ≤ K₀ ∧
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
      (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
      (w : LiquidHoneycombWeights), pressure ≤ freeDimerPressure w →
      ∀ (Fst : DressedDispersionSourceFastFamily)
      (_ : LastModeMovingFastBounds Fst a₀ C₀ Cfast)
      {ι : Type*} (D : FirstStepFamilyData ι C₁),
      D.weights = w →
      let M := matching w
      ∀ {T : RGTorusShape} (hT : T ∈ (F.slice β).tori)
      {m : ℕ} (P : Fin (m + 1) → RGPlanarPattern)
      (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset (P v) : Set HexVertex)),
      (∀ v, (rgPlanarPatternSize (P v) : ℝ) < (18 * (F.slice β).shapeConstant)⁻¹ * (T.scale : ℝ)) →
      (∀ v, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (P v)) : Set HexCoord)) →
      (∀ v, (rgTorusPatternSize (torusFirstTrees_projectPlanarPattern T (P v) (hi v)) : ℝ) <
        (F.slice β).cstar * (T.scale : ℝ)) →
      ∀ (cut : TorusFirstStepCutoff), cut.cutoff.weights = w →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (z : DressedSourceParameter Fst.toSmall.s₀.1 Fst.toSmall.bStar),
        (sourceFastSetup Fst z).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ (member : ι), (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement Fst z x) →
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
        torusFirstTreesInputBaseScalar (F.slice β) β ξ hT w y (t.2 v) *
          torusFirstTreesInputSourceFactor (fun _ => 0) (t.2 v)
      let torus := grassmannScalarPart d
        (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T Fst z y)
          (fun v => X v (coef v))) / ((m + 1).factorial : ℂ) /
        ((witnessFirstStepVacuumCells t).card : ℂ)
      let Γ := torusFirstStepModePeriodLattice T
      let support (p : RGPlanarPattern) := ((rgPlanarPatternSupportFinset p).image
        firstTreePatchVertexEquiv).image (quotientHex Γ)
      let activity := lastMode_movingVacuumActiveActivity Q K₀ pressure
      let edge u v := 2 * lastMode_movingVacuumSupportEdge D Γ u v
      ENNReal.ofReal ‖torus - planar‖ ≤
        ENNReal.ofReal (B * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * (F.slice β).shapeConstant)))) *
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
    lastMode_movingVacuum_canonicalBudget_uniform_of_pressureFloor_diag F hexistence hparity pressure hp B₀ (le_max_left _ _)
  refine ⟨L, matching, a, B, K₀, ha, by dsimp only [B]; positivity, hK₀, ?_⟩
  filter_upwards [hbudget] with β hbudget
  intro hβ ξ hξ Q w hpressure Fst hfast ι D hweights M T hT m P hi hsmall hchart hcstar cut hcut y hy₀ hy₁ hy₂ z hbare
    member hkernel root x G qx cells hx hplanar d out c P' t E Embedded planar X coef torus Γ support activity edge
  have hcompare := lastMode_movingVacuum_labelledRoot_le_of_patchDet_and_fastBounds Fst hfast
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
      (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T Fst z y)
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
      exact torusFirstStepImageTorusBase_projected (F.slice β) T hT (hβ := hβ) (hξ := hξ) Q w y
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
    else firstTreeThinPatternActivity (F.slice β) β K₀ (P v)
  let rate := ENNReal.ofReal (B * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * (F.slice β).shapeConstant))))
  let fac : ℝ≥0∞ := (m + 1).factorial
  have hpart (b : Label) : ENNReal.ofReal ‖partT b - partP b‖ ≤
      rate * firstTreePatternTupleWeight (support ∘ P) (fun v => activityB v (b v)) edge id / fac := by
    have hlocal v := hbudget hβ ξ hξ Q w hpressure hT (p b v) (hi v) (hsmall v) y hy₀ hy₁ hy₂
      (2 * a + η) hreserve
    have hdetT v := (hlocal v).1
    have hdetP v := (hlocal v).2.1
    have hD : D.weights = cut.cutoff.weights := hweights.trans hcut.symm
    have hcmp := hcompare a ha haa (F.slice β) hT Q L M (p b) hi hsmall cut y hy₀ hy₁ hy₂ z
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
    apply tupleWeight_mono_activity_cp (support ∘ P) (budget w) (fun v => activityB v (b v)) edge id
    intro v
    have hb : budget w v ≤
        if b v then firstTreeFatPatternActivity (F.slice β) β ξ pressure (P v)
        else firstTreeThinPatternActivity (F.slice β) β K₀ (P v) := (hlocal v).2.2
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
    rw [tupleWeight_sum_labels_cp (support ∘ P) activityB edge, show (fun v => ∑ b, activityB v b) =
      activity ∘ P from funext he]
    rfl
  calc
    _ ≤ ∑ b : Label, ENNReal.ofReal ‖partT b - partP b‖ := by
      rw [hTsplit, hP, ← Finset.sum_sub_distrib, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _ ≤ ∑ b : Label, rate * firstTreePatternTupleWeight (support ∘ P) (fun v => activityB v (b v)) edge id / fac :=
      Finset.sum_le_sum fun b _ => hpart b
    _ = _ := by simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, htuple, rate, fac]

/-- Sum the regular torus-to-embedded-planar comparison over all ordered
tuples at a physical root. The sum retains the exact logarithmic factorial
and uses a common doubled edge. Its coefficients carry the moving fast
covariance on both sides (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_regularSum_uniform_of_fastBounds_diag
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₁ : FirstStepFamilyConstants)
    (a₀ C₀ Cfast : ℝ) (ha₀ : 0 < a₀) (hC₀ : 0 < C₀) (hCfast : 0 ≤ Cfast) :
    ∃ L : ℕ+, ∃ matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching, ∃ B b a : ℝ, 0 < B ∧ 0 < b ∧ 0 < a ∧
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
      (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
      (Fst : DressedDispersionSourceFastFamily)
      (_ : LastModeMovingFastBounds Fst a₀ C₀ Cfast)
      {ι : Type*} (D : FirstStepFamilyData ι C₁)
      (_ : pressure ≤ freeDimerPressure D.weights),
      let M := matching D.weights
      ∀ {T : RGTorusShape} (hT : T ∈ (F.slice β).tori) (cut : TorusFirstStepCutoff),
      cut.cutoff.weights = D.weights →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (z : DressedSourceParameter Fst.toSmall.s₀.1 Fst.toSmall.bStar),
        (sourceFastSetup Fst z).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ (member : ι), (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement Fst z x) →
      ∀ (x : HexCoord) {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (c : ℝ),
    let G := rgPeriodLattice T.basis
    let qx := QuotientAddGroup.mk' G
    let I := FirstTreeInputTupleIndex (TorusFirstTreesSmallPattern (F.slice β) T)
    let tp (i : I) : FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅) :=
      ⟨i.1, fun v => .inl (i.2 v).val⟩
    let regular (i : I) := ∀ v, (rgTorusPatternSize (i.2 v).val : ℝ) < (18 * (F.slice β).shapeConstant)⁻¹ * (T.scale : ℝ)
    let E (i : I) := torusFirstStep_canonicalTupleFibreEquiv T i.1 (tp i).2
    let embedded (j : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      x ∈ witnessFirstStepPlanarVacuumCells j ∧ Set.InjOn qx (witnessFirstStepPlanarVacuumCells j : Set HexCoord)
    let planar (i : I) := ∑' g : {g // embedded (E i g).val},
      lastMode_movingPlanarVacuumRootTerm Q L M D member x (E i g.val).val
    let input (P : RGTorusPattern T) := torusFirstTreesPhysicalSiteInput cut y
      (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1) out P
        (torusFirstTreesPatchInputSign P * torusFirstTreesInputBaseScalar (F := ∅) (F.slice β) β ξ hT D.weights y (.inl P) *
          torusFirstTreesInputSourceFactor (F := ∅) (fun _ => 0) (.inl P))
    let torus (i : I) := grassmannScalarPart d
      (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T Fst z y)
        (fun v => input (i.2 v).val)) / ((i.1 + 1).factorial : ℂ) /
        ((witnessFirstStepVacuumCells (tp i)).card : ℂ)
    (∑' i : I, if qx x ∈ witnessFirstStepVacuumCells (tp i) ∧ regular i then
      ENNReal.ofReal ‖torus i - planar i‖ else 0) ≤
      ENNReal.ofReal (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * (F.slice β).shapeConstant)))) := by
  obtain ⟨L, matching, a, B, K₀, ha, hB, _, hcompare⟩ :=
    lastMode_movingVacuum_regularFibre_uniform_of_fastBounds_diag F hexistence hparity
      pressure hp C₁ a₀ C₀ Cfast ha₀ hC₀ hCfast
  obtain ⟨B₁, b, hB₁, hb, hseries⟩ :=
    lastMode_movingVacuum_regularRootedSeries_rate_uniform_diag F K₀ pressure hp C₁
  obtain ⟨_, _, _, _, _, _, hplanar⟩ :=
    lastMode_movingPlanarVacuum_uniform_of_pressureFloor_diag F hexistence hparity pressure hp C₁
  refine ⟨L, matching, 2 * B * B₁, b, a, by positivity, hb, ha, ?_⟩
  filter_upwards [hcompare, hseries, hplanar] with β hcompare hseries hplanar
  intro hβ ξ hξ Q Fst hfast ι D hpressure M T hT cut hcut y hy₀ hy₁ hy₂ z hbare member hkernel x d out c
    G qx I tp regular E embedded planar input torus
  let Γ := torusFirstStepModePeriodLattice T
  let mode (v : QuotientHexVertex G) : QuotientHexVertex Γ :=
    (torusFirstStepModeQuotientEquiv T (-v.1), v.2)
  let support (P : TorusFirstTreesSmallPattern (F.slice β) T) := (rgTorusPatternSupport P.val).image mode
  let activity (P : TorusFirstTreesSmallPattern (F.slice β) T) :=
    lastMode_movingVacuumActiveActivity Q K₀ pressure ((F.slice β).planarLift T hT P.val P.property)
  let edge u v := 2 * lastMode_movingVacuumSupportEdge D Γ u v
  let rate := ENNReal.ofReal (B * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * (F.slice β).shapeConstant))))
  let δ := ENNReal.ofReal (B₁ * Real.exp (-b * Real.rpow β (2 / 5)))
  let r := (mode (qx x, false)).1
  let leg (v : QuotientHexVertex Γ) : ℝ≥0∞ := if v.1 = r then 1 else 0
  have hleg : (∑' v, leg v) = 2 := by
    rw [tsum_eq_sum (s := {(r, false), (r, true)})]
    · rw [Finset.sum_insert (by simp), Finset.sum_singleton]
      norm_num [leg]
    · rintro ⟨v, b⟩ hv
      have hne : v ≠ r := by
        intro he
        subst v
        cases b <;> simp at hv
      simp [leg, hne]
  have hedge (u v : QuotientHexVertex Γ) : edge u v = edge v u := by
    unfold edge
    rw [(lastMode_movingVacuumSupportEdge_bounds D Γ).1 u v]
  have hrooted : ∀ x, firstTreePatternSeries support activity edge x ≤ δ :=
    hseries hβ ξ hξ Q T hT D
  have hplanar' : Summable (lastMode_movingPlanarVacuumRootTerm Q L M D member x) :=
    (hplanar hβ ξ hξ Q D hpressure member x L M).1.of_norm
  have hmass (i : I) :
      (if qx x ∈ witnessFirstStepVacuumCells (tp i) ∧ regular i then ENNReal.ofReal ‖torus i - planar i‖ else 0) ≤
        rate * (firstTreePatternTupleWeight support activity edge i.2 *
          ∑ j, ∑ v ∈ support (i.2 j), leg v) / ((i.1 + 1).factorial : ℝ≥0∞) := by
    by_cases hi : qx x ∈ witnessFirstStepVacuumCells (tp i) ∧ regular i
    · rw [ite_eq_left hi]
      let p v := (F.slice β).planarLift T hT (i.2 v).val (i.2 v).property
      let pinj v := torusFirstTrees_canonicalLift_injective (F.slice β) T hT (i.2 v)
      have hpProj v : torusFirstTrees_projectPlanarPattern T (p v) (pinj v) = (i.2 v).val :=
        torusFirstTrees_project_canonicalLift (F.slice β) T hT (i.2 v)
      have hpSize (v) : rgPlanarPatternSize (p v) = rgTorusPatternSize (i.2 v).val :=
        ((F.slice β).planarLift_size T hT (i.2 v).val (i.2 v).property).symm
      have hpSmall (v) : (rgPlanarPatternSize (p v) : ℝ) < (18 * (F.slice β).shapeConstant)⁻¹ * (T.scale : ℝ) := by
        rw [hpSize]
        exact hi.2 v
      have hchart (v) : Set.InjOn (QuotientAddGroup.mk' G)
          (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (p v)) : Set HexCoord) := by
        apply torusFirstStep_injOn_of_jetShellSite_lt (F.slice β) hT
        intro u hu v' hv'
        have hd := torusFirstStep_planarPattern_liftChart_diameter (p v) u v' hu hv'
        have hpOne : 1 ≤ (rgPlanarPatternSize (p v) : ℝ) := by
          rw [← rgPlanarPatternEdges_card (p v)]
          obtain ⟨e, he⟩ := (p v).nonempty
          exact_mod_cast (Finset.card_pos.mpr ⟨e, (p v).2.1.mem_toFinset.mpr he⟩)
        have hA := (F.slice β).shapeConstant_pos
        have h := hpSmall v
        rw [← div_eq_inv_mul, lt_div_iff₀ (by positivity : 0 < 18 * (F.slice β).shapeConstant)] at h
        rw [lt_div_iff₀ (by positivity : 0 < 6 * (F.slice β).shapeConstant)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hpOne) hA.le, mul_le_mul_of_nonneg_right hd
          (show 0 ≤ 6 * (F.slice β).shapeConstant by positivity)]
      have hpCommon (v) : (rgTorusPatternSize (torusFirstTrees_projectPlanarPattern T (p v) (pinj v)) : ℝ) <
          (F.slice β).cstar * (T.scale : ℝ) := by rw [hpProj]; exact (i.2 v).property
      let P := fun v => torusFirstTrees_projectPlanarPattern T (p v) (pinj v)
      have hP : P = fun v => (i.2 v).val := funext hpProj
      have hproj : tp i = torusFirstStepCanonicalTupleProject T ⟨i.1, fun v => (p v, false)⟩ pinj := by
        change tp i = (⟨i.1, fun v => Sum.inl (P v)⟩ :
          FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅))
        rw [hP]
      obtain ⟨root, hroot⟩ :=
        (lastMode_movingVacuum_projectedRoot_exists (fun v => (p v, false)) pinj x).mp (hproj ▸ hi.1)
      have hc := hcompare hβ ξ hξ Q D.weights hpressure Fst hfast D rfl hT p pinj hpSmall hchart hpCommon cut hcut y hy₀ hy₁ hy₂ z hbare
        member hkernel root x hroot hplanar' out c
      let liftSupport (P : RGPlanarPattern) :=
        ((rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv).image (quotientHex Γ)
      let liftActivity := lastMode_movingVacuumActiveActivity Q K₀ pressure
      have hW : firstTreePatternTupleWeight liftSupport liftActivity edge p =
          firstTreePatternTupleWeight support activity edge i.2 := by
        have hs (v : Fin (i.1 + 1)) : liftSupport (p v) = support (i.2 v) := by
          have h := lastMode_movingVacuum_projectedSupport T (p v) (pinj v)
          dsimp only at h
          rw [hpProj] at h
          exact h
        unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
        simp only [hs, liftActivity, activity, p]
      have hbound : ENNReal.ofReal ‖torus i - planar i‖ ≤
          rate * firstTreePatternTupleWeight liftSupport liftActivity edge p / ((i.1 + 1).factorial : ℝ≥0∞) := by
        let Tterm (P' : Fin (i.1 + 1) → RGTorusPattern T) :=
          grassmannScalarPart d (gaussianCovarianceJointCumulant
            (witnessMovingPhysicalSiteCovariance T Fst z y) (fun v => input (P' v))) /
          ((i.1 + 1).factorial : ℂ) /
          ((witnessFirstStepVacuumCells (⟨i.1, fun v => Sum.inl (P' v)⟩ :
            FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅))).card : ℂ)
        let Pterm (P' : Fin (i.1 + 1) → RGTorusPattern T) :=
          let E' := torusFirstStep_canonicalTupleFibreEquiv T i.1 (fun v => Sum.inl (P' v))
          ∑' g : {g // embedded (E' g).val},
            lastMode_movingPlanarVacuumRootTerm Q L M D member x (E' g.val).val
        have h : ENNReal.ofReal ‖Tterm P - Pterm P‖ ≤
            rate * firstTreePatternTupleWeight liftSupport liftActivity edge p / ((i.1 + 1).factorial : ℝ≥0∞) := hc
        rw [hP] at h
        exact h
      rw [hW] at hbound
      apply hbound.trans
      apply ENNReal.div_le_div_right
      apply mul_le_mul_of_nonneg_left _ bot_le
      apply le_mul_of_one_le_right'
      have hmem := hi.1
      unfold witnessFirstStepVacuumCells at hmem
      obtain ⟨v, hv, hvx⟩ := Finset.mem_image.mp hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
      have hj' : mode v ∈ support (i.2 j) := Finset.mem_image_of_mem _ hj
      have hv₁ : leg (mode v) = 1 := by
        change (if (mode v).1 = r then (1 : ℝ≥0∞) else 0) = 1
        simp only [mode, r, hvx, ite_true]
      rw [← hv₁]
      exact (Finset.single_le_sum (f := leg) (fun _ _ => bot_le) hj').trans
        (Finset.single_le_sum (f := fun j => ∑ v ∈ support (i.2 j), leg v) (fun _ _ => bot_le) (Finset.mem_univ j))
    · rw [ite_eq_right hi]
      exact bot_le
  have hmarked := firstTreePatternMarkedSeries_bound support activity edge hedge leg δ hrooted
  rw [hleg] at hmarked
  let mass (i : I) := (firstTreePatternTupleWeight support activity edge i.2 *
    ∑ j, ∑ v ∈ support (i.2 j), leg v) / ((i.1 + 1).factorial : ℝ≥0∞)
  have hsum : (∑' i, mass i) ≤ δ * 2 := by
    unfold mass
    rw [ENNReal.tsum_sigma']
    simpa only [div_eq_mul_inv, ENNReal.tsum_mul_right] using hmarked
  have hmass' (i : I) :
      (if qx x ∈ witnessFirstStepVacuumCells (tp i) ∧ regular i then ENNReal.ofReal ‖torus i - planar i‖ else 0) ≤
        rate * mass i := by
    simpa only [mass, div_eq_mul_inv, mul_assoc] using hmass i
  refine (ENNReal.tsum_le_tsum hmass').trans ?_
  have hfactor : (∑' i, rate * mass i) = rate * ∑' i, mass i := ENNReal.tsum_mul_left
  rw [hfactor]
  refine (mul_le_mul_of_nonneg_left hsum bot_le).trans_eq ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    show δ * ENNReal.ofReal 2 = ENNReal.ofReal ((B₁ * Real.exp (-b * Real.rpow β (2 / 5))) * 2) by
      exact (ENNReal.ofReal_mul (by positivity)).symm,
    show rate * ENNReal.ofReal ((B₁ * Real.exp (-b * Real.rpow β (2 / 5))) * 2) =
      ENNReal.ofReal ((B * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * (F.slice β).shapeConstant)))) *
        ((B₁ * Real.exp (-b * Real.rpow β (2 / 5))) * 2)) by
      exact (ENNReal.ofReal_mul (by positivity)).symm]
  congr 1
  ring

/-- The regular part of the signed moving torus vacuum at a physical
root differs from the regular embedded planar density by the winding
bound. The comparison transfers the actual signs and the logarithmic
factorial and also proves summability on the regular torus carrier
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_regularDensity_uniform_of_fastBounds_diag
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₁ : FirstStepFamilyConstants)
    (a₀ C₀ Cfast : ℝ) (ha₀ : 0 < a₀) (hC₀ : 0 < C₀) (hCfast : 0 ≤ Cfast) :
    ∃ L : ℕ+, ∃ matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching, ∃ B b a : ℝ, 0 < B ∧ 0 < b ∧ 0 < a ∧
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
      (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
      (Fst : DressedDispersionSourceFastFamily)
      (_ : LastModeMovingFastBounds Fst a₀ C₀ Cfast)
      {ι : Type*} (D : FirstStepFamilyData ι C₁)
      (_ : pressure ≤ freeDimerPressure D.weights),
      let M := matching D.weights
      ∀ {T : RGTorusShape} (hT : T ∈ (F.slice β).tori) (cut : TorusFirstStepCutoff),
      cut.cutoff.weights = D.weights →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (z : DressedSourceParameter Fst.toSmall.s₀.1 Fst.toSmall.bStar),
        (sourceFastSetup Fst z).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ (member : ι), (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement Fst z x) →
      ∀ (x : HexCoord) {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (c : ℝ),
    let G := rgPeriodLattice T.basis
    let q := QuotientAddGroup.mk' G
    let threshold := min (F.slice β).cstar (18 * (F.slice β).shapeConstant)⁻¹
    let IT := FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅)
    let Rooted := {p : IT // q x ∈ witnessFirstStepVacuumCells p}
    let R := {p : Rooted // ¬ torusFirstStepImageTorusLarge T threshold p.val}
    let P := {i : WitnessFirstStepEmbeddedVacuumTuple T x //
      ∀ j, (rgPlanarPatternSize (i.val.2 j).1 : ℝ) < threshold * (T.scale : ℝ)}
    let input (r : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
      torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1)
        out (torusFirstTreesInputPattern r)
        (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern r) *
          torusFirstTreesInputBaseScalar (F.slice β) β ξ hT D.weights y r *
          torusFirstTreesInputSourceFactor (fun _ => 0) r)
    let torus (i : IT) := grassmannScalarPart d
      (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T Fst z y)
        (fun v => input (i.2 v))) / ((i.1 + 1).factorial : ℂ) / ((witnessFirstStepVacuumCells i).card : ℂ)
    Summable (fun p : R => ‖torus p.val.val‖) ∧
    ‖(∑' p : R, torus p.val.val) -
      ∑' i : P, lastMode_movingPlanarVacuumRootTerm Q L M D member x i.val.val‖ ≤
      B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * (F.slice β).shapeConstant))) := by
  obtain ⟨L, matching, B, b, a, hB, hb, ha, hreg⟩ :=
    lastMode_movingVacuum_regularSum_uniform_of_fastBounds_diag F hexistence hparity
      pressure hp C₁ a₀ C₀ Cfast ha₀ hC₀ hCfast
  obtain ⟨_, _, _, _, _, _, hplanar⟩ :=
    lastMode_movingPlanarVacuum_uniform_of_pressureFloor_diag F hexistence hparity pressure hp C₁
  refine ⟨L, matching, B, b, a, hB, hb, ha, ?_⟩
  filter_upwards [hreg, hplanar] with β hreg hplanar
  intro hβ ξ hξ Q Fst hfast ι D hpressure M T hT cut hcut y hy₀ hy₁ hy₂ z hbare member hkernel x d out c
    G q threshold IT Rooted R P input torus
  let term := lastMode_movingPlanarVacuumRootTerm Q L M D member x
  have hs : Summable (fun i => ‖term i‖) :=
    (hplanar hβ ξ hξ Q D hpressure member x L M).1
  let embedded (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
    x ∈ witnessFirstStepPlanarVacuumCells i ∧ Set.InjOn q (witnessFirstStepPlanarVacuumCells i : Set HexCoord)
  let planar (i : IT) :=
    let E := torusFirstStep_canonicalTupleFibreEquiv T i.1 i.2
    ∑' g : {g // embedded (E g).val}, term (E g.val).val
  have hp := lastMode_movingPlanarVacuum_regularDensity_eq_fibres_of_summable Q L M D member T x threshold hs
  let I := FirstTreeInputTupleIndex (TorusFirstTreesSmallPattern (F.slice β) T)
  let tp (i : I) : IT := ⟨i.1, fun v => .inl (i.2 v).val⟩
  let Rlim (i : I) := q x ∈ witnessFirstStepVacuumCells (tp i) ∧
    ∀ v, (rgTorusPatternSize (i.2 v).val : ℝ) < (18 * (F.slice β).shapeConstant)⁻¹ * (T.scale : ℝ)
  let S := {i : I // Rlim i}
  obtain ⟨e, he⟩ := lastMode_movingVacuum_regularRootedEquiv (F.slice β) T x
  let δ := B * Real.exp (-b * Real.rpow β (2 / 5)) *
    Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * (F.slice β).shapeConstant)))
  let diff (i : IT) := torus i - planar i
  have hbnd := hreg hβ ξ hξ Q Fst hfast D hpressure hT cut hcut y hy₀ hy₁ hy₂ z hbare member hkernel x out c
  change (∑' i : I, if Rlim i then ENNReal.ofReal ‖diff (tp i)‖ else 0) ≤ ENNReal.ofReal δ at hbnd
  have hR : (∑' p : R, ENNReal.ofReal ‖diff p.val.val‖) ≤ ENNReal.ofReal δ := by
    rw [← e.tsum_eq (fun p : R => ENNReal.ofReal ‖diff p.val.val‖)]
    have he' (i : S) : (e i).val.val = tp i.val := he i
    simp only [he']
    refine (tsum_subtype {i : I | Rlim i} (fun i => ENNReal.ofReal ‖diff (tp i)‖)).le.trans ?_
    simpa only [Set.indicator_apply, Set.mem_setOf_eq] using hbnd
  have hdif : Summable (fun p : R => ‖diff p.val.val‖) :=
    (torusFirstStep_summable_of_ofReal_le (fun p : R => norm_nonneg (diff p.val.val))
      (ENNReal.ofReal_ne_top (r := δ)) hR).1
  have hf : Summable (fun p : R => ‖planar p.val.val‖) := hp.1
  have htorus : Summable (fun p : R => ‖torus p.val.val‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) (hdif.add hf)
    have h : diff p.val.val + planar p.val.val = torus p.val.val := sub_add_cancel _ _
    rw [← h]
    exact norm_add_le _ _
  refine ⟨htorus, ?_⟩
  have heq : (∑' i : P, term i.val.val) = ∑' p : R, planar p.val.val := hp.2
  rw [heq, ← htorus.of_norm.tsum_sub hf.of_norm]
  apply (norm_tsum_le_tsum_norm hdif).trans
  change (∑' p : R, ‖diff p.val.val‖) ≤ δ
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hδ,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hdif]
  exact hR

end

end TiltedIsing.Impl.RG.Weak51

