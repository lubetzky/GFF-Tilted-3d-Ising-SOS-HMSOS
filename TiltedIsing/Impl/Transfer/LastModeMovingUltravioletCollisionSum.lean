-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCollisionFibre
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCollisionRoot
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularFibreBound
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedSeries
import TiltedIsing.Impl.RG.FirstTreesPatternConvolution
import Mathlib.Tactic

/-! # Absolute mass of colliding regular ultraviolet fibres -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann Filter
open scoped Classical ENNReal Topology

private theorem collidingTuple_bound
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ A.tori)
    (F : DressedDispersionSourceFastFamily)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (K₀ p₀ a Cg η : ℝ) (hp₀ : 0 < p₀)
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hexp : 2 * a ≤ C₁.rowExponent)
    (cut : TorusFirstStepCutoff) (hcut : cut.cutoff.weights = D.weights)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (member : ι)
    (hkernel : ∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement F z x)
    (x : HexCoord) :
    let c₀ := Real.sqrt (p₀ / 16)
    let B₀ := max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
    (∀ (p : FirstTreeCanonicalInput)
        (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          (rgPlanarPatternSupportFinset p.1 : Set HexVertex)),
      (rgPlanarPatternSize p.1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ) →
      let S := (firstTreeCanonicalInputData L M p).2.2
      let ST := torusFirstStepCanonicalProjectedPatch T L M p hi
      let dT := (rgTorusPatchMatrix ST
        (torusEntropyPatches_actualBerezinPatchKernel T D.weights y)).det
      let dP := (selectedPatchMatrix S D.weights).det
      let coef := firstTreeCanonicalInputCoefficient Q D.weights y p
      (coef ≠ 0 → dT ≠ 0) ∧
      (firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) p ≠ 0 → dP ≠ 0) ∧
      ENNReal.ofReal (lastMode_movingVacuumNodeBudget S coef dT c₀ B₀ (2 * a + η)) ≤
        if p.2 then firstTreeFatPatternActivity A β ξ p₀ p.1
        else firstTreeThinPatternActivity A β K₀ p.1) →
    let G := rgPeriodLattice T.basis
    let qx := QuotientAddGroup.mk' G
    let I := FirstTreeInputTupleIndex (TorusFirstTreesSmallPattern A T)
    let tp (i : I) : FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅) :=
      ⟨i.1, fun v => .inl (i.2 v).val⟩
    let regular (i : I) := ∀ v, (rgTorusPatternSize (i.2 v).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)
    let E (i : I) := torusFirstStep_canonicalTupleFibreEquiv T i.1 (tp i).2
    let bad (j : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      x ∈ witnessFirstStepPlanarVacuumCells j ∧
        ¬ Set.InjOn qx (witnessFirstStepPlanarVacuumCells j : Set HexCoord)
    let planar (i : I) := ∑' g : {g // bad (E i g).val},
      ENNReal.ofReal ‖lastMode_movingPlanarVacuumRootTerm Q L M D member x (E i g.val).val‖
    let Γ := torusFirstStepModePeriodLattice T
    let mode (v : QuotientHexVertex G) : QuotientHexVertex Γ :=
      (torusFirstStepModeQuotientEquiv T (-v.1), v.2)
    let support (P : TorusFirstTreesSmallPattern A T) := (rgTorusPatternSupport P.val).image mode
    let activity (P : TorusFirstTreesSmallPattern A T) :=
      lastMode_movingVacuumActiveActivity Q K₀ p₀ (A.planarLift T hT P.val P.property)
    let edge u v := 2 * lastMode_movingVacuumSupportEdge D Γ u v
    let rate := ENNReal.ofReal (Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))))
    let r := (mode (qx x, false)).1
    let leg (v : QuotientHexVertex Γ) : ℝ≥0∞ := if v.1 = r then 1 else 0
    ∀ i : I, (if regular i then planar i else 0) ≤
      rate * (firstTreePatternTupleWeight support activity edge i.2 *
        ∑ j, ∑ v ∈ support (i.2 j), leg v) / ((i.1 + 1).factorial : ℝ≥0∞) := by
  intro c₀ B₀ hbudget G qx I tp regular E bad planar Γ mode support activity edge rate r leg i
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (div_pos hp₀ (by norm_num))
  by_cases hi : regular i
  · rw [ite_eq_left hi]
    let p v := A.planarLift T hT (i.2 v).val (i.2 v).property
    let pinj v := torusFirstTrees_canonicalLift_injective A T hT (i.2 v)
    have hpProj v : torusFirstTrees_projectPlanarPattern T (p v) (pinj v) = (i.2 v).val :=
      torusFirstTrees_project_canonicalLift A T hT (i.2 v)
    have hpSize (v) : rgPlanarPatternSize (p v) = rgTorusPatternSize (i.2 v).val :=
      (A.planarLift_size T hT (i.2 v).val (i.2 v).property).symm
    have hpSmall (v) : (rgPlanarPatternSize (p v) : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ) := by
      rw [hpSize]
      exact hi v
    let P v := torusFirstTrees_projectPlanarPattern T (p v) (pinj v)
    have hP : (fun v => Sum.inl (P v) : Fin (i.1 + 1) → TorusFirstTreesInput T ∅) = (tp i).2 :=
      funext fun v => congrArg Sum.inl (hpProj v)
    let cells j := (rgPlanarPatternSupportFinset (p j)).image Prod.fst
    let Label := Fin (i.1 + 1) → Bool
    let trans (Z : Fin (i.1 + 1) → G) (b : Label) :
        FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
      ⟨i.1, fun v => firstBulkInputTranslation (Z v).val (p v, b v)⟩
    let Shift (j : Fin (i.1 + 1)) :=
      {Z : Fin (i.1 + 1) → G // x ∈ (cells j).image (fun v => v + (Z j).val) ∧
        ¬ Set.InjOn qx (witnessFirstStepPlanarVacuumCells (trans Z (fun _ => false)) : Set HexCoord)}
    let term (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      ENNReal.ofReal ‖lastMode_movingPlanarVacuumRootTerm Q L M D member x i‖
    have hfibre : planar i ≤ ∑ j, ∑ b : Label, ∑' Z : Shift j, term (trans Z.val b) := by
      have h := lastMode_movingVacuum_collidingFibre_le_sum_roots A T hT p hpSmall pinj x term
      let fibre (f : Fin (i.1 + 1) → TorusFirstTreesInput T ∅) :=
        let e := torusFirstStep_canonicalTupleFibreEquiv T i.1 f
        ∑' g : {g // bad (e g).val}, term (e g.val).val
      change fibre (fun v => .inl (P v)) ≤ _ at h
      change fibre (tp i).2 ≤ _
      rwa [← hP]
    let activityB (j : Fin (i.1 + 1)) (b : Bool) :=
      if b then
        if Q.planarFatPart (p j) = 0 then 0
        else ENNReal.ofReal (Real.exp ((-p₀ / 2) * (rgPlanarPatternSize (p j) : ℝ)))
      else firstTreeThinPatternActivity A β K₀ (p j)
    let fac : ℝ≥0∞ := (i.1 + 1).factorial
    have hpart (j : Fin (i.1 + 1)) (b : Label) :
        (∑' Z : Shift j, term (trans Z.val b)) ≤
          (rate * firstTreePatternTupleWeight (support ∘ i.2) (fun v => activityB v (b v)) edge id / fac) *
            (∑ v ∈ support (i.2 j), leg v) := by
      by_cases hx : qx x ∈ (cells j).image qx
      · let labelled v : FirstTreeCanonicalInput := (p v, b v)
        let RootedLift := {Z : Fin (i.1 + 1) → G // x ∈ @Finset.image HexCoord HexCoord
          (fun u v => Classical.propDecidable (u = v)) (fun v => v + (Z j).val) (cells j)}
        let Colliding := {Z : RootedLift // ¬ Set.InjOn qx
          (witnessFirstStepPlanarVacuumCells (trans Z.val b) : Set HexCoord)}
        have heqInst : (fun a b : HexCoord => instDecidableEqProd a b) =
            (fun u v => Classical.propDecidable (u = v)) := Subsingleton.elim _ _
        let e : Shift j → Colliding := fun Z => by
          refine ⟨⟨Z.val, ?_⟩, ?_⟩
          · change x ∈ @Finset.image HexCoord HexCoord
              (fun u v => Classical.propDecidable (u = v)) (fun v => v + (Z.val j).val) (cells j)
            rw [← heqInst]
            exact Z.property.1
          · have hcells (b' : Label) : witnessFirstStepPlanarVacuumCells (trans Z.val b') =
                Finset.univ.biUnion (fun v => (cells v).image (fun w => w + (Z.val v).val)) :=
              lastMode_movingVacuumCells_independentTranslation (fun v => (p v, b' v)) (fun v => (Z.val v).val)
            rw [hcells, ← hcells (fun _ => false)]
            exact Z.property.2
        have he_val (Z : Shift j) : (e Z).val.val = Z.val := by
          unfold e
          rfl
        have he : Function.Injective e := by
          intro Z W h
          apply Subtype.ext
          rw [← he_val Z, ← he_val W, h]
        have hlocal v := hbudget (labelled v) (pinj v) (hpSmall v)
        have hcmp := lastMode_movingVacuum_collidingLabelledRoot_le_of_patchDet F a Cg ha
          A hT Q L M labelled pinj hpSmall cut y hy₀ hy₁ hy₂ z D member hcut.symm hkernel hexp
          (fun v => by simpa only [hcut] using (hlocal v).2.1) j x hx c₀ η hc₀ hη
        let patch v := (firstTreeCanonicalInputData L M (labelled v)).2.2
        let ST v := torusFirstStepCanonicalProjectedPatch T L M (labelled v) (pinj v)
        let budget (w : LiquidHoneycombWeights) v := ENNReal.ofReal (lastMode_movingVacuumNodeBudget
          (patch v) (firstTreeCanonicalInputCoefficient Q w y (labelled v))
          (rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
          c₀ B₀ (2 * a + η))
        let supportB v := (firstTreePatchSupport (patch v)).image (quotientHex Γ)
        have hsupport : supportB = support ∘ i.2 := by
          funext v
          change supportB v = support (i.2 v)
          unfold supportB patch
          rw [firstTreeCanonicalInputData_support]
          have h := lastMode_movingVacuum_projectedSupport T (p v) (pinj v)
          dsimp only at h
          rw [hpProj] at h
          exact h
        have hbound : (∑' Z : Colliding, term (trans Z.val.val b)) ≤
            rate * firstTreePatternTupleWeight supportB (budget cut.cutoff.weights) edge id / fac := hcmp
        rw [hcut, hsupport] at hbound
        have hcover := ENNReal.tsum_comp_le_tsum_of_injective he
          (fun Z : Colliding => term (trans Z.val.val b))
        simp only [he_val] at hcover
        refine hcover.trans (hbound.trans ?_)
        have hbud (v : Fin (i.1 + 1)) : budget D.weights v ≤ activityB v (b v) := by
          have hb := (hlocal v).2.2
          by_cases hlabel : b v = true
          · by_cases hactive : Q.planarFatPart (p v) = 0
            · have hzero : firstTreeCanonicalInputCoefficient Q D.weights y (labelled v) = 0 := by
                simp [firstTreeCanonicalInputCoefficient, labelled, hlabel, hactive]
              simp [budget, hzero, lastMode_movingVacuumNodeBudget, activityB, hlabel, hactive]
            · have hfat := Q.planar_fat_support (p v) hactive
              simpa only [labelled, activityB, ite_eq_left hlabel, ite_eq_right hactive,
                firstTreeFatPatternActivity, ite_eq_left hfat] using hb
          · simpa only [labelled, activityB, ite_eq_right hlabel] using hb
        refine (ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left
          (tupleWeight_mono_activity _ _ _ _ _ hbud) bot_le) _).trans ?_
        apply le_mul_of_one_le_right'
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hx
        obtain ⟨v, hv, huv⟩ := Finset.mem_image.mp hu
        have hs := lastMode_movingVacuum_projectedSupport T (p j) (pinj j)
        dsimp only at hs
        rw [hpProj j] at hs
        let yv := quotientHex Γ (firstTreePatchVertexEquiv v)
        have hv' : yv ∈ support (i.2 j) := by
          change yv ∈ (rgTorusPatternSupport (i.2 j).val).image mode
          rw [← hs]
          exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hv)
        have hcoord : yv.1 = (mode (quotientHex G v)).1 := by
          change ((firstTreePatchVertexEquiv v).1 : HexCoord ⧸ Γ) =
            torusFirstStepModeQuotientEquiv T (-(v.1 : HexCoord ⧸ G))
          rw [← QuotientAddGroup.mk_neg, torusFirstStepModeQuotientEquiv_mk]
          rfl
        have hleg' : leg yv = 1 := by
          unfold leg
          rw [hcoord]
          change (if torusFirstStepModeQuotientEquiv T (-qx v.1) = r then (1 : ℝ≥0∞) else 0) = 1
          rw [huv, heq]
          exact ite_eq_left rfl
        rw [← hleg']
        exact Finset.single_le_sum (f := leg) (fun _ _ => bot_le) hv'
      · have hempty : IsEmpty (Shift j) := ⟨fun Z => hx (by
          obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp Z.property.1
          refine Finset.mem_image.mpr ⟨u, hu, ?_⟩
          have hz : qx (Z.val j).val = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (Z.val j).property
          rw [← heq, map_add, hz, add_zero])⟩
        rw [tsum_empty]
        exact bot_le
    refine hfibre.trans ((Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ => hpart j b).trans ?_)
    have htuple : (∑ b : Label, firstTreePatternTupleWeight
        (support ∘ i.2) (fun v => activityB v (b v)) edge id) =
          firstTreePatternTupleWeight support activity edge i.2 := by
      have he (v : Fin (i.1 + 1)) : (∑ b : Bool, activityB v b) = activity (i.2 v) := by
        rw [Fintype.sum_bool]
        simp only [activityB, Bool.false_eq_true, ite_false, ite_true, activity,
          lastMode_movingVacuumActiveActivity, p]
        exact add_comm _ _
      rw [tupleWeight_sum_labels, show (fun v => ∑ b, activityB v b) = activity ∘ i.2 from funext he]
      rfl
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, htuple]
    dsimp only [fac]
    exact le_of_eq (by ac_rfl)
  · rw [ite_eq_right hi]
    exact bot_le

/-- Sum all colliding planar members of regular physical fibres. Each
choice of a lifted root is charged to an occurrence of one of the two
colours over the same physical root (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_collidingSum_uniform_of_pressureFloor
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (p₀ : ℝ) (hp₀ : 0 < p₀) (C₁ : FirstStepFamilyConstants) :
    ∃ L : ℕ+, ∃ M : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching,
    ∃ B b a : ℝ, 0 < B ∧ 0 < b ∧ 0 < a ∧
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ),
      ∀ (F : DressedDispersionSourceFastFamily) {ι : Type*} (D : FirstStepFamilyData ι C₁),
      p₀ ≤ freeDimerPressure D.weights →
      ∀ {T : RGTorusShape} (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff),
      cut.cutoff.weights = D.weights →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      ∀ (member : ι), (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement F z x) →
      ∀ (x : HexCoord),
    let G := rgPeriodLattice T.basis
    let qx := QuotientAddGroup.mk' G
    let I := FirstTreeInputTupleIndex (TorusFirstTreesSmallPattern A T)
    let tp (i : I) : FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅) :=
      ⟨i.1, fun v => .inl (i.2 v).val⟩
    let regular (i : I) := ∀ v, (rgTorusPatternSize (i.2 v).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)
    let E (i : I) := torusFirstStep_canonicalTupleFibreEquiv T i.1 (tp i).2
    let bad (j : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      x ∈ witnessFirstStepPlanarVacuumCells j ∧
        ¬ Set.InjOn qx (witnessFirstStepPlanarVacuumCells j : Set HexCoord)
    let planar (i : I) := ∑' g : {g // bad (E i g).val},
      ENNReal.ofReal ‖lastMode_movingPlanarVacuumRootTerm Q L (M D.weights) D member x (E i g.val).val‖
    (∑' i : I, if regular i then planar i else 0) ≤
      ENNReal.ofReal (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))) := by
  let Cg : ℝ := 0
  let c₀ := Real.sqrt (p₀ / 16)
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  let B₀ := max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
  let η := p₀ / 32
  have hη : 0 < η := by dsimp only [η]; positivity
  let a := min (C₁.rowExponent / 2) (p₀ / 64)
  have ha : 0 < a := lt_min (by linarith [C₁.rowExponent_pos]) (by positivity)
  have hexp : 2 * a ≤ C₁.rowExponent := by
    have he : a ≤ C₁.rowExponent / 2 := min_le_left _ _
    linarith
  have hreserve : 2 * a + η ≤ p₀ / 16 := by
    have he : a ≤ p₀ / 64 := min_le_right _ _
    dsimp only [η]
    linarith
  obtain ⟨L, K₀, _, M, hbudget⟩ := lastMode_movingVacuum_canonicalBudget_uniform_of_pressureFloor
    A hexistence hparity p₀ hp₀ B₀ (le_max_left _ _)
  obtain ⟨B₁, b, hB₁, hb, hseries⟩ := lastMode_movingVacuum_regularRootedSeries_rate_uniform A K₀ p₀ hp₀ C₁
  refine ⟨L, M, 2 * B₁, b, a, by positivity, hb, ha, ?_⟩
  filter_upwards [hbudget, hseries] with β hbudget hseries
  intro hβ ξ hξ Q F ι D hp T hT cut hcut y hy₀ hy₁ hy₂ z member hkernel x G qx I tp regular E bad planar
  let Γ := torusFirstStepModePeriodLattice T
  let mode (v : QuotientHexVertex G) : QuotientHexVertex Γ :=
    (torusFirstStepModeQuotientEquiv T (-v.1), v.2)
  let support (P : TorusFirstTreesSmallPattern A T) := (rgTorusPatternSupport P.val).image mode
  let activity (P : TorusFirstTreesSmallPattern A T) :=
    lastMode_movingVacuumActiveActivity Q K₀ p₀ (A.planarLift T hT P.val P.property)
  let edge u v := 2 * lastMode_movingVacuumSupportEdge D Γ u v
  let rate := ENNReal.ofReal (Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))))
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
  have hmass := collidingTuple_bound A Q hT F D L (M D.weights) K₀ p₀ a Cg η hp₀ ha.le hη.le hexp
    cut hcut y hy₀ hy₁ hy₂ z member hkernel x
    (fun p hi hs => hbudget hβ ξ hξ Q D.weights hp hT p hi hs y hy₀ hy₁ hy₂ (2 * a + η) hreserve)
  have hmarked := firstTreePatternMarkedSeries_bound support activity edge hedge leg δ hrooted
  rw [hleg] at hmarked
  let mass (i : I) := (firstTreePatternTupleWeight support activity edge i.2 *
    ∑ j, ∑ v ∈ support (i.2 j), leg v) / ((i.1 + 1).factorial : ℝ≥0∞)
  have hsum : (∑' i, mass i) ≤ δ * 2 := by
    unfold mass
    rw [ENNReal.tsum_sigma']
    simpa only [div_eq_mul_inv, ENNReal.tsum_mul_right] using hmarked
  have hmass' (i : I) :
      (if regular i then planar i else 0) ≤
        rate * mass i := by
    have h := hmass i
    change (if regular i then planar i else 0) ≤
      rate * (firstTreePatternTupleWeight support activity edge i.2 *
        ∑ j, ∑ v ∈ support (i.2 j), leg v) / ((i.1 + 1).factorial : ℝ≥0∞) at h
    rwa [mul_div_assoc] at h
  refine (ENNReal.tsum_le_tsum hmass').trans ?_
  have hfactor : (∑' i, rate * mass i) = rate * ∑' i, mass i := ENNReal.tsum_mul_left
  rw [hfactor]
  refine (mul_le_mul_of_nonneg_left hsum bot_le).trans_eq ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    show δ * ENNReal.ofReal 2 = ENNReal.ofReal ((B₁ * Real.exp (-b * Real.rpow β (2 / 5))) * 2) by
      exact (ENNReal.ofReal_mul (by positivity)).symm,
    show rate * ENNReal.ofReal ((B₁ * Real.exp (-b * Real.rpow β (2 / 5))) * 2) =
      ENNReal.ofReal ((Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))) *
        ((B₁ * Real.exp (-b * Real.rpow β (2 / 5))) * 2)) by
      exact (ENNReal.ofReal_mul (by positivity)).symm]
  congr 1
  ring

/-- Specialize the collision comparison to one moving dispersion family. -/
theorem lastMode_movingVacuum_collidingSum_le_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (F : DressedDispersionSourceFastFamily)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁) :
    ∃ L : ℕ+, ∃ M : Dimers.PlaneHoneycombMatching, ∃ B b a : ℝ, 0 < B ∧ 0 < b ∧ 0 < a ∧
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      {T : RGTorusShape} (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff),
      cut.cutoff.weights = D.weights →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      ∀ (member : ι), (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement F z x) →
      ∀ (x : HexCoord),
    let G := rgPeriodLattice T.basis
    let qx := QuotientAddGroup.mk' G
    let I := FirstTreeInputTupleIndex (TorusFirstTreesSmallPattern A T)
    let tp (i : I) : FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅) :=
      ⟨i.1, fun v => .inl (i.2 v).val⟩
    let regular (i : I) := ∀ v, (rgTorusPatternSize (i.2 v).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)
    let E (i : I) := torusFirstStep_canonicalTupleFibreEquiv T i.1 (tp i).2
    let bad (j : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      x ∈ witnessFirstStepPlanarVacuumCells j ∧
        ¬ Set.InjOn qx (witnessFirstStepPlanarVacuumCells j : Set HexCoord)
    let planar (i : I) := ∑' g : {g // bad (E i g).val},
      ENNReal.ofReal ‖lastMode_movingPlanarVacuumRootTerm Q L M D member x (E i g.val).val‖
    (∑' i : I, if regular i then planar i else 0) ≤
      ENNReal.ofReal (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))) := by
  obtain ⟨L, M, B, b, a, hB, hb, ha, hsum⟩ :=
    lastMode_movingVacuum_collidingSum_uniform_of_pressureFloor A hexistence hparity
      (freeDimerPressure D.weights) (fatPatternPositivePressure D.weights).2 C₁
  refine ⟨L, M D.weights, B, b, a, hB, hb, ha, ?_⟩
  filter_upwards [hsum] with β hsum
  intro hβ ξ hξ Q T hT
  exact hsum hβ ξ hξ Q F D le_rfl hT

end TiltedIsing.Impl.Transfer
