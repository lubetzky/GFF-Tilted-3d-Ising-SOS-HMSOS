-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularFibreBound
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedSeries
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarChart
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarUniform
import TiltedIsing.Impl.RG.FirstTreesPatternConvolution
import Mathlib.Tactic

/-! # Summing the regular ultraviolet vacuum discrepancies over actual tuples -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann Filter
open scoped Classical ENNReal Topology

/-- Sum the regular torus-to-embedded-planar comparison over all ordered
tuples at a physical root. The sum retains the exact logarithmic factorial
and uses a common doubled edge. Its coefficients carry the moving fast
covariance on both sides (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_regularSum_uniform_of_fastBounds
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₁ : FirstStepFamilyConstants)
    (a₀ C₀ Cfast : ℝ) (ha₀ : 0 < a₀) (hC₀ : 0 < C₀) (hCfast : 0 ≤ Cfast) :
    ∃ L : ℕ+, ∃ matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching, ∃ B b a : ℝ, 0 < B ∧ 0 < b ∧ 0 < a ∧
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (F : DressedDispersionSourceFastFamily)
      (_ : LastModeMovingFastBounds F a₀ C₀ Cfast)
      {ι : Type*} (D : FirstStepFamilyData ι C₁)
      (_ : pressure ≤ freeDimerPressure D.weights),
      let M := matching D.weights
      ∀ {T : RGTorusShape} (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff),
      cut.cutoff.weights = D.weights →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
        (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ (member : ι), (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement F z x) →
      ∀ (x : HexCoord) {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (c : ℝ),
    let G := rgPeriodLattice T.basis
    let qx := QuotientAddGroup.mk' G
    let I := FirstTreeInputTupleIndex (TorusFirstTreesSmallPattern A T)
    let tp (i : I) : FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅) :=
      ⟨i.1, fun v => .inl (i.2 v).val⟩
    let regular (i : I) := ∀ v, (rgTorusPatternSize (i.2 v).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)
    let E (i : I) := torusFirstStep_canonicalTupleFibreEquiv T i.1 (tp i).2
    let embedded (j : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      x ∈ witnessFirstStepPlanarVacuumCells j ∧ Set.InjOn qx (witnessFirstStepPlanarVacuumCells j : Set HexCoord)
    let planar (i : I) := ∑' g : {g // embedded (E i g).val},
      lastMode_movingPlanarVacuumRootTerm Q L M D member x (E i g.val).val
    let input (P : RGTorusPattern T) := torusFirstTreesPhysicalSiteInput cut y
      (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1) out P
        (torusFirstTreesPatchInputSign P * torusFirstTreesInputBaseScalar (F := ∅) A β ξ hT D.weights y (.inl P) *
          torusFirstTreesInputSourceFactor (F := ∅) (fun _ => 0) (.inl P))
    let torus (i : I) := grassmannScalarPart d
      (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T F z y)
        (fun v => input (i.2 v).val)) / ((i.1 + 1).factorial : ℂ) /
        ((witnessFirstStepVacuumCells (tp i)).card : ℂ)
    (∑' i : I, if qx x ∈ witnessFirstStepVacuumCells (tp i) ∧ regular i then
      ENNReal.ofReal ‖torus i - planar i‖ else 0) ≤
      ENNReal.ofReal (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))) := by
  obtain ⟨L, matching, a, B, K₀, ha, hB, _, hcompare⟩ :=
    lastMode_movingVacuum_regularFibre_uniform_of_fastBounds A hexistence hparity
      pressure hp C₁ a₀ C₀ Cfast ha₀ hC₀ hCfast
  obtain ⟨B₁, b, hB₁, hb, hseries⟩ :=
    lastMode_movingVacuum_regularRootedSeries_rate_uniform A K₀ pressure hp C₁
  obtain ⟨_, _, _, _, _, _, hplanar⟩ :=
    lastMode_movingPlanarVacuum_uniform_of_pressureFloor A hexistence hparity pressure hp C₁
  refine ⟨L, matching, 2 * B * B₁, b, a, by positivity, hb, ha, ?_⟩
  filter_upwards [hcompare, hseries, hplanar] with β hcompare hseries hplanar
  intro hβ ξ hξ Q F hfast ι D hpressure M T hT cut hcut y hy₀ hy₁ hy₂ z hbare member hkernel x d out c
    G qx I tp regular E embedded planar input torus
  let Γ := torusFirstStepModePeriodLattice T
  let mode (v : QuotientHexVertex G) : QuotientHexVertex Γ :=
    (torusFirstStepModeQuotientEquiv T (-v.1), v.2)
  let support (P : TorusFirstTreesSmallPattern A T) := (rgTorusPatternSupport P.val).image mode
  let activity (P : TorusFirstTreesSmallPattern A T) :=
    lastMode_movingVacuumActiveActivity Q K₀ pressure (A.planarLift T hT P.val P.property)
  let edge u v := 2 * lastMode_movingVacuumSupportEdge D Γ u v
  let rate := ENNReal.ofReal (B * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))))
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
      let p v := A.planarLift T hT (i.2 v).val (i.2 v).property
      let pinj v := torusFirstTrees_canonicalLift_injective A T hT (i.2 v)
      have hpProj v : torusFirstTrees_projectPlanarPattern T (p v) (pinj v) = (i.2 v).val :=
        torusFirstTrees_project_canonicalLift A T hT (i.2 v)
      have hpSize (v) : rgPlanarPatternSize (p v) = rgTorusPatternSize (i.2 v).val :=
        (A.planarLift_size T hT (i.2 v).val (i.2 v).property).symm
      have hpSmall (v) : (rgPlanarPatternSize (p v) : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ) := by
        rw [hpSize]
        exact hi.2 v
      have hchart (v) : Set.InjOn (QuotientAddGroup.mk' G)
          (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (p v)) : Set HexCoord) := by
        apply torusFirstStep_injOn_of_jetShellSite_lt A hT
        intro u hu v' hv'
        have hd := torusFirstStep_planarPattern_liftChart_diameter (p v) u v' hu hv'
        have hpOne : 1 ≤ (rgPlanarPatternSize (p v) : ℝ) := by
          rw [← rgPlanarPatternEdges_card (p v)]
          obtain ⟨e, he⟩ := (p v).nonempty
          exact_mod_cast (Finset.card_pos.mpr ⟨e, (p v).2.1.mem_toFinset.mpr he⟩)
        have hA := A.shapeConstant_pos
        have h := hpSmall v
        rw [← div_eq_inv_mul, lt_div_iff₀ (by positivity : 0 < 18 * A.shapeConstant)] at h
        rw [lt_div_iff₀ (by positivity : 0 < 6 * A.shapeConstant)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hpOne) hA.le, mul_le_mul_of_nonneg_right hd
          (show 0 ≤ 6 * A.shapeConstant by positivity)]
      have hpCommon (v) : (rgTorusPatternSize (torusFirstTrees_projectPlanarPattern T (p v) (pinj v)) : ℝ) <
          A.cstar * (T.scale : ℝ) := by rw [hpProj]; exact (i.2 v).property
      let P := fun v => torusFirstTrees_projectPlanarPattern T (p v) (pinj v)
      have hP : P = fun v => (i.2 v).val := funext hpProj
      have hproj : tp i = torusFirstStepCanonicalTupleProject T ⟨i.1, fun v => (p v, false)⟩ pinj := by
        change tp i = (⟨i.1, fun v => Sum.inl (P v)⟩ :
          FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅))
        rw [hP]
      obtain ⟨root, hroot⟩ :=
        (lastMode_movingVacuum_projectedRoot_exists (fun v => (p v, false)) pinj x).mp (hproj ▸ hi.1)
      have hc := hcompare hβ ξ hξ Q D.weights hpressure F hfast D rfl hT p pinj hpSmall hchart hpCommon cut hcut y hy₀ hy₁ hy₂ z hbare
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
            (witnessMovingPhysicalSiteCovariance T F z y) (fun v => input (P' v))) /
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
      ENNReal.ofReal ((B * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))) *
        ((B₁ * Real.exp (-b * Real.rpow β (2 / 5))) * 2)) by
      exact (ENNReal.ofReal_mul (by positivity)).symm]
  congr 1
  ring

end TiltedIsing.Impl.Transfer
