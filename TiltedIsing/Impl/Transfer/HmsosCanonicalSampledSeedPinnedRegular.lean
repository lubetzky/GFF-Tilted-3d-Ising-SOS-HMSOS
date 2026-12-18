-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPhysicalLabelledFibre
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPhysicalLabelBound
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPinnedTuple
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSourceIdentification
import Mathlib.Tactic

/-! # The diameter-weighted positive-degree comparison on a pinned regular fibre -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical ENNReal

private theorem pinnedRegular_mul_div_assoc (a b c d : ℝ≥0∞) :
    (a * b) * (c / d) = a * (b * c / d) := by
  simp only [div_eq_mul_inv, mul_assoc]

private theorem pinnedRegular_tree_mul
    {Y : Type*} {m : ℕ} (support : Fin (m + 1) → Finset Y)
    (cost : Fin (m + 1) → ℝ≥0∞) (edge : Y → Y → ℝ≥0∞) :
    (∏ v, cost v) * (∑ t : {t : Finset (ForestPair (Fin (m + 1))) // t ∈ wickSpanningTrees},
      ∏ j : Fin m, firstTreeSupportEdge edge (support (firstTreeLabelledParent t j)) (support j.succ)) =
      firstTreePatternTupleWeight support cost edge id := by
  simp only [firstTreePatternTupleWeight, firstTreePatternUnrootedTerm, id_eq, Finset.mul_sum]

private theorem pinnedRegular_tree_mass_eq
    {Y : Type*} {m : ℕ} (localSupport support : Fin (m + 1) → Finset Y)
    (edge : Y → Y → ℝ≥0∞) (hSupport : localSupport = support)
    (localCost : Fin (m + 1) → ℝ) (cost : Fin (m + 1) → ℝ≥0∞)
    (hCost₀ : ∀ v, 0 ≤ localCost v) (hCost : ∀ v, ENNReal.ofReal (localCost v) = cost v) :
    ENNReal.ofReal (∏ v, localCost v) *
      (∑ t : {t : Finset (ForestPair (Fin (m + 1))) // t ∈ wickSpanningTrees},
        ∏ j : Fin m, firstTreeSupportEdge edge (localSupport (firstTreeLabelledParent t j))
          (localSupport j.succ)) =
      firstTreePatternTupleWeight support cost edge id := by
  subst localSupport
  have hprod : ENNReal.ofReal (∏ v, localCost v) = ∏ v, cost v := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun v _ => hCost₀ v)]
    exact Finset.prod_congr rfl fun v _ => hCost v
  rw [hprod]
  exact pinnedRegular_tree_mul support cost edge

private theorem pinnedRegular_labelMass_le {x before after factorial : ℝ≥0∞} {gain incidence : ℝ}
    (hgain : 0 ≤ gain) (h : before = after)
    (hbound : x ≤ ENNReal.ofReal (gain * incidence) * (before / factorial)) :
    x ≤ ENNReal.ofReal gain * (ENNReal.ofReal incidence * after / factorial) := by
  rw [h, ENNReal.ofReal_mul hgain, pinnedRegular_mul_div_assoc] at hbound
  exact hbound

set_option backward.isDefEq.respectTransparency false in
/-- The positive-degree torus and planar rows on a regular marked fibre
have the common rooted bound. The activity hypotheses are the numerical
selected-patch budgets, and the raw planar mass justifies the exchange
of absolute input and output periods. The analytic source increments,
unit phases, and the connected factorial are those of the physical
rows. Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVPhysicalRegularFibreMass_le_of_pinnedChartCosts
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (fast : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds fast a₀ C₀ Cfast)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar)
    (cut : TorusFirstStepCutoff) (hprofile : cut.profile = firstParametersProfile)
    (hbare : (sourceFastSetup fast z).mu = kasteleynSymbol cut.cutoff.weights)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (member : ι)
    (hw : D.weights = cut.cutoff.weights) (hd : Cf.scale = cut.cutoff.d.val)
    (hkernel : ∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement fast z x)
    (hm : ∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    {ρ a s η cD c₀ ε r : ℝ} (hρ : 0 ≤ ρ) (hA : ‖A‖ ≤ ρ)
    (ha : a ≤ min F.cstar (18 * F.shapeConstant)⁻¹)
    (hN : 18 * F.shapeConstant < (T.scale : ℝ))
    (hs : 0 < s) (hs₀ : s ≤ a₀) (hrow : 2 * (s + cD) ≤ Cf.rowExponent)
    (hcD : 0 ≤ cD) (hη : 0 < η) (hc₀ : 0 < c₀) (hε : 0 ≤ ε)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hrε : r * lastMode_ultravioletExteriorCost Cf * Real.sqrt Cf.scale ≤ ε)
    (hext : 2 * cD ≤ Cf.externalExponent)
    (hE : finsetDiam torusFirstStepHexNorm ((hmsosSampledUVSourceSupport E).image Prod.fst) ≤
      (T.scale : ℝ) / (12 * F.shapeConstant))
    {q₀ : ℝ} (hq₀ : 0 < q₀) {B₀ : ℝ≥0∞} (hB₀ : B₀ ≠ ⊤)
    (outputs : Finset (Finset (Fin (2 * torusFirstStepSiteCount T))))
    (houtputs : ∀ U ∈ outputs, 2 ≤ U.card)
    (activity : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) → ℝ≥0∞)
    (i : hmsosSampledUVRegularTorusSet T E a) :
    let Γ := rgPeriodLattice T.basis
    let V := Fin (i.val.1 + 1)
    let Γm := torusFirstStepModePeriodLattice T
    let mode := lastModeUVModeSupportEquiv T
    let out := torusFirstStepImageSiteEquiv T
    let weight U := Real.exp (cD *
      Real.sqrt (lastModeOutputDiameter Γm (fun j => -torusFirstStepModeQuotientEquiv T (out j).1) U))
    let w := cut.cutoff.weights
    let support v := torusFirstTreesInputSupport (i.val.2 v)
    let edge x z := 2 * lastMode_movingVacuumSupportEdge D Γm x z
    let marks := E.image (fun e => quotientHex Γ (torusFirstStepSourceEdge e).1)
    let leg x : ℝ≥0∞ := if x ∈ marks then 1 else 0
    let κ := C₀ * (2 / η ^ 2) + 1
    let reserve := 2 * s + η + 2 * cD + 2 * ε
    let B := max 1 (max (3 * Cf.ordinaryMass) (3 * (Cfast + 1)) / c₀) +
      lastMode_ultravioletBoundaryCost Cf r
    let sourceCost v := ‖torusFirstTreesInputSourceFactor
      (torusFirstStepProjectSources T E (fun _ => (ρ : ℂ))) (i.val.2 v)‖
    let Δ := hmsosSampledUVTupleSource i.val.2 (torusFirstStepProjectSources T E A) -
      hmsosSampledUVTupleSource i.val.2 0
    let torus U := Δ * hmsosSampledUVProjectedTorusTupleCoefficient F β ξ hT w cut fast z y out U
      (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) i.val
    let project (S : Finset FieldOccurrence) :=
      S.image (out.symm ∘ quotientHex Γ ∘ hmsosSampledUVOutputVertex)
    let raw (j : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) (S : Finset FieldOccurrence) :=
      hmsosMovingFirstStepSourceSummand Q D L M sites member E A S j
    let plane U := ∑' j : (hmsosSampledUVRegularProjection T E a) ⁻¹' {i},
      ∑' S : project ⁻¹' {U}, if S.val.card = (project S.val).card then
        hmsosSampledUVPlanarProjectionPhase out y r S.val * raw j.val.val.val S.val
      else 0
    (∑' j, ∑' S, ENNReal.ofReal (q₀ ^ S.card * ‖raw j S‖)) ≤ B₀ →
    (∀ v (p : TorusFirstTreesPlanarInput)
      (hi : Set.InjOn (quotientHex Γ) (p.support : Set HexVertex)),
      p.project T hi = Sum.map id Subtype.val (i.val.2 v) →
      (∀ P, p = Sum.inl P →
        (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ) ∧
        Set.InjOn (QuotientAddGroup.mk' Γ)
          (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord)) →
      let input b := hmsosSampledUVLabelInput p b
      let chart b := hmsosSampledUVSourceChart (input b)
      let hj (b : HmsosSampledUVLabel p) : Set.InjOn (quotientHex Γ)
          (rgPlanarPatternSupportFinset (chart b).1 : Set HexVertex) := by
        rw [hmsosSampledUVLabelInput_chart_support p b]
        exact hi
      let patch b := (firstTreeCanonicalInputData L M (chart b)).2.2
      let ST b := torusFirstStepCanonicalProjectedPatch T L M (chart b) (hj b)
      let K b := rgTorusPatchMatrix (ST b) (torusEntropyPatches_actualBerezinPatchKernel T w y)
      let bare b := (input b).elim (firstTreeCanonicalInputCoefficient Q w y)
        (fun e => rgPlanarBerezinEdgeCoefficient w y (torusFirstStepSourceEdge e))
      (∀ b, (bare b ≠ 0 → (K b).det ≠ 0) ∧
        (hmsosSampledUVPlanarBase Q w (input b) ≠ 0 →
          (selectedPatchMatrix (patch b) w).det ≠ 0)) ∧
      (∑ b, ENNReal.ofReal (sourceCost v * lastMode_movingVacuumNodeBudget
        (patch b) (bare b) (K b).det c₀ B reserve)) ≤ activity (i.val.2 v)) →
    (∑ U ∈ outputs, ENNReal.ofReal (weight U) * ENNReal.ofReal ‖torus U - plane U‖) ≤
      ENNReal.ofReal (κ * Real.exp (-s * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant)))) *
        ((ENNReal.ofReal (((i.val.1 + 1 : ℕ) : ℝ) * E.card + 2) *
          firstTreePatternTupleWeight torusFirstTreesInputSupport activity
            (fun x z => edge (mode x) (mode z)) i.val.2 *
            ∑ v, ∑ x ∈ support v, leg x) / ((i.val.1 + 1).factorial : ℝ≥0∞)) := by
  intro Γ V Γm mode out weight w support edge marks leg κ reserve B sourceCost Δ torus project raw plane hmass hcost
  by_cases hmark : ∃ (root : V) (f : E), rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f.val) ∈
      torusFirstTreesInputSourceEdges (i.val.2 root)
  · obtain ⟨root, f, hf⟩ := hmark
    obtain ⟨p, hi, hproj, hedge, hsmall, hcharts⟩ :=
      hmsosSampledUVRegularTuple_exists_pinnedCharts F hT E a ha hN i root f hf L M
    let Labels := ∀ v, HmsosSampledUVLabel (p v)
    let input (b : Labels) v := hmsosSampledUVLabelInput (p v) (b v)
    let chart (b : Labels) v := hmsosSampledUVSourceChart (input b v)
    let hj (b : Labels) v : Set.InjOn (quotientHex Γ)
        (rgPlanarPatternSupportFinset (chart b v).1 : Set HexVertex) := by
      rw [(hcharts v (b v)).1]
      exact hi v
    let patch (b : Labels) v := (firstTreeCanonicalInputData L M (chart b v)).2.2
    let ST (b : Labels) v := torusFirstStepCanonicalProjectedPatch T L M (chart b v) (hj b v)
    let K (b : Labels) v := rgTorusPatchMatrix (ST b v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let bare (b : Labels) v := (input b v).elim (firstTreeCanonicalInputCoefficient Q w y)
      (fun e => rgPlanarBerezinEdgeCoefficient w y (torusFirstStepSourceEdge e))
    let ΦT (b : Labels) := ((i.val.1 + 1).factorial : ℂ)⁻¹ *
      ∏ v, hmsosSampledUVSourceWordPhase L M (input b v) * (bare b v / (K b v).det)
    let ΦP (b : Labels) := ((i.val.1 + 1).factorial : ℂ)⁻¹ *
      ∏ v, hmsosSampledUVSourceWordPhase L M (input b v) *
        (hmsosSampledUVPlanarBase Q D.weights (input b v) / (selectedPatchMatrix (patch b v) D.weights).det)
    let Φ (b : Labels) : HmsosSampledUVPrefactors (hmsosSampledUVSlotProduct L M (chart b) y) :=
      ⟨ΦT b, ΦP b, by
        unfold ΦP
        rw [hw]
        exact hmsosSampledUVPhysicalBarePrefactors_transport Q hT w y hy₀ hy₁ hy₂ L M (input b) (hj b)
          (fun v => (hcharts v (b v)).2.1)⟩
    let tLabel (b : Labels) U := Δ * hmsosSampledUVSelectedTorusCoordinate T L M cut fast z y out U
      (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) (input b) (bare b) (hj b)
    have ht U : torus U = ∑ b, tLabel b U :=
      hmsosSampledUVRegularTorusProjectedRow_eq_selected_of_patchDet Q hT y cut fast z out U
        (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) L M E A i.val p hi hproj
        (fun v P hP => (hsmall v P hP).2)
        (fun v P hP => lt_of_lt_of_le (i.property v P hP)
          (mul_le_mul_of_nonneg_right (ha.trans (min_le_left _ _)) (by positivity)))
        (fun b v => ((hcost v (p v) (hi v) (hproj v) (hsmall v)).1 (b v)).1)
    have hdetP (b : Labels) v : hmsosSampledUVPlanarBase Q D.weights (input b v) ≠ 0 →
        (selectedPatchMatrix (firstSourceCombinedData L M (input b v)).2.2 D.weights).det ≠ 0 := by
      rw [← hmsosSampledUVSourceChart_data, hw]
      exact ((hcost v (p v) (hi v) (hproj v) (hsmall v)).1 (b v)).2
    have H (b : Labels) := hmsosSampledUVPhysicalLabel_regularMass_le_of_fastBounds
      fast hfast s cD hs hs₀ hcD F hT L M (input b) (hj b) (fun v => (hcharts v (b v)).2.1)
      cut y hy₀ hy₁ hy₂ z hbare D member hw hkernel hrow c₀ η hc₀ hη ε r hε hr hrε hd hm hext
      p (fun v => (hcharts v (b v)).1.symm) E A hE root f hedge ρ hρ hA
      (bare b) (Φ b) rfl hprofile sites outputs houtputs
    choose pLabel hLabel using H
    have hp (U : Finset (Fin (2 * torusFirstStepSiteCount T))) (hU : U ∈ outputs) :
        plane U = ∑ b, pLabel b U := by
      let n := U.card - 2
      have hdeg := houtputs U hU
      have hn : U.card = n + 2 := by dsimp [n]; omega
      let enum := hmsosSampledUVRetainedSupportEnumeration U hn
      let o (j : Fin (n + 2)) : HexVertex :=
        (infraredTorusImageEquiv Γ ((out (enum j).val).1, 0), (out (enum j).val).2)
      obtain ⟨_, ho, hprojU, gen, hgen, hloc, hlabels⟩ :=
        hmsosSampledUVRetainedSupport_windowLabels T sites U hn
      have hpU := hmsosSampledUVProjectedRegularFibre_eq_sum_labelRows_of_patchDet
        Q hT D member L M sites E A a i p hi hproj
        (fun v P hP => (hsmall v P hP).1) o ho y
        (by rwa [abs_of_nonneg hr]) hq₀ hB₀ gen hgen hlabels
        (fun b => pLabel b U) hdetP hmass
        (fun b => by
          let row (data : V → Σ k t, SelectedPatchSupport k t) : Prop :=
            let degree v := (data v).1
            let localPatch v := (data v).2.2
            let words := firstTreePatchWord degree
            let label := firstTreeInputSlotLabel words
            let idx := firstTreePatchSlotIndex degree
            let colour j := (label j).2
            let wordFamily := firstTreeInputWordFamily words
            let H := HmsosSampledUVBBFHistoryIndex wordFamily colour
            let scalar := ((i.val.1 + 1).factorial : ℂ)⁻¹ *
              ∏ v, hmsosSampledUVSourceWordPhase L M (input b v) *
                (hmsosSampledUVPlanarBase Q D.weights (input b v) /
                  (selectedPatchMatrix (localPatch v) D.weights).det)
            let entry (hist : H) (d : (V → Γ) × (Fin (n + 2) → Γ)) :=
              let S := Finset.univ.image (fun j =>
                torusFirstStepImageOutputOccurrence ((o j).1 + (d.2 j).val, (o j).2))
              let window := firstTreeSupportWindowSize sites S
              let P v := hmsosSampledUVTranslateInput (d.1 v).val (p v)
              let shifted v := (localPatch v).translate (d.1 v).val
              let C := firstStepFamilyPatchCovariance shifted D member
              let ext := firstStepFamilyPatchConvolutionVector shifted D member 1
                (firstTreeWindowSite sites window)
              if Set.InjOn (QuotientAddGroup.mk' Γ) (hmsosSampledUVInputCells P : Set HexCoord) then
                hmsosSampledUVPlanarProjectionPhase out y r S *
                  hmsosSampledUVPlanarSourceIncrement E A P *
                  initialEndpoint_supportSign sites S * scalar *
                    hmsosSampledUVBBFHistoryEntry C wordFamily colour idx idx
                      (ext ∘ label) (gen d.2) hist
              else 0
            (∀ hist, Summable (fun d => ‖entry hist d‖)) ∧
              pLabel b U = ∑ hist, ∑' d, entry hist d
          have hrow : row (fun v => firstTreeCanonicalInputData L M (chart b v)) :=
            (hLabel b).1 U hn gen hgen hloc hlabels
          have hdata : (fun v => firstTreeCanonicalInputData L M (chart b v)) =
              (fun v => firstSourceCombinedData L M (input b v)) :=
            funext fun v => hmsosSampledUVSourceChart_data L M (input b v)
          exact Eq.mp (congrArg row hdata) hrow)
      change plane (Finset.univ.image (out.symm ∘ quotientHex Γ ∘ o)) = _ at hpU
      exact (congrArg plane hprojU).symm.trans hpU
    let cost (v : V) (b : HmsosSampledUVLabel (p v)) :=
      let input := hmsosSampledUVLabelInput (p v) b
      let chart := hmsosSampledUVSourceChart input
      let h : Set.InjOn (quotientHex Γ) (rgPlanarPatternSupportFinset chart.1 : Set HexVertex) := by
        rw [hmsosSampledUVLabelInput_chart_support (p v) b]
        exact hi v
      let patch := (firstTreeCanonicalInputData L M chart).2.2
      let K := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M chart h)
        (torusEntropyPatches_actualBerezinPatchKernel T w y)
      let bare := input.elim (firstTreeCanonicalInputCoefficient Q w y)
        (fun e => rgPlanarBerezinEdgeCoefficient w y (torusFirstStepSourceEdge e))
      ENNReal.ofReal (sourceCost v * lastMode_movingVacuumNodeBudget patch bare K.det c₀ B reserve)
    have hnode v : (∑ b, cost v b) ≤ activity (i.val.2 v) :=
      (hcost v (p v) (hi v) (hproj v) (hsmall v)).2
    have hleg : 1 ≤ ∑ v, ∑ x ∈ support v, leg x :=
      hmsosSampledUVRegularTuple_one_le_sourceLeg E i.val root f hf
    let incidence := ENNReal.ofReal (((i.val.1 + 1 : ℕ) : ℝ) * E.card + 2)
    let gain := ENNReal.ofReal (κ * Real.exp (-s * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant))))
    apply hmsosSampledUVPhysicalFibreMass_le_of_labelledCoordinates i.val.2
      torusFirstTreesInputSupport mode edge activity (fun v => HmsosSampledUVLabel (p v)) cost hnode
      outputs (fun U => ENNReal.ofReal (weight U)) torus plane tLabel pLabel
      (fun U _ => ht U) hp gain incidence leg hleg
    intro b
    have h := (hLabel b).2
    have hfactor (v : V) (C : RGTorusEdgeOrbit T → ℂ) :
        ((p v).project T (hi v)).elim (fun P => rgTorusPatternSourceMultiplier P C)
          (fun e => Complex.exp (C e) - 1) = torusFirstTreesInputSourceFactor C (i.val.2 v) := by
      rw [hproj]
      cases i.val.2 v <;> rfl
    have hsupport (v : V) :
        (firstTreePatchSupport (patch b v)).image (quotientHex Γm) = (support v).image mode :=
      (hcharts v (b v)).2.2
    let pinnedSource v := ((p v).project T (hi v)).elim
      (fun P => rgTorusPatternSourceMultiplier P (torusFirstStepProjectSources T E (fun _ => (ρ : ℂ))))
      (fun e => Complex.exp (torusFirstStepProjectSources T E (fun _ => (ρ : ℂ)) e) - 1)
    let shapeTree (supp : V → Finset (QuotientHexVertex Γm)) :=
      ∑ S : {S : Finset (ForestPair V) // S ∈ wickSpanningTrees},
        ∏ j : Fin i.val.1, firstTreeSupportEdge edge
          (supp (firstTreeLabelledParent S j)) (supp j.succ)
    let patchSupport v := (firstTreePatchSupport (patch b v)).image (quotientHex Γm)
    have hΔ (A' : CoefficientRgFiniteSource E) :
        (∏ v, ((p v).project T (hi v)).elim
          (fun P => rgTorusPatternSourceMultiplier P (torusFirstStepProjectSources T E A'))
          (fun e => Complex.exp (torusFirstStepProjectSources T E A' e) - 1)) =
        hmsosSampledUVTupleSource i.val.2 (torusFirstStepProjectSources T E A') := by
      unfold hmsosSampledUVTupleSource
      exact Finset.prod_congr rfl (fun v _ => hfactor v _)
    have hprojZero : torusFirstStepProjectSources T E (0 : CoefficientRgFiniteSource E) = 0 := by
      funext e
      simp [torusFirstStepProjectSources]
    have hdiff :
        (∏ v, ((p v).project T (hi v)).elim
          (fun P => rgTorusPatternSourceMultiplier P (torusFirstStepProjectSources T E A))
          (fun e => Complex.exp (torusFirstStepProjectSources T E A e) - 1)) -
        (∏ v, ((p v).project T (hi v)).elim
          (fun P => rgTorusPatternSourceMultiplier P (torusFirstStepProjectSources T E 0))
          (fun e => Complex.exp (torusFirstStepProjectSources T E 0 e) - 1)) = Δ := by
      rw [hΔ A, hΔ 0, hprojZero]
    let node v := lastMode_movingVacuumNodeBudget (patch b v) (bare b v) (K b v).det c₀ B reserve
    have hnode₀ (v : V) : 0 ≤ node v := by
      unfold node
      exact lastMode_movingVacuumNodeBudget_nonneg _ _ _ _ _ _ (by
        unfold B lastMode_ultravioletBoundaryCost lastMode_ultravioletExteriorCost
        positivity [Cf.externalMass_pos, Cf.scale_pos])
    have hκ : 0 ≤ κ := by dsimp [κ]; positivity [hfast.column_pos]
    have hsourceCost (v : V) : ‖pinnedSource v‖ = sourceCost v :=
      congrArg norm (hfactor v (torusFirstStepProjectSources T E (fun _ => (ρ : ℂ))))
    let Δp :=
      (∏ v, ((p v).project T (hi v)).elim
        (fun P => rgTorusPatternSourceMultiplier P (torusFirstStepProjectSources T E A))
        (fun e => Complex.exp (torusFirstStepProjectSources T E A e) - 1)) -
      (∏ v, ((p v).project T (hi v)).elim
        (fun P => rgTorusPatternSourceMultiplier P (torusFirstStepProjectSources T E 0))
        (fun e => Complex.exp (torusFirstStepProjectSources T E 0 e) - 1))
    let torusCoord U := hmsosSampledUVSelectedTorusCoordinate T L M cut fast z y out U
      (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) (input b) (bare b) (hj b)
    change (∑ U ∈ outputs, ENNReal.ofReal (weight U) *
      ENNReal.ofReal ‖Δp * torusCoord U - pLabel b U‖) ≤
      ENNReal.ofReal ((κ * Real.exp (-s * Real.sqrt ((T.scale : ℝ) /
        (24 * F.shapeConstant)))) * (((i.val.1 + 1 : ℕ) : ℝ) * E.card + 2)) *
      ((ENNReal.ofReal (∏ v, ‖pinnedSource v‖ * node v) * shapeTree patchSupport) /
        ((i.val.1 + 1).factorial : ℝ≥0∞)) at h
    rw [show Δp = Δ from hdiff] at h
    have hSupport (v : V) : patchSupport v =
        @Finset.image (QuotientHexVertex Γ) (QuotientHexVertex Γm) (Classical.decEq _) mode (support v) := by
      refine (hsupport v).trans ?_
      exact congrArg (fun dec => @Finset.image _ _ dec mode (support v)) (Subsingleton.elim _ _)
    have hmassEq := pinnedRegular_tree_mass_eq patchSupport
      (fun v => @Finset.image _ _ (Classical.decEq _) mode (support v)) edge (funext hSupport)
      (fun v => ‖pinnedSource v‖ * node v) (fun v => cost v (b v))
      (fun v => mul_nonneg (norm_nonneg _) (hnode₀ v))
      (fun v => congrArg (fun x => ENNReal.ofReal (x * node v)) (hsourceCost v))
    exact pinnedRegular_labelMass_le (mul_nonneg hκ (Real.exp_nonneg _)) hmassEq h
  · have hzero (U : Finset (Fin (2 * torusFirstStepSiteCount T))) : torus U - plane U = 0 :=
      hmsosSampledUVProjectedRegularFibre_defect_eq_zero_of_noOrbit Q hT D member L M sites
        cut fast z y E A a r i (fun v f hf => hmark ⟨v, f, hf⟩) U
    simp only [hzero, norm_zero, ENNReal.ofReal_zero, mul_zero, Finset.sum_const_zero]
    exact bot_le

end TiltedIsing.Impl.Transfer

end
