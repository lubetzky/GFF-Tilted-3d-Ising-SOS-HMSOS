-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAbsolute
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedActivities
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedInverseEntries
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedBand
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedReserves
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedShells
public import TiltedIsing.Impl.RG.GeneralFamilyCompactFirstStep
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartScale
import TiltedIsing.Impl.RG.CoefficientRgUniformKasteleynClass
import TiltedIsing.Impl.RG.MovingFirstIntegrationEffectiveNorm
import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
import Mathlib.Basic.Denumerable
import Mathlib.Tactic

/-! # Selected budgets for the planar vacuum on the baseline chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Filter Lozenge Transfer Weak51
open scoped ENNReal Matrix

/-- The ordinary and marked output budgets, the absolute compensated
norm and the expanded activities, all at the prescribed member. -/
@[expose] def VacuumPlanarSelectedActivitiesAt
    [LinearOrder FieldOccurrence] {s bStar : ℝ} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    {C : FirstStepFamilyConstants} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (K : FirstStepFamilyData (DressedSourceParameter s bStar) C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (z : DressedSourceParameter s bStar) (O : AdaptedInfraredCutoffData)
    (a b : {x : ℝ // 0 < x}) (κ ρ : ℝ) (ρm : NNReal) (B : ℝ≥0∞) (Rsrc dOrd δ : ℝ)
    (T : RGTorusShape) (e : CoefficientRgEdge) : Prop :=
  (∀ n (root : Fin (2*n)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm (firstStepFamilyCanonicalSourceSeriesTerm Q L M K z
          1 b.val (firstTreeWindowSite sites n) i) (firstTreeWindowOutput sites n) a.val root) ≤
            ENNReal.ofReal dOrd) ∧
  firstBulkSourceMarkedAbsoluteSeries (movingFirstStepMarkedTuple Q K L M sites z) a b ρm ≤ B ∧
  (∀ J, MovingFirstStepSourceDoubleSummable Q K L M sites z Rsrc J) ∧
  anchoredKernelNorm (movingFirstStepSignedKernel Q K L M 1 sites z) a b ≠ ⊤ ∧
  ∃ (hp : ∀ i j, i ≠ j → 2 * (movingNativeScale O.shell.dStar).val <
      momentumTorusDistance (O.shell.p i) (O.shell.p j))
    (hE : anchoredKernelNorm (vacuumPlanarOuterOrdinaryEnvelope Q K L M sites z) a b ≠ ⊤),
    let V := (vacuumPlanarOuterOrdinaryInteraction Q K L M sites z a b
      (movingNativeScale O.shell.dStar) O.shell.p hp hE).toJetKernel
    let J := JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet z.val)
    let A := vacuumPlanarCompensatedEnvelope V J
    let marked := vacuumPlanarOuterMarkedEnvelope Q K L M sites z
    let U : SourceWord → Raw := fun w => match w with
      | [] => A.value
      | f :: fs => firstStepOrderedSourceEndpoint marked O.shell.p (f,fs)
    let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let N := movingNativeChart O
    let g := sourceRGShellPairing N (adaptedInfraredShellMultiplier (physicalNativeShellChart N) 0)
    A.normAt κ ρ O.shell.dStar.val ≤ ENNReal.ofReal δ ∧
    (∀ {m : ℕ}, m ≤ 2 → ∀ typ : Fin m → Fin 3,
      Summable (fun j : (Σ n, CorrectionPositiveWord n m) × OrderedFieldRoot =>
        vacuumPlanarCorrectionSectorRoot gc U typ κ ρ (infraredScale O.shell 0/2) j.1 j.2)) ∧
      VacuumPlanarExpandedActivityMass gc g U T e

private theorem selectedBudgets_parameter_norm_le (y : PhysicalChartParameter) :
    ‖y‖ ≤ physicalChartParameterNorm y := by
  unfold physicalChartParameterNorm
  simp only [Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact (Real.sqrt_sq (norm_nonneg y.1)).symm.le.trans
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y.2.1‖, sq_nonneg ‖y.2.2‖]))
  · exact (Real.sqrt_sq (norm_nonneg y.2.1)).symm.le.trans
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2.2‖]))
  · exact (Real.sqrt_sq (norm_nonneg y.2.2)).symm.le.trans
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2.1‖]))

/-- The selected primitive bounds retain the same correction and native
line, Gram and point constants used to choose the absolute degree weight. -/
@[expose] def VacuumPlanarSelectedShellBudgets (O : AdaptedInfraredCutoffData)
    (κ Ci Cg Cp Ci' Cg' Cp' : ℝ) : Prop :=
  let s := infraredScale O.shell 0
  let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
  let N := movingNativeChart O
  let g := sourceRGShellPairing N (adaptedInfraredShellMultiplier (physicalNativeShellChart N) 0)
  Nonempty (JetKernelTreeShellControl gc κ s Ci Cg) ∧
  Nonempty (JetKernelTreeShellControl g κ (s/2) Ci' Cg') ∧
  (∀ l m : JetLeg × Pt, ‖gc.value l m‖ * jetKernelOneStepLineWeight κ s (l.2-m.2) ≤
    Cp * s ^ (1+(l.1.2.order+m.1.2.order))) ∧
  (∀ l m : JetLeg × Pt, ‖g.value l m‖ * jetKernelOneStepLineWeight κ (s/2) (l.2-m.2) ≤
    Cp' * (s/2) ^ (1+(l.1.2.order+m.1.2.order)))

/-- The selected budgets cover every compensated absolute norm up to `δ`.
In particular the two strict degree tests use the very same Gram constants
as the counted correction and native shell estimates. -/
@[expose] def VacuumPlanarSelectedNumericalBudgets (s b ρ δ Ci Cg Ci' Cg' Cp' : ℝ) : Prop :=
  let τ := Real.sqrt Cg / ρ
  let ratio := Ci/Cg
  8 * Real.sqrt Cg' ≤ ρ ∧
  1 / Real.sqrt 2 + τ ≤ 4/5 ∧ 1 / Real.sqrt 2 + 4*τ ≤ 1 ∧
  2 * ρ * Real.sqrt s / min 1 b < 1 ∧
  ∀ S : ℝ, 0 ≤ S → S ≤ δ →
    let t := ratio*S/2
    let x := 4*S + (4*jetKernelOneStepSelfConstant*τ^2*S + 2*S*t/(1-t))
    ratio*S ≤ 1/4 ∧ 2 * max (Cp'/Cg') (Ci'/Cg') * x < 1

/-- At fixed `ε` one outer chart, absolute degree reserve and packing precede
temperature. Their members have the full bare mass, the two reduced spatial
inverse reserves, and the expanded compensated correction and native mass.
The scale lower bound is that of the planar baseline. -/
theorem vacuumPlanar_selectedBudgets
    [LinearOrder FieldOccurrence] (family : Family) (hfam : Admissible family)
    (ε : ConditionalRGDegreeParameter) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (C : FirstStepFamilyConstants) (d : ℝ) (hd : 0 < d)
      (angle : ∀ i : W.weights, d ≤ liquidRootAngle₁ i.val / 4)
      (s a b : {x : ℝ // 0 < x})
      (fast : W.weights → DressedDispersionSourceFastFamily)
      (chart : ∀ i, DressedSourceParameter (fast i).s₀.val (fast i).bStar → AdaptedInfraredCutoffData)
      (cutoff : W.weights → TorusFirstStepCutoff)
      (data : ∀ i, FirstStepFamilyData
        (DressedSourceParameter (fast i).s₀.val (fast i).bStar) C)
      (L : ℕ+) (matchings : W.weights → Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
      (κ ρ : ℝ) (ρm : NNReal) (B : ℝ≥0∞) (Rsrc dOrd δ Mline : ℝ)
      (κShell Ci Cg Cp Ci' Cg' Cp' : ℝ),
    d = C.scale ∧ b.val = 16 / ε.val ∧ 0 < κ ∧ 0 < ρ ∧ 0 < ρm ∧ B < ⊤ ∧
    0 < Rsrc ∧ 0 < dOrd ∧ 0 < δ ∧ 0 ≤ Mline ∧
    κ ≤ κShell ∧ 0 < Cp' ∧
    VacuumPlanarSelectedNumericalBudgets s.val b.val ρ δ Ci Cg Ci' Cg' Cp' ∧
    (∀ i, (fast i).s₀ = s ∧ (cutoff i).profile = firstParametersProfile ∧
      (cutoff i).cutoff = firstParametersCutoff i.val d hd (angle i) ∧
      (data i).weights = i.val ∧
      firstStepFamilyMovingSupportConstant (fast i).source * s.val ≤ d ∧
      2 * d < firstIntegrationBoundaryScale i.val ∧
      d + max ‖liquidRootPlus i.val‖ ‖liquidRootMinus i.val‖ < Real.pi ∧
      6 * d < ‖liquidRootPlus i.val - liquidRootMinus i.val‖ ∧
      ∀ z, S2PhysicalChart (fast i) z (chart i z) ∧
        (∀ x, (data i).covariance.kernel z x =
          dressedSourceFastSpatialMatrixElement (fast i) z x) ∧
        (sourceFastSetup (fast i) z).mu = kasteleynSymbol i.val ∧
        (∀ k, (data i).externalMultiplier z k =
          firstStepFamilyPeriodicExternal i.val firstParametersProfile.toFun (2 * C.scale) k) ∧
        VacuumPlanarSelectedShellBudgets (chart i z) κShell Ci Cg Cp Ci' Cg' Cp' ∧
        ∀ j w : Fin 2,
          let P := sourceFastSetup (fast i) z
          let O := chart i z
          let Cj := vacuumPlanarSectionDiagonal O j w
          let G := physicalTorusUVLocalCorrection P O j w
          let f (x : ℤ × ℤ) := shellInverseFourierInterpolation
            (fun q => Cj q * vacuumPlanarSectionJet P w q)
            (rgIntegerDisplacement x)
          let c (x : ℤ × ℤ) := shellInverseFourierInterpolation Cj (rgIntegerDisplacement x)
          (∀ q, 1 + Cj q * vacuumPlanarSectionJet P w q ≠ 0) ∧
          (∀ q, G q ≠ 0 → ‖O.shell.p w‖ + ‖q‖ < Real.pi) ∧
          Summable (fun x => ‖f x‖) ∧ (∑' x, ‖f x‖) ≤ 1/2 ∧
          (∀ x, ‖c x‖ ≤ Mline) ∧
          (∀ x, ‖shellInverseFourierInterpolation G (rgIntegerDisplacement x)‖ ≤ Mline) ∧
          ∀ (V : Finset (ℤ × ℤ)),
            (1 + Matrix.of (fun x y : V => f (x.val-y.val))).det ≠ 0 ∧
            ∀ x y : V, ‖((1 + Matrix.of (fun x y : V => f (x.val-y.val)))⁻¹ *ᵥ
              (fun k : V => c (k.val-y.val))) x‖ ≤ 2*Mline) ∧
    ∀ᶠ β : ℝ in atTop, let D := family.D.slice β
      ∃ (hβ : β ∈ D.betaRange) (N : ℕ),
      ∀ (θ : family.K) (i : W.weights) (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
      ∀ y : Fin 3 → ℂ, y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (S : LastModeMovingCoordinates T y) (hS : S.family = fast i),
      let ξ := θ.val
      let hξ := coefficientRgSlopeMemSlice family.range θ.property β
      let Q := Classical.choice (propFermionInputCoefficientSplitting D β hβ ξ hξ)
      let z : DressedSourceParameter (fast i).s₀.val (fast i).bStar := hS ▸ S.member
      let O := chart i z
      let s₀ := infraredScale (physicalKernelChart (movingNativeChart O) false).shell 0
      cstar ≤ (T.scale : ℝ) * s₀ →
      ∀ e : CoefficientRgEdge,
        VacuumBarePlanarJointAbsoluteMass D β ξ (cutoff i).cutoff.weights S O (fun _ => e) ∧
        VacuumPlanarSelectedActivitiesAt Q (data i) L (matchings i) sites z O
          a b κ ρ ρm B Rsrc dOrd δ T e := by
  let b : {x : ℝ // 0 < x} := ⟨16/ε.val, by positivity [ε.property.1]⟩
  have hb : 1 ≤ b.val := (le_div_iff₀ ε.property.1).2 (by linarith [ε.property.2])
  have hb' : 4 / ε.val ≤ b.val :=
    div_le_div_of_nonneg_right (by norm_num) ε.property.1.le
  obtain ⟨_,_,support,_,_,hsupport,_,hclass⟩ :=
    coefficientRgKasteleynMovingClass_uniform_with_outerCutoff_and_envelopes_of_cap W b.property.le
  obtain ⟨P₀,hP₀,hpressure⟩ := freeDimerPressure_uniform_lowerBound W
  obtain ⟨capBare,hcapBare,hBare⟩ := physicalVacuumBarePlanarCutoff_jointMass_of_supportBound_and_externalInputs
    family.D hexistence hparity (fun i : W.weights => i.val) support P₀ hsupport hP₀
      (fun i => hpressure i.val i.property)
  obtain ⟨capG, κG, Ci,Cg,Cp,Ci',Cg',Cp',hcapG,hκG,hCi,hCg,hCp,hCi',hCg',hCp',hShell⟩ :=
    vacuumPlanar_selectedShells_of_supportBound support hsupport
  obtain ⟨capM,hcapM,hMline⟩ := vacuumPlanarAbsorbedChartMass_of_supportBound support P₀ hsupport hP₀
  obtain ⟨capF,_,hcapF,_,hFactor⟩ := physicalVacuumPlanarSection_uniform_of_supportBound support hsupport
  let cap₀ := min (min capBare capG) (min capM capF)
  have hcap₀ : 0 < cap₀ := lt_min (lt_min hcapBare hcapG) (lt_min hcapM hcapF)
  obtain ⟨ρ,δ,cap,hρ,hδ,hcap,hcap',hρg,⟨ha,haτ⟩,hres⟩ :=
    vacuumPlanar_selectedNumericalReserves ε (Cpoint' := Cp') (Cinv := 16*Ci+Ci')
      hCi hCg hCi' hCg' (by positivity) hcap₀
  obtain ⟨t,ht,hclass⟩ := hclass 1 one_pos
  let u := min t cap
  have hu : 0 < u := lt_min ht hcap
  obtain ⟨d,hd,hdCap,hangle,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hgeometry,_,_,_⟩ :=
    generalFamilyCompactFirstStep_onWeights_of_externalInputs family hfam ε W
      (mul_pos hsupport hu) hexistence hparity hbulk
  let s : {x : ℝ // 0 < x} := ⟨d/support, div_pos hd hsupport⟩
  have hs : s.val ≤ u := (div_le_iff₀ hsupport).mpr (by
    simpa only [mul_comm] using hdCap.trans (min_le_left _ _))
  have hsCap := hs.trans (min_le_right _ _)
  have hs₀ := hsCap.trans hcap'
  obtain ⟨hs₁,hdegree,hr,hInv,hComp,hsmall⟩ := hres s.val s.property hsCap
  obtain ⟨C,K,_,_,_,_,hscale,_,_,_,hspatial,_,_,hactual⟩ :=
    hclass s (hs.trans (min_le_left _ _)) t ht le_rfl
  have hCd : C.scale = d := hscale.trans (by
    change support * (d/support) = d
    rw [mul_comm, div_mul_cancel₀ _ hsupport.ne'])
  choose wt hs' hb'₀ hzero hbzero houter hsup hw hcov hprofile _ hbound hsep using hactual
  let ff (i : W.weights) := kasteleynMovingFastFamilyOf i.val (wt i) s t ht (hs' i) (hb'₀ i)
  let zf (i : W.weights) : DressedDispersionSourceExactZeroFamily :=
    ⟨(ff i).source,s,t,ht,hzero i,hbzero i⟩
  obtain ⟨O,hO⟩ := movingNativeCharts_of_commonScale zf s (fun _ => rfl) houter
  have hchart (i : W.weights) (z : DressedSourceParameter s.val t) :
      S2PhysicalChart (ff i) z (O i z) := by
    obtain ⟨h,_,hp,hD,hL,hA,hχ,_,_⟩ := hO i z
    exact ⟨h,hp,congrFun hD,hL,hA,hχ⟩
  have hsup' (i : W.weights) : firstStepFamilyMovingSupportConstant (ff i).source ≤ support :=
    (mul_right_cancel₀ s.property.ne' ((hsup i).symm.trans hscale)).le
  have hboundary (i : W.weights) : 2*d < firstIntegrationBoundaryScale i.val := by
    have h := hbound i
    rw [hCd] at h
    linarith only [h, firstIntegrationBoundaryScale_pos i.val]
  have hdsep (i : W.weights) : 6*d < ‖liquidRootPlus i.val - liquidRootMinus i.val‖ := (hgeometry i).1
  have hseam (i : W.weights) : d + max ‖liquidRootPlus i.val‖ ‖liquidRootMinus i.val‖ < Real.pi := by
    linarith only [(hgeometry i).2, hd]
  let cut (i : W.weights) : TorusFirstStepCutoff :=
    ⟨firstParametersCutoff i.val d hd (hangle i.val i.property), firstParametersProfile,
      firstParametersCutoff_usesProfile i.val d hd (hangle i.val i.property),
      (by change d < firstIntegrationBoundaryScale i.val; linarith only [hboundary i, hd]),
      hboundary i, hdCap.trans (min_le_right _ _)⟩
  obtain ⟨L,M,hBare⟩ := hBare C s (hs₀.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨m,_,hm,_,_,hFull⟩ := hMline C s (hs₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
  let Mline := Cp+Cp'+m
  have hMline : 0 ≤ Mline := by dsimp [Mline]; positivity
  obtain ⟨shapes,H₀,hH₀,hshapes⟩ := hfam.2.1
  let H := max 1 H₀
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨a,ρm,B,Rsrc,hρm,hB,hRsrc,hOuter⟩ :=
    vacuumPlanar_outerAbsoluteBudgets_of_spatialInputs hexistence hparity K family.D b hb hspatial
  let sites : ℕ ≃ HexCoord := (Denumerable.eqv (ℤ × ℤ)).symm
  let κ : {x : ℝ // 0 < x} := ⟨min κG (a.val/8), lt_min hκG (by positivity [a.property])⟩
  let η := a.val / 2
  let A := (s.val^2)⁻¹ * (16*(1+4/η^2+24/η^4))
  have hA : 0 < A := by dsimp [A,η]; positivity [s.property,a.property]
  let dOrd := δ/(2*A)
  have hOrd : 0 < dOrd := by dsimp [dOrd]; positivity
  have hOrdEq : A*dOrd = δ/2 := by dsimp [dOrd]; field_simp [hA.ne']
  have hsp : 2 * κ.val * Real.sqrt s.val + η ≤ a.val := by
    have hr : Real.sqrt s.val ≤ 1 := by simpa using Real.sqrt_le_sqrt hs₁
    have hk : κ.val ≤ a.val/8 := min_le_right _ _
    have hκs := mul_le_of_le_one_right κ.property.le hr
    rw [mul_assoc]
    calc
      _ ≤ 2 * (a.val/8) + η := add_le_add
        (mul_le_mul_of_nonneg_left (hκs.trans hk) (by norm_num : (0 : ℝ) ≤ 2)) le_rfl
      _ ≤ a.val := by dsimp only [η]; linarith only [a.property]
  have hScale (i) (z) : infraredScale (O i z).shell 0 = s.val := by
    simp only [infraredScale,pow_zero,div_one]
    exact congrArg Subtype.val (hO i z).1
  have hY (i : W.weights) (z : DressedSourceParameter s.val t) : ‖z.val‖ ≤ s.val := by
    have ht₁ : t ≤ 1 := (ff i).bStar_small.trans (dressedSourceFastScale_spec (ff i).source).2.2.2.2
    exact (selectedBudgets_parameter_norm_le z.val).trans (z.property.trans
      (mul_le_of_le_one_left s.property.le ht₁))
  have hG (i : W.weights) (z : DressedSourceParameter s.val t) :=
    hShell i.val (ff i) rfl (hsup' i) (hs₀.trans ((min_le_left _ _).trans (min_le_right _ _)))
      z (O i z) (hchart i z)
  have hnum : VacuumPlanarSelectedNumericalBudgets s.val b.val ρ δ Ci Cg Ci' Cg' Cp' :=
    ⟨hρg, ha, haτ, hr, hsmall⟩
  refine ⟨C,d,hd,fun i => hangle i.val i.property,s,a,b,ff,O,cut,K,L,M,sites,κ.val,ρ,ρm,B,Rsrc,dOrd,δ,
    Mline,κG,Ci,Cg,Cp,Ci',Cg',Cp',hCd.symm,rfl,κ.property,hρ,hρm,hB,hRsrc,hOrd,hδ,hMline,
    min_le_left _ _,hCp',hnum,?_,?_⟩
  · intro i
    refine ⟨rfl,rfl,rfl,hw i,(hsup i).symm.trans hCd |>.le,hboundary i,hseam i,hdsep i,?_⟩
    intro z
    refine ⟨hchart i z,hcov i z,kasteleynMovingFastFamilyOf_mu i.val (wt i) s t ht (hs' i) (hb'₀ i) z,
      hprofile i z,hG i z,?_⟩
    intro j w
    obtain ⟨⟨Gc⟩,⟨Gn⟩,hc,hn⟩ := hG i z
    rw [hScale i z] at Gc Gn hc hn
    obtain ⟨hrow,hrowmass,hdet⟩ := vacuumPlanar_selectedInverseRows_of_controls
      (sourceFastSetup (ff i) z) (O i z) s.val κG Ci Cg Ci' Cg' rfl (hY i z) Gc Gn hInv j w
    obtain ⟨hb,hentries⟩ := vacuumPlanar_selectedInverseEntries_of_controls
      (sourceFastSetup (ff i) z) (O i z) hκG.le s.property hs₁ hCp.le hCp'.le hc hn j w hrow hrowmass
    have hne := (hFactor i.val (ff i) rfl (hsup' i)
      (hs₀.trans ((min_le_right _ _).trans (min_le_right _ _))) z (O i z) (hchart i z)).1 j w
    have hmass := (hFull i.val (ff i) z (O i z) (K i) rfl (hsup' i) rfl (hchart i z) (hcov i z)).2.1 j w
    exact ⟨hne, vacuumPlanar_selectedExteriorBand (ff i) z (O i z) (hchart i z) i.val d rfl
      ((hsup i).symm.trans hCd).le (hseam i) j w, hrow, hrowmass,
      fun x => (hb x).trans (le_add_of_nonneg_right hm),
      fun x => (vacuumPlanar_selectedAbsorbedEntries_le_of_fourierMass (ff i) z (O i z) j w
        hmass (rgIntegerDisplacement x)).trans (le_add_of_nonneg_left (add_nonneg hCp.le hCp'.le)),
      fun V => ⟨hdet V, fun x y => (hentries V x y).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm) (by norm_num))⟩⟩
  · filter_upwards [hBare, hOuter dOrd hOrd, hfam.2.2.1, hshapes] with β hBare hOuter hβ hshapes
    intro D
    obtain ⟨N,hN⟩ := hshapes
    refine ⟨hβ,N,?_⟩
    intro θ i T hT hN' y _ _ _ S hS ξ hξ Q z chart s₀ hsize e
    have hsize' : cstar ≤ (T.scale : ℝ) * (infraredScale chart.shell 0 / 2) := by
      simpa only [s₀, physicalKernelChart, physicalNativeShellChart, movingNativeChart,
        movingNativeScale, infraredScale, pow_zero, div_one] using hsize
    obtain ⟨ho,hm,hsum⟩ := hOuter hβ ξ hξ Q i z L (M i) sites
    have hSigned := movingFirstStepSignedKernel_anchoredNorm_le_of_marked Q L (M i) (K i) z
      sites a b (ENNReal.ofReal dOrd) ENNReal.ofReal_ne_top ho
    have hp : ∀ u v, u ≠ v → 2 * (movingNativeScale chart.shell.dStar).val <
        momentumTorusDistance (chart.shell.p u) (chart.shell.p v) := by
      intro u v huv
      have hs := chart.shell.zero_separation
      have hpos := chart.shell.dStar.property
      fin_cases u <;> fin_cases v
      · exact (huv rfl).elim
      · exact (show 2*(movingNativeScale chart.shell.dStar).val ≤ 8*chart.shell.dStar.val by
          change 2*(chart.shell.dStar.val/2) ≤ _; linarith only [hpos]).trans_lt hs
      · rw [momentumTorusDistance_comm]
        exact (show 2*(movingNativeScale chart.shell.dStar).val ≤ 8*chart.shell.dStar.val by
          change 2*(chart.shell.dStar.val/2) ≤ _; linarith only [hpos]).trans_lt hs
      · exact (huv rfl).elim
    obtain ⟨⟨Gc'⟩,⟨Gn'⟩,hc',hn'⟩ := hG i z
    have hk : κ.val ≤ κG := min_le_left _ _
    let Gc := Gc'.shrinkSpatialExponent κ.property.le hk
    let Gn := Gn'.shrinkSpatialExponent κ.property.le hk
    have hpoint (scale : ℝ) (x : ℤ × ℤ) :
        jetKernelOneStepLineWeight κ.val scale x ≤ jetKernelOneStepLineWeight κG scale x :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _))
    let gc := sourceRGShellPairing chart (movingNativeCorrectionSymbol chart)
    have hcp' (l m : JetLeg × Pt) : ‖gc.value l m‖ *
        jetKernelOneStepLineWeight κ.val (infraredScale chart.shell 0) (l.2-m.2) ≤
          Cp * infraredScale chart.shell 0 ^ (1+(l.1.2.order+m.1.2.order)) :=
      (mul_le_mul_of_nonneg_left (hpoint (infraredScale chart.shell 0) (l.2-m.2))
        (norm_nonneg (gc.value l m))).trans (hc' l m)
    let N := movingNativeChart chart
    let g := sourceRGShellPairing N (adaptedInfraredShellMultiplier (physicalNativeShellChart N) 0)
    have hpn' (l m : JetLeg × Pt) : ‖g.value l m‖ *
        jetKernelOneStepLineWeight κ.val (infraredScale chart.shell 0/2) (l.2-m.2) ≤
          Cp' * (infraredScale chart.shell 0/2) ^ (1+(l.1.2.order+m.1.2.order)) :=
      (mul_le_mul_of_nonneg_left (hpoint (infraredScale chart.shell 0/2) (l.2-m.2))
        (norm_nonneg (g.value l m))).trans (hn' l m)
    have hsc : chart.shell.dStar.val = s.val := congrArg Subtype.val (hO i z).1
    have hcomp : A*dOrd + (6*ρ^2+ρ^4)*s.val ≤ δ := by rw [hOrdEq]; linarith only [hComp]
    obtain ⟨hE,hEnv,hSector,hMass⟩ := vacuumPlanar_expandedActivityMass_of_selectedReserves
      Q (K i) L (M i) sites z chart ε a b κ ρ ρm B hρm hB hm hp η dOrd δ (by positivity [a.property])
        hOrd.le ho (by rw [hsc]; exact hs₁) hρ (by rw [hsc]; exact hsp) hb'
        (by rw [hsc]; exact hdegree) (by rw [hsc]; exact hY i z)
        (by rw [hsc]; exact hcomp) Gc hcp' g Gn hpn' hCp'.le hρg ha haτ
        (by rw [hsc]; exact hr) hsmall
    refine ⟨?_,ho,hm,hsum,(hSigned.trans_lt ENNReal.ofReal_lt_top).ne,hp,hE,hEnv,hSector,
      hMass T H cstar hH hcstar ((hH₀ T ((hN T hN').mp hT)).trans (le_max_right _ _)) hsize' e⟩
    cases S with
    | mk F' z' discarded order J t' scale hscale' =>
      change F' = ff i at hS
      subst F'
      let S : LastModeMovingCoordinates T y := ⟨ff i,z',discarded,order,J,t',scale,hscale'⟩
      have h := hBare hβ ξ hξ Q S (O i z') i (K i) (hw i) rfl (hsup' i) rfl
        (hchart i z') (hcov i z') (fun _ => e)
      change VacuumBarePlanarJointAbsoluteMass (family.D.slice β) β ξ i.val S (O i z') (fun _ => e)
      rwa [hw i] at h

end TiltedIsing.Impl.RG.Packet3

