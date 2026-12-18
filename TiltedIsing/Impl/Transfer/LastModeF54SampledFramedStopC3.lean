-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledFramedStop
public import TiltedIsing.Impl.Transfer.LastModeF54SampledConvergenceC3
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3MatchedAssembly
import TiltedIsing.Impl.RG.WitnessMovingC3Determinant
import all TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalNormalization
import all TiltedIsing.Impl.Transfer.DeletedDeterminantComparison
import TiltedIsing.Impl.RG.InfraredShellInstanceNonvacuity
import Mathlib.Tactic

/-! # Quadratic normalization and compact stopping on the C.3 chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge RG.Weak51 RG.Packet3
open TiltedIsing.Impl.Reference.GMT17NativeShell (unitProfile)

set_option backward.isDefEq.respectTransparency false in
/-- Uniform quadratic and active denominator bounds on the compact C.3 family. -/
theorem lastMode_sampledCompactQuadraticAndDenominators_of_scaleC3
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (hscale : ∀ w, (F w).s₀.val = s.val)
    (hchart : ∀ w, (F w).source.chart = (kasteleynDressedDispersionSourceDataC3 w.val.toLiquidHoneycombWeights).chart)
    {H lo Vcap hi Q : ℝ} (hH : 0 < H) (hlo : 0 < lo) (hVcap : 0 ≤ Vcap) (hQ : 0 ≤ Q) :
    ∃ I c ε K₂ K : ℝ, 0 < I ∧ 0 < c ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧ 0 ≤ K₂ ∧ 0 ≤ K ∧
    ∀ (w : W) (a : DressedSourceParameter (F w).s₀.val (F w).bStar) (D : AdaptedInfraredCutoffData),
    D.A = dressedSourceAdaptedCoordinateEquiv (F w).toSmall a →
    D.shell.D = physicalDressedDispersion ((F w).physicalSetup a) →
    (D.shell.p 0 = physicalDispersionPlusCenter ((F w).physicalSetup a) ∧
      D.shell.p 1 = physicalDispersionMinusCenter ((F w).physicalSetup a)) →
    D.shell.dStar.val = s.val → D.shell.chi = unitProfile →
    ‖D.A.symm.toContinuousLinearMap‖ ≤ I ∧
    ∀ (Hflow : SourceCriticalHistory) (η : ℝ), 0 ≤ η → η ≤ ε →
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
    (∀ j, |R.z (j + 1)| ≤ η) →
    (∀ j, 0 < R.Z j) ∧
    (∀ j (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff D (j + 1) q ≠ 0 →
      ∀ a : ℝ, |a| ≤ ε → c * R.Z j * momentumNorm q ≤ ‖(R.Z j : ℂ) *
        (1 + (a : ℂ) * (adaptedInfraredCutoff D (j + 1) q : ℂ)) * linearDispersion D.shell ν q +
        (localDispersion D.shell ν q - linearDispersion D.shell ν q)‖) ∧
    ‖lastMode_sampledQuadraticDensity D Hflow‖ ≤ K₂ * η ∧
    LastModeSampledQuadraticConverges D Hflow ∧
    ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
    rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
    (rgTorusVolume T : ℝ) ≤ Vcap * (T.scale : ℝ)^2 →
    lo ≤ (T.scale : ℝ) * infraredScale D.shell (S.J + 1) →
    (T.scale : ℝ) * infraredScale D.shell (S.J + 1) ≤ hi →
    (∀ ν, D.shell.p ν = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member) ν) →
    adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff (sourceFastSetup S.family S.member) →
    let q ν := physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν)
    (∀ ν, ‖q ν‖ ≤ Q / (T.scale : ℝ)) →
    (∀ j ≤ S.J + 1, ∀ ν, adaptedInfraredCutoff D j (q ν) = 1) →
    ∀ (ω : Fin S.discarded → Fin 2),
    let x i := physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))
    (∀ i, 0 < adaptedInfraredCutoff D 0 (x i)) →
    ‖(∑ j ∈ Finset.range S.J, ∑ i,
        lastModeGridQuadraticLog D (R.Z j) (R.z (j + 1)) (j + 1) (ω i) (x i)) +
      2 * (∑ j ∈ Finset.range S.J, Complex.log (1 + (R.z (j + 1) : ℂ))) -
      (rgTorusVolume T : ℂ) * lastMode_sampledQuadraticDensity D Hflow‖ ≤ K * η := by
  obtain ⟨I, U, c, A, B, hI, hU, hc, hA, hB, geom⟩ :=
    lastMode_sampledCompactDispersionBounds_of_scaleFloorC3 W hW F s.val s.property
      (fun w => (hscale w).ge) hchart
  let Index := {x : Σ w : W, DressedSourceParameter (F w).s₀.val (F w).bStar ×
    AdaptedInfraredCutoffData //
      let D := x.2.2
      D.A = dressedSourceAdaptedCoordinateEquiv (F x.1).toSmall x.2.1 ∧
      D.shell.D = physicalDressedDispersion ((F x.1).physicalSetup x.2.1) ∧
      (D.shell.p 0 = physicalDispersionPlusCenter ((F x.1).physicalSetup x.2.1) ∧
       D.shell.p 1 = physicalDispersionMinusCenter ((F x.1).physicalSetup x.2.1)) ∧
      D.shell.dStar.val = s.val ∧ D.shell.chi = unitProfile}
  let chart (i : Index) := i.val.2.2
  have hgeom (i : Index) :=
    geom i.val.1 i.val.2.1 (chart i) i.property.1 i.property.2.1 i.property.2.2.1
  have hs (i : Index) : (chart i).shell.dStar.val = s.val := i.property.2.2.2.1
  obtain ⟨_, C, Rc, hC, hRc, hχ⟩ := isGevreyTwo_ofReal TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey
  have hcut (i : Index) : ∀ n x,
      ‖iteratedFDeriv ℝ n (fun x => ((chart i).shell.chi x : ℂ)) x‖ ≤
        C * Rc ^ n * (Nat.factorial n : ℝ)^2 := by
    rw [show (chart i).shell.chi = unitProfile from i.property.2.2.2.2]
    exact hχ
  obtain ⟨εd, cd, hεd, hquarter, hcd, denom⟩ :=
    lastMode_sampledActiveDenominator_uniform_of_dispersionBounds chart s hI hc hA hB
      (fun i => (hgeom i).1) hs (fun i => (hgeom i).2.2)
  obtain ⟨εq, K₂, K, hεq, hK₂, hK, quad⟩ :=
    LastModeMovingCoordinates.sampledQuadraticNormalization_uniform_of_dispersionBounds
      chart s hI hc hA hB (fun i => (hgeom i).1) hs (fun i => (hgeom i).2.2)
      hU hC hRc (fun i => (hgeom i).2.1) hcut hH hlo hVcap hQ (hi := hi)
  obtain ⟨εm, _, M, hεm, _, hM, residual⟩ :=
    lastMode_sampledResidualGrid_bulkError_uniform_of_dispersionBounds chart s hI hc hA hB
      (fun i => (hgeom i).1) hs (fun i => (hgeom i).2.2)
      hU hC hRc (fun i => (hgeom i).2.1) hcut hH hlo hVcap (hi := hi)
  refine ⟨I, cd, min εd (min εq εm), K₂, K, hI, hcd, lt_min hεd (lt_min hεq hεm),
    (min_le_left _ _).trans hquarter, hK₂, hK, ?_⟩
  intro w a D hAeq hD hcenter houter hprofile
  let i : Index := ⟨⟨w, a, D⟩, hAeq, hD, hcenter, houter, hprofile⟩
  refine ⟨(hgeom i).1, ?_⟩
  intro Hflow η hη hηε R hrat
  obtain ⟨hZ, hb⟩ := denom i Hflow (fun j => (hrat j).trans (hηε.trans (min_le_left _ _)))
  refine ⟨hZ, fun j ν q hq hχ t ht => hb j ν q hq hχ t (ht.trans (min_le_left _ _)), ?_⟩
  have hηq := hηε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηm := hηε.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hDensity, hGrid⟩ := quad i Hflow η hη hηq hrat
  have hPoint := (residual i Hflow η hη hηm hrat).1
  refine ⟨hDensity, ?_, hGrid⟩
  exact lastMode_sampledQuadraticDensity_summable_of_pointwiseResidual (2 * I) s.val M
    (by positivity) s.property.le hM D Hflow η hη
    (hηε.trans ((min_le_left _ _).trans hquarter))
    (mul_le_mul_of_nonneg_left (hgeom i).1 (by norm_num)) houter.le hrat hPoint

/-- Compact stop data at the prescribed lower endpoint on the C.3 chart. -/
@[expose] def LastModeSampledCompactStopAtC3
    {W : Set NormalizedLiquidWeight} (F : W → DressedDispersionSourceExactZeroFamily)
    (s : {x : ℝ // 0 < x}) (H lo : ℝ) : Prop :=
    ∃ I slope cTerm ε K₂ K : ℝ, ∃ N : ℕ,
      0 < I ∧ 0 < slope ∧ 0 < cTerm ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧ 0 ≤ K₂ ∧ 0 ≤ K ∧
      ∀ (w : W) (M : LastModeSampledNormalizationMember (F w)),
      let D := M.chart
      let P := (F w).physicalSetup M.param
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D M.history.lambda)
      D.shell.dStar.val = s.val → D.shell.chi = unitProfile →
      adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff P →
      ∀ η : ℝ, 0 ≤ η → η ≤ ε → (∀ j, |R.z (j + 1)| ≤ η) →
      (∀ j, 0 < R.Z j) ∧ ‖D.A.symm.toContinuousLinearMap‖ ≤ I ∧
      (∀ ν, ‖D.shell.differential ν‖ ≤ slope) ∧
      ‖lastMode_sampledQuadraticDensity D M.history‖ ≤ K₂ * η ∧
      LastModeSampledQuadraticConverges D M.history ∧
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N ≤ T.scale →
      ∀ y : Fin 3 → ℂ, ∃ S : LastModeMovingCoordinates T y,
        (⟨S.family, S.member⟩ : Σ G : DressedDispersionSourceFastFamily,
          DressedSourceParameter G.s₀.val G.bStar) = ⟨(F w).toFast, M.param⟩ ∧
        lo ≤ (T.scale : ℝ) * infraredScale D.shell (S.J + 1) ∧
        (T.scale : ℝ) * infraredScale D.shell (S.J + 1) ≤ 2 * lo ∧
        (∀ ν, rgFourierProjection (D.shell.p ν + S.q ν) = S.mode ν ∧
          ‖S.q ν‖ = dist (S.mode ν) (rgFourierProjection (D.shell.p ν))) ∧
        (∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
          (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν)) ∧
        (∀ ν, witnessMovingModeCutoff T y (sourceFastSetup S.family S.member)
          (S.order (Fin.natAdd S.discarded ν)).val = 1) ∧
        (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          (rgFourierProjection (D.shell.p ν)) (S.mode ν)) ∧
        (∀ j ≤ S.J + 1, ∀ ν, adaptedInfraredCutoff D j (S.q ν) = 1) ∧
        S.mode 0 ≠ S.mode 1 ∧
        S.scale = (Real.sqrt ((T.scale : ℝ) / R.Z S.J) : ℂ) ∧
        deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          (rgDressedFourierDispersion P) (S.mode 0) (S.mode 1) ≠ 0 ∧
        (∀ j < S.J, ∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 →
          adaptedInfraredCutoff D (j + 1) q ≠ 0 →
          let L := linearDispersion D.shell ν q
          let E := localDispersion D.shell ν q - L
          ((R.Z j : ℂ) * L + E ≠ 0) ∧
            ((R.Z j : ℂ) * (1 + (R.z (j + 1) : ℂ) *
              (adaptedInfraredCutoff D (j + 1) q : ℂ)) * L + E ≠ 0)) ∧
        (∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff D (S.J + 1) q ≠ 0 →
          cTerm * R.Z S.J * momentumNorm q ≤ ‖(R.Z S.J : ℂ) * linearDispersion D.shell ν q +
            (localDispersion D.shell ν q - linearDispersion D.shell ν q)‖) ∧
        ∃ ω : Fin S.discarded → Fin 2,
          let x i := physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))
          (∀ i, 0 < adaptedInfraredCutoff D 0 (x i)) ∧
          ‖(∑ j ∈ Finset.range S.J, ∑ i,
              lastModeGridQuadraticLog D (R.Z j) (R.z (j + 1)) (j + 1) (ω i) (x i)) +
            2 * (∑ j ∈ Finset.range S.J, Complex.log (1 + (R.z (j + 1) : ℂ))) -
            (rgTorusVolume T : ℂ) * lastMode_sampledQuadraticDensity D M.history‖ ≤ K * η

set_option backward.isDefEq.respectTransparency false in
/-- Construct the compact stop from the common forward chart bound. -/
theorem lastMode_sampledCompactStopAt_of_forwardBoundC3
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (hscale : ∀ w, (F w).s₀.val = s.val)
    (hchart : ∀ w, (F w).source.chart = (kasteleynDressedDispersionSourceDataC3 w.val.toLiquidHoneycombWeights).chart)
    (H lo : ℝ) (hH : 0 < H) (hlo : 0 < lo)
    (hForward : ∀ (w : W) (M : LastModeSampledNormalizationMember (F w)),
      M.chart.shell.dStar.val = s.val → M.chart.shell.chi = unitProfile →
      Real.sqrt 2 * ‖M.chart.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ lo) :
    LastModeSampledCompactStopAtC3 F s H lo := by
  have hfloor (w : W) : s.val ≤ (F w).s₀.val := (hscale w).ge
  obtain ⟨_, _, _, _, B, _, _, _, _, hB, geom⟩ :=
    lastMode_sampledCompactDispersionBounds_of_scaleFloorC3 W hW F s.val s.property hfloor hchart
  let Q := (2 * Real.pi) * H
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  obtain ⟨Nstop, hstop⟩ := lastMode_exists_sampledStop_of_uniformGeometry H lo s.val (2 * s.val)
    hlo s.property (mul_pos (by norm_num) s.property)
  obtain ⟨I, cTerm, ε, K₂, K, hI, hcTerm, hε, hεq, hK₂, hK, hquad⟩ :=
    lastMode_sampledCompactQuadraticAndDenominators_of_scaleC3 W hW F s hscale hchart
      hH hlo (show 0 ≤ H ^ 2 / 2 by positivity) hQ.le (hi := 2 * lo)
  obtain ⟨Cdet, hCdet, Ndet, hdet⟩ :=
    sampledDeletedDeterminant_comparison_of_scaleFloorC3 W hW F s.val H s.property hH hfloor hchart
  obtain ⟨Nlarge, hNlarge⟩ := exists_nat_gt (2 * H)
  refine ⟨I, B, cTerm, ε, K₂, K, max Nlarge (max Nstop Ndet),
    hI, hB, hcTerm, hε, hεq, hK₂, hK, ?_⟩
  intro w M D P R hscaleD hchi hcut η hη hηε hratio
  have hgeom := geom w M.param D M.coordinate_eq M.symbol_eq M.centers_eq
  have hLin := hForward w M hscaleD hchi
  have hsep : 2 * s.val ≤ dist (rgFourierProjection (D.shell.p 0))
      (rgFourierProjection (D.shell.p 1)) := by
    rw [M.centers_eq.1, M.centers_eq.2]
    exact rgDressedFourierDispersion_separation_of_scaleFloor (F w) s.val (hfloor w) M.param
  have hcenter (ν : Fin 2) : D.shell.p ν = physicalDispersionPointCoordinates P ν := by
    fin_cases ν
    · exact M.centers_eq.1
    · exact M.centers_eq.2
  have hfast : sourceFastSetup (F w).toFast M.param = P := rfl
  obtain ⟨hInv, ha⟩ := hquad w M.param D M.coordinate_eq M.symbol_eq M.centers_eq hscaleD hchi
  obtain ⟨hZ, hDen, hDensity, hConvergence, hQuad⟩ := ha M.history η hη hηε hratio
  refine ⟨hZ, hInv, fun ν => (hgeom.2.2 ν 0).2.1, hDensity, hConvergence, ?_⟩
  intro T hT hN y
  have hSize : 2 * H < (T.scale : ℝ) :=
    hNlarge.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hN))
  have hNstop := (le_max_left Nstop Ndet).trans ((le_max_right Nlarge _).trans hN)
  have hNdet := (le_max_right Nstop Ndet).trans ((le_max_right Nlarge _).trans hN)
  have hs0 : s.val ≤ infraredScale D.shell 0 := by simp [infraredScale, hscaleD]
  obtain ⟨S, hS, hp, hn, hne, hq, hloS, hhiS, hplateau, _, hSscale, hq', ω, hω⟩ :=
    hstop D M.history (F w).toFast M.param
      (by simpa only [hfast] using hcenter) (by simpa only [hfast] using hcut)
      hLin hs0 hsep hZ T hT hNstop y
  have hP : sourceFastSetup S.family S.member = P :=
    (congrArg (fun x : Σ G : DressedDispersionSourceFastFamily,
      DressedSourceParameter G.s₀.val G.bStar => sourceFastSetup x.1 x.2) hS).trans hfast
  have hQnear (ν : Fin 2) : ‖S.q ν‖ ≤ Q / (T.scale : ℝ) := by
    rw [(hq ν).2]
    obtain ⟨k, hk, hb⟩ := exists_rgMomentumGrid_dist_le (rgKasteleynModeTorus T)
      ((rgKasteleynModeTorus_shapeNorm T).trans_le hT) (rgKasteleynModeShift T y)
      (rgFourierProjection (D.shell.p ν))
    change dist k (rgFourierProjection (D.shell.p ν)) ≤ (2 * Real.pi) * (H / (T.scale : ℝ)) at hb
    exact ((hn ν).2 k hk).trans (by simpa only [Q, mul_div_assoc] using hb)
  have hd := (hdet w M.param T hT hNdet y (S.mode 0) (S.mode 1)
    (by rw [← M.centers_eq.1]; exact hn 0)
    (by rw [← M.centers_eq.2]; exact hn 1)).1
  have hdetNe : deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgDressedFourierDispersion P) (S.mode 0) (S.mode 1) ≠ 0 := by
    apply norm_pos_iff.mp
    exact lt_of_lt_of_le (by positivity) hd
  have hnz (j : ℕ) (ν : Fin 2) (q : ℝ × ℝ) (hq₀ : q ≠ 0)
      (hχ : adaptedInfraredCutoff D (j + 1) q ≠ 0) (t : ℝ) (ht : |t| ≤ ε) :
      (R.Z j : ℂ) * (1 + (t : ℂ) * (adaptedInfraredCutoff D (j + 1) q : ℂ)) *
          linearDispersion D.shell ν q + (localDispersion D.shell ν q -
            linearDispersion D.shell ν q) ≠ 0 := by
    have hqpos : 0 < momentumNorm q := by
      exact (norm_pos_iff.mpr hq₀).trans_le (momentumProductNorm_le q)
    exact norm_pos_iff.mp ((mul_pos (mul_pos hcTerm (hZ j)) hqpos).trans_le
      (hDen j ν q hq₀ hχ t ht))
  refine ⟨S, hS, hloS, hhiS.le, hq, fun ν => (hq' ν).2, hp, hn,
    hplateau, hne, hSscale, hdetNe, ?_, ?_, ω, hω, ?_⟩
  · intro j _ ν q hq₀ hχ L E
    refine ⟨?_, hnz j ν q hq₀ hχ (R.z (j + 1)) ((hratio j).trans hηε)⟩
    simpa only [Complex.ofReal_zero, zero_mul, add_zero, mul_one] using
      hnz j ν q hq₀ hχ 0 (by simpa using hε.le)
  · intro ν q hq₀ hχ
    simpa only [Complex.ofReal_zero, zero_mul, add_zero, mul_one] using
      hDen S.J ν q hq₀ hχ 0 (by simpa using hε.le)
  · exact hQuad S hT hSize (rgTorusVolume_le_of_shape T H hH hT) hloS hhiS.le
      (by rw [hP]; exact hcenter) (by rw [hP]; exact hcut)
      (fun ν => by dsimp only; rw [← (hq' ν).2]; exact hQnear ν)
      (fun j hj ν => by dsimp only; rw [← (hq' ν).2]; exact hplateau j hj ν) ω hω

end TiltedIsing.Impl.Transfer
