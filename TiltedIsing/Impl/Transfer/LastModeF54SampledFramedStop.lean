-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledCompactStop
import all TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalNormalization
import all TiltedIsing.Impl.Transfer.DeletedDeterminantComparison
import Mathlib.Tactic

/-! # The sampled stop at a prescribed lower endpoint -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- The compact stop data at a prescribed lower endpoint of the scaled
stopping interval (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] def LastModeSampledCompactStopAt
    {W : Set NormalizedLiquidWeight} (F : W → DressedDispersionSourceExactZeroFamily)
    (s : {x : ℝ // 0 < x}) (H lo : ℝ) : Prop :=
    ∃ I slope cTerm ε K₂ K : ℝ, ∃ N : ℕ,
      0 < I ∧ 0 < slope ∧ 0 < cTerm ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧ 0 ≤ K₂ ∧ 0 ≤ K ∧
      ∀ (w : W) (M : LastModeSampledNormalizationMember (F w)),
      let D := M.chart
      let P := (F w).physicalSetup M.param
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D M.history.lambda)
      D.shell.dStar.val = s.val → D.shell.chi = honeycombShellCutoff →
      adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff P →
      ∀ η : ℝ, 0 ≤ η → η ≤ ε → (∀ j, |R.z (j + 1)| ≤ η) →
      (∀ j, 0 < R.Z j) ∧ ‖D.A.symm.toContinuousLinearMap‖ ≤ I ∧
      (∀ ν, ‖D.shell.differential ν‖ ≤ slope) ∧
      ‖lastMode_sampledQuadraticDensity D M.history‖ ≤ K₂ * η ∧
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
/-- Construct the compact stop at a lower endpoint fixed by a common
forward chart bound (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledCompactStopAt_of_forwardBound
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (hscale : ∀ w, (F w).s₀.val = s.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (H lo : ℝ) (hH : 0 < H) (hlo : 0 < lo)
    (hForward : ∀ (w : W) (M : LastModeSampledNormalizationMember (F w)),
      M.chart.shell.dStar.val = s.val → M.chart.shell.chi = honeycombShellCutoff →
      Real.sqrt 2 * ‖M.chart.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ lo) :
    LastModeSampledCompactStopAt F s H lo := by
  have hfloor (w : W) : s.val ≤ (F w).s₀.val := (hscale w).ge
  obtain ⟨_, _, _, _, B, _, _, _, _, hB, geom⟩ :=
    lastMode_sampledCompactDispersionBounds_of_scaleFloor W hW F s.val s.property hfloor hchart
  let Q := (2 * Real.pi) * H
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  obtain ⟨Nstop, hstop⟩ := lastMode_exists_sampledStop_of_uniformGeometry H lo s.val (2 * s.val)
    hlo s.property (mul_pos (by norm_num) s.property)
  obtain ⟨I, cTerm, ε, K₂, K, hI, hcTerm, hε, hεq, hK₂, hK, hquad⟩ :=
    lastMode_sampledCompactQuadraticAndDenominators_of_scale W hW F s hscale hchart
      hH hlo (show 0 ≤ H ^ 2 / 2 by positivity) hQ.le (hi := 2 * lo)
  obtain ⟨Cdet, hCdet, Ndet, hdet⟩ :=
    sampledDeletedDeterminant_comparison_of_scaleFloor W hW F s.val H s.property hH hfloor hchart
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
  obtain ⟨hZ, hDen, hDensity, hQuad⟩ := ha M.history η hη hηε hratio
  refine ⟨hZ, hInv, fun ν => (hgeom.2.2 ν 0).2.1, hDensity, ?_⟩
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
