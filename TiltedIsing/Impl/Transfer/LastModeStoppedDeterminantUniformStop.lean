-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantCompactGeometry
public import TiltedIsing.Impl.Transfer.LastModeMovingWeightIndexedStop
import TiltedIsing.Impl.RG.DressedDispersionShellDerivation

/-! # Uniform deleted determinants at the selected moving stops -/

public section
namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge

/-- The fast covariance and the exact-zero calculation at the same family
member use the same physical setup (Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem lastMode_sourceFastSetup_toExactZero
    (F : DressedDispersionSourceExactZeroFamily)
    (z : DressedSourceParameter F.s₀.1 F.bStar) :
    sourceFastSetup F.toFast z = F.physicalSetup z := by
  rfl

/-- At the selected exact-zero members a common outer scale and the common
profile supply all three stopping bounds (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_stoppingGeometry_of_selectedKasteleynFamilies
    {I : Type*} (w : I → LiquidHoneycombWeights) (β δ : I → ℝ)
    (Dk : I → FourierTorus → ℂ)
    (F : I → DressedDispersionSourceExactZeroFamily)
    (z : ∀ i, DressedSourceParameter (F i).s₀.1 (F i).bStar)
    (matched : ∀ i, LastModeMatchedDispersion (β i) (w i) (Dk i) (δ i))
    (hmatch : ∀ i, (matched i).physical = (F i).physicalSetup (z i))
    (s : ℝ) (hs : 0 < s) (hscale : ∀ i, s ≤ (F i).s₀.1)
    (χ : ℝ × ℝ → ℝ) (hχ : IsGevreyTwo χ) (hprofile : ∀ i, (F i).source.chart.chi = χ) :
    ∃ A > 0, ∀ i,
      let M := matched i
      ‖M.infrared.A.toContinuousLinearMap‖ ≤ A ∧
      s ≤ infraredScale M.infrared.shell 0 ∧
      2 * s ≤ dist (rgFourierProjection (M.infrared.shell.p 0))
        (rgFourierProjection (M.infrared.shell.p 1)) := by
  have hbare i (u : DressedSourceParameter (F i).s₀.1 (F i).bStar) :
      ((F i).physicalSetup u).mu = kasteleynSymbol (w i) := by
    have hmu : ((F i).physicalSetup u).mu = ((F i).physicalSetup (z i)).mu := rfl
    rw [hmu, ← hmatch i]
    exact (matched i).bare_eq
  obtain ⟨J, hJ, hjets⟩ := rgDressedFourierDispersion_jets_of_scaleFloor_and_bareJets
    F s hs hscale χ hχ hprofile 3 (by norm_num) (fun i u n k _ => by
      rw [hbare i u]
      exact lastMode_kasteleynSymbol_iteratedFDeriv_le_three (w i) n k)
  refine ⟨J, hJ, fun i => ?_⟩
  let M := matched i
  let P := (F i).physicalSetup (z i)
  have hP : M.physical = P := hmatch i
  have hderiv : HasFDerivAt (physicalDressedDispersion P)
      (physicalDispersionLinearPlusCLM P) (physicalDispersionPlusCenter P) :=
    (F i).toSmall.plus_hasFDerivAt (z i)

  have hjet := hjets i (z i) (physicalDispersionPlusCenter P) 1 (by norm_num)
  change ‖iteratedFDeriv ℝ 1 (physicalDressedDispersion P) (physicalDispersionPlusCenter P)‖ ≤ J at hjet
  rw [norm_iteratedFDeriv_one, hderiv.fderiv] at hjet
  refine ⟨?_, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ hJ.le
    intro q
    calc
      ‖M.infrared.A.toContinuousLinearMap q‖ ≤ momentumNorm (M.infrared.A q) :=
        momentumProductNorm_le _
      _ = ‖physicalDispersionLinearPlusCLM P q‖ := by
        rw [← M.infrared.linear_plus_norm, M.linear_eq.1, hP, physicalDispersionLinearPlusCLM_apply]
      _ ≤ J * ‖q‖ := (ContinuousLinearMap.le_opNorm _ q).trans
        (mul_le_mul_of_nonneg_right hjet (norm_nonneg _))
  · rw [M.outer_scale_eq, hP]
    exact hscale i
  · rw [M.center_eq.1, M.center_eq.2, M.plus_eq, M.minus_eq, hP]
    exact rgDressedFourierDispersion_separation_of_scaleFloor (F i) s (hscale i) (z i)

/-- The stopped determinant comparison and the Berezin identity use a
single selected stop and the same deleted modes. The nearest-mode premise
of the quadrature estimate is supplied by the stopping construction.
The selected family may vary with temperature, coefficient and weight.
The common size threshold precedes the temperature, coefficient, weight,
torus, and twist
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem lastMode_stoppedDeletedDeterminant_of_selectedKasteleynMatching
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {K : Set NormalizedLiquidWeight} {Dsp : RgDispersionFamily Ξ} {dBeta : ℝ → ℝ}
    (hK : IsCompact K) (βmin : ℝ)
    (matched : ∀ (β : {β // β ∈ D.betaRange ∧ βmin ≤ β})
      (ξ : {ξ // ξ ∈ D.parameterRange}) (w : K),
      LastModeMatchedDispersion β.val w.val.toLiquidHoneycombWeights
        (Dsp β.val ξ.val w.val.toLiquidHoneycombWeights) (dBeta β.val))
    (F : {β // β ∈ D.betaRange ∧ βmin ≤ β} → {ξ // ξ ∈ D.parameterRange} →
      K → DressedDispersionSourceExactZeroFamily)
    (z : ∀ (β : {β // β ∈ D.betaRange ∧ βmin ≤ β}) (ξ : {ξ // ξ ∈ D.parameterRange}) (w : K),
      DressedSourceParameter (F β ξ w).s₀.1 (F β ξ w).bStar)
    (hsetup : ∀ β ξ w,
      let M := matched β ξ w
      sourceFastSetup (F β ξ w).toFast (z β ξ w) = M.physical ∧
        M.infrared.shell.chi = M.physical.chi)
    (s : ℝ) (hs : 0 < s) (hscale : ∀ β ξ w, s ≤ (F β ξ w).s₀.1)
    (hchart : ∀ β ξ w,
      (F β ξ w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) :
    ∃ C > 0, ∃ B > 0, ∃ N₀ : ℕ,
      ∀ (β : {β // β ∈ D.betaRange ∧ βmin ≤ β})
        (ξ : {ξ // ξ ∈ D.parameterRange}) (w : K),
      ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
      ∀ (y : Fin 3 → ℂ) (hy : IsUnitTwist y) (E : Finset FirstSourceEdge),
      let M := matched β ξ w
      ∃ S : LastModeMovingCoordinates T y,
        (⟨S.family, S.member⟩ : Σ f : DressedDispersionSourceFastFamily,
          DressedSourceParameter f.toSmall.s₀.1 f.toSmall.bStar) =
            ⟨(F β ξ w).toFast, z β ξ w⟩ ∧
        sourceFastSetup S.family S.member = M.physical ∧
        (∀ ω, witnessMovingModeCutoff T y (sourceFastSetup S.family S.member)
          (S.order (Fin.natAdd S.discarded ω)).val = 1) ∧
        (∀ ω, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          (rgFourierProjection (M.infrared.shell.p ω)) (S.mode ω)) ∧
        S.mode 0 ≠ S.mode 1 ∧
        (∀ ω, rgFourierProjection (M.infrared.shell.p ω + S.q ω) = S.mode ω ∧
          ‖S.q ω‖ = dist (S.mode ω) (rgFourierProjection (M.infrared.shell.p ω)) ∧
          ‖S.q ω‖ < Real.pi ∧
          S.q ω = physicalTorusChartDifference (S.momentum
            (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ω))))
            (M.infrared.shell.p ω)) ∧
        B ≤ (T.scale : ℝ) * infraredScale M.infrared.shell (S.J + 1) ∧
        (T.scale : ℝ) * infraredScale M.infrared.shell (S.J + 1) < 2 * B ∧
        (∀ j ≤ S.J + 1, ∀ ω, adaptedInfraredCutoff M.infrared j (S.q ω) = 1) ∧
        S.scale ^ 2 = (T.scale : ℂ) / M.torusHistory.Z S.J ∧
        berezin 2 (S.polynomial D β.val ξ.val hT w.val.toLiquidHoneycombWeights E 0) =
          rgBerezin D β.val β.property.1 ξ.val ξ.property T hT w.val.toLiquidHoneycombWeights y hy.1 (fun _ => 0) ∧
        let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          (Dsp β.val ξ.val w.val.toLiquidHoneycombWeights) (S.mode 0) (S.mode 1)
        let W := (T.scale : ℝ) ^ 2 *
          Real.exp (rgTorusVolume T * dispersionPressure (Dsp β.val ξ.val w.val.toLiquidHoneycombWeights))
        C⁻¹ * W ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ C * W := by
  let I := {β // β ∈ D.betaRange ∧ βmin ≤ β} × {ξ // ξ ∈ D.parameterRange} × K
  let M (i : I) := matched i.1 i.2.1 i.2.2
  let G (i : I) := F i.1 i.2.1 i.2.2
  let member (i : I) := z i.1 i.2.1 i.2.2
  have hmatch (i : I) : (M i).physical = (G i).physicalSetup (member i) :=
    (hsetup i.1 i.2.1 i.2.2).1.symm.trans (lastMode_sourceFastSetup_toExactZero _ _)
  have hchart' (i : I) :
      (G i).source.chart = kasteleynFamilyChart i.2.2.val.toLiquidHoneycombWeights :=
    hchart i.1 i.2.1 i.2.2
  obtain ⟨C, hC, Ndet, hdet⟩ :=
    lastMode_stoppedDeletedDeterminant_comparison_of_kasteleynScaleFloor
      K hK (fun i : I => i.2.2) G s D.shapeConstant hs D.shapeConstant_pos
      (fun i => hscale i.1 i.2.1 i.2.2) hchart'
  obtain ⟨A, _, hgeom⟩ := lastMode_stoppingGeometry_of_selectedKasteleynFamilies
    (fun i : I => i.2.2.val.toLiquidHoneycombWeights) (fun i => i.1.val) (fun i => dBeta i.1.val)
    (fun i => Dsp i.1.val i.2.1.val i.2.2.val.toLiquidHoneycombWeights) G member M hmatch
    s hs (fun i => hscale i.1 i.2.1 i.2.2) honeycombShellCutoff honeycombShellCutoff_gevreyTwo
    (fun i => by simp [hchart' i, kasteleynFamilyChart])
  obtain ⟨B, Nstop, hB, hstop⟩ :=
    lastMode_selectedMemberStop_of_uniformGeometry βmin matched (fun β ξ w => (F β ξ w).toFast)
      A s (2 * s) hs (by positivity) (fun β ξ w => hgeom (β, ξ, w))
  refine ⟨C, hC, B, hB, max Nstop Ndet, ?_⟩
  intro β ξ w T hT hN y hy E
  obtain ⟨S, htie, hphysical, hcut, hnear, hdistinct, hq, hlo, hhi, hplateau, hZ, hberezin⟩ :=
    hstop β ξ w (z β ξ w) (hsetup β ξ w).1 (hsetup β ξ w).2
      T hT ((le_max_left _ _).trans hN) y hy E
  exact ⟨S, htie, hphysical, hcut, hnear, hdistinct, hq, hlo, hhi, hplateau, hZ, hberezin,
    hdet (β, ξ, w) (member (β, ξ, w)) (M (β, ξ, w)) (hmatch (β, ξ, w)) S
      (D.bounded_shape T hT)
      ((le_max_right _ _).trans hN) hnear⟩

end TiltedIsing.Impl.Transfer
