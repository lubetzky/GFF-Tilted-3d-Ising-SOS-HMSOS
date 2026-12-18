-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledCompactChartBounds
import TiltedIsing.Impl.RG.InfraredShellInstanceNonvacuity
import Mathlib.Tactic

/-! # The compact quadratic and terminal denominator estimates at the common outer scale -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

set_option backward.isDefEq.respectTransparency false in
/-- The quadratic density, stopped logarithms and active denominators
are controlled on the same compact Kasteleyn family. A single scalar-jet
threshold is chosen before the weight, history, torus, and twist
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledCompactQuadraticAndDenominators_of_scale
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (hscale : ∀ w, (F w).s₀.val = s.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    {H lo Vcap hi Q : ℝ} (hH : 0 < H) (hlo : 0 < lo) (hVcap : 0 ≤ Vcap) (hQ : 0 ≤ Q) :
    ∃ I c ε K₂ K : ℝ, 0 < I ∧ 0 < c ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧ 0 ≤ K₂ ∧ 0 ≤ K ∧
    ∀ (w : W) (a : DressedSourceParameter (F w).s₀.val (F w).bStar) (D : AdaptedInfraredCutoffData),
    D.A = dressedSourceAdaptedCoordinateEquiv (F w).toSmall a →
    D.shell.D = physicalDressedDispersion ((F w).physicalSetup a) →
    (D.shell.p 0 = physicalDispersionPlusCenter ((F w).physicalSetup a) ∧
      D.shell.p 1 = physicalDispersionMinusCenter ((F w).physicalSetup a)) →
    D.shell.dStar.val = s.val → D.shell.chi = honeycombShellCutoff →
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
    lastMode_sampledCompactDispersionBounds_of_scaleFloor W hW F s.val s.property
      (fun w => (hscale w).ge) hchart
  let Index := {x : Σ w : W, DressedSourceParameter (F w).s₀.val (F w).bStar ×
    AdaptedInfraredCutoffData //
      let D := x.2.2
      D.A = dressedSourceAdaptedCoordinateEquiv (F x.1).toSmall x.2.1 ∧
      D.shell.D = physicalDressedDispersion ((F x.1).physicalSetup x.2.1) ∧
      (D.shell.p 0 = physicalDispersionPlusCenter ((F x.1).physicalSetup x.2.1) ∧
       D.shell.p 1 = physicalDispersionMinusCenter ((F x.1).physicalSetup x.2.1)) ∧
      D.shell.dStar.val = s.val ∧ D.shell.chi = honeycombShellCutoff}
  let chart (i : Index) := i.val.2.2
  have hgeom (i : Index) :=
    geom i.val.1 i.val.2.1 (chart i) i.property.1 i.property.2.1 i.property.2.2.1
  have hs (i : Index) : (chart i).shell.dStar.val = s.val := i.property.2.2.2.1
  obtain ⟨_, C, Rc, hC, hRc, hχ⟩ := isGevreyTwo_ofReal honeycombShellCutoff_gevreyTwo
  have hcut (i : Index) : ∀ n x,
      ‖iteratedFDeriv ℝ n (fun x => ((chart i).shell.chi x : ℂ)) x‖ ≤
        C * Rc ^ n * (Nat.factorial n : ℝ)^2 := by
    rw [show (chart i).shell.chi = honeycombShellCutoff from i.property.2.2.2.2]
    exact hχ
  obtain ⟨εd, cd, hεd, hquarter, hcd, denom⟩ :=
    lastMode_sampledActiveDenominator_uniform_of_dispersionBounds chart s hI hc hA hB
      (fun i => (hgeom i).1) hs (fun i => (hgeom i).2.2)
  obtain ⟨εq, K₂, K, hεq, hK₂, hK, quad⟩ :=
    LastModeMovingCoordinates.sampledQuadraticNormalization_uniform_of_dispersionBounds
      chart s hI hc hA hB (fun i => (hgeom i).1) hs (fun i => (hgeom i).2.2)
      hU hC hRc (fun i => (hgeom i).2.1) hcut hH hlo hVcap hQ (hi := hi)
  refine ⟨I, cd, min εd εq, K₂, K, hI, hcd, lt_min hεd hεq,
    (min_le_left _ _).trans hquarter, hK₂, hK, ?_⟩
  intro w a D hAeq hD hcenter houter hprofile
  let i : Index := ⟨⟨w, a, D⟩, hAeq, hD, hcenter, houter, hprofile⟩
  refine ⟨(hgeom i).1, ?_⟩
  intro Hflow η hη hηε R hrat
  obtain ⟨hZ, hb⟩ := denom i Hflow (fun j => (hrat j).trans (hηε.trans (min_le_left _ _)))
  refine ⟨hZ, fun j ν q hq hχ t ht => hb j ν q hq hχ t (ht.trans (min_le_left _ _)), ?_⟩
  exact quad i Hflow η hη (hηε.trans (min_le_right _ _)) hrat

end TiltedIsing.Impl.Transfer
