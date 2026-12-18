-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalResponseAndNormalization
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNearFreeLaw
public import TiltedIsing.Impl.RG.CriticalFlowScopedPressure
import all TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector

/-! # Canonical response and pressure from the physical window estimates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Set Topology Transfer Weak51
open TiltedIsing.Impl.Reference.GMT17Printed

/-- The active-parameter carrier for the canonical comparison. -/
@[expose] def packetFiveActiveCarrier (F : TemperatureIndexedFamily (ℝ × ℝ)) : Family :=
  ⟨F, F.parameterRange, Set.Subset.rfl, none⟩

/-- A preselected analytic witness and its zero-source S-8 request. The
normalization and near-free pressure estimate follow from its receiving
windows (the proof of Theorem 5.39 [`thm:canonical-local-limit`]; Lemma 5.43 [`lem:pressure-equal-density`]). -/
structure PacketFiveCanonicalPreparedAt {L : Type} (l : Filter L)
    {F : TemperatureIndexedFamily (ℝ × ℝ)} {β : ℝ}
    (hb : β ∈ (F.slice β).betaRange) (ξ : F.parameterRange)
    (w : LiquidHoneycombWeights) (H εP Buv rate : ℝ) (Nseed NP : ℕ)
    (c C₀ Cr s₀ : ℝ) (R : Finset CoefficientRgEdge → ℝ) where
  d : ℝ
  member : Packet8NativeTrajectoryAt (F := packetFiveActiveCarrier F) hb
    (x := ξ.val.1) (y := ξ.val.2) ξ.property w d
  κ : ℝ
  ρ : ℝ
  hκ : 0 ≤ κ
  hρ : 0 < ρ
  vacuum : ℂ
  response : HmsosCanonicalAnalyticBulkResponse
  responseConstant : response.C = Cr
  sourceScale : response.s₀ = s₀
  sourceRadius : ∀ E, (response.sourceFunctional E).radius = R E
  ultraviolet : ∀ E, (response.sourceFunctional E).ultraviolet = member.uvSource (E := E)
  shell : ∀ E j, (response.sourceFunctional E).scaleTerm j = member.shellSource (E := E) j
  limit : ∀ E (A : CoefficientRgFiniteSource E), ‖A‖ < R E →
    (response.sourceFunctional E).limit A = member.sourceLimit A
  normalization :
    let D := F.slice β
    let T := member
    let setup := sourceFastSetup (T.packetOne.fast T.weight) T.parameter
    (∀ (U : RGTorusShape) (hU : U ∈ D.tori), Nseed ≤ U.scale → rgTorusShapeNorm U ≤ H →
      ∀ (G : CoefficientRgSampledPhysicalGrid U), IsUnitTwist G.twist →
        ∃ (frame : LastModeMovingCoordinates U G.twist) (hf : frame.family = T.packetOne.fast T.weight),
          (show DressedSourceParameter (T.packetOne.fast T.weight).toSmall.s₀.val
              (T.packetOne.fast T.weight).toSmall.bStar from hf ▸ frame.member) = T.parameter ∧
          PhysicalT3NativeUVReceivingWindows l D β ξ.val hU G frame T.outer
            (T.packetOne.cut T.weight) T.compensated setup hκ hρ Buv rate d) →
    let p := hmsosTunedDressedPressure setup + vacuum.re
    HmsosTunedBulkNormalizationAt hb (coefficientRgMemSliceParameterRange F ξ.property β)
      w NP c C₀ p ∧
      |p - Real.log w.a - freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates w)| ≤ εP

namespace PacketFiveCanonicalPreparedAt

variable {L : Type} {l : Filter L} {F : TemperatureIndexedFamily (ℝ × ℝ)}
    {β : ℝ} {hb : β ∈ (F.slice β).betaRange} {ξ : F.parameterRange}
    {w : LiquidHoneycombWeights} {H εP Buv rate : ℝ} {Nseed NP : ℕ}
    {c C₀ Cr s₀ : ℝ} {R : Finset CoefficientRgEdge → ℝ}

/-- The physical dispersion of the selected member. -/
@[expose] noncomputable def dispersion
    (A : PacketFiveCanonicalPreparedAt l hb ξ w H εP Buv rate Nseed NP c C₀ Cr s₀ R) :=
  rgDressedFourierDispersion (sourceFastSetup (A.member.packetOne.fast A.member.weight) A.member.parameter)

/-- The zero-source specialization of S-8 at the selected chart weights. -/
@[expose] def HasWindows
    (A : PacketFiveCanonicalPreparedAt l hb ξ w H εP Buv rate Nseed NP c C₀ Cr s₀ R) : Prop :=
  ∀ (U : RGTorusShape) (hU : U ∈ (F.slice β).tori), Nseed ≤ U.scale → rgTorusShapeNorm U ≤ H →
    ∀ (G : CoefficientRgSampledPhysicalGrid U), IsUnitTwist G.twist →
      let T := A.member
      ∃ (frame : LastModeMovingCoordinates U G.twist) (hf : frame.family = T.packetOne.fast T.weight),
        (show DressedSourceParameter (T.packetOne.fast T.weight).toSmall.s₀.val
              (T.packetOne.fast T.weight).toSmall.bStar from hf ▸ frame.member) = T.parameter ∧
        PhysicalT3NativeUVReceivingWindows l (F.slice β) β ξ.val hU G frame T.outer
          (T.packetOne.cut T.weight) T.compensated
          (sourceFastSetup (T.packetOne.fast T.weight) T.parameter) A.hκ A.hρ Buv rate A.d

/-- The positive-source physical all-unit-twist estimate on the selected
member, on the closed half-sized response disc. -/
@[expose] def HasSourceEstimate
    (A : PacketFiveCanonicalPreparedAt l hb ξ w H εP Buv rate Nseed NP c C₀ Cr s₀ R)
    (C : Finset CoefficientRgEdge → ℝ) (N : Finset CoefficientRgEdge → ℕ) : Prop :=
  PhysicalT3SourceAt hb (coefficientRgMemSliceParameterRange F ξ.property β) w
    A.dispersion A.vacuum (fun E => A.member.sourceLimit (E := E)) (fun E => R E / 2) C N H

/-- The pressure uses the real part of the vacuum scalar at the same
Fourier-torus dispersion as the T3 comparison. -/
theorem normalization_of_windows
    (A : PacketFiveCanonicalPreparedAt l hb ξ w H εP Buv rate Nseed NP c C₀ Cr s₀ R)
    (hUV : A.HasWindows) :
    HmsosTunedBulkNormalizationAt hb (coefficientRgMemSliceParameterRange F ξ.property β)
      w NP c C₀ (hmsosCanonicalBulkExponent A.dispersion A.vacuum) ∧
    |hmsosCanonicalBulkExponent A.dispersion A.vacuum - Real.log w.a -
      freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates w)| ≤ εP := by
  obtain ⟨hNorm, hNear⟩ := A.normalization hUV
  rw [dispersion, hmsosCanonicalBulkExponent_eq_of_tunedDispersion _ _ _
    (fun k _ => rgDressedFourierDispersion_projection _ k)]
  exact ⟨hNorm, hNear⟩

/-- Replace the source exponent in the physical estimate by its analytic
representative on the closed half-sized disc. The cutoff can be increased
independently for each source support. -/
theorem sourceEstimate_of_le_size
    (A : PacketFiveCanonicalPreparedAt l hb ξ w H εP Buv rate Nseed NP c C₀ Cr s₀ R)
    (hR : ∀ E, 0 < R E) {C : Finset CoefficientRgEdge → ℝ} {N N' : Finset CoefficientRgEdge → ℕ}
    (hSource : A.HasSourceEstimate C N) (hN : ∀ E, N E ≤ N' E) :
    PhysicalT3SourceAt hb (coefficientRgMemSliceParameterRange F ξ.property β) w
      A.dispersion A.vacuum (fun E => (A.response.sourceFunctional E).limit) (fun E => R E / 2) C N' H := by
  intro E U hU hshape hsize X hX twist htwist hunit
  simpa only [A.limit E X (hX.trans_lt (half_lt_self (hR E)))] using
    hSource E U hU hshape ((max_le_max (hN ∅) (hN E)).trans hsize) X hX twist htwist hunit

end PacketFiveCanonicalPreparedAt

/-- The compact-weight preparation chooses common response constants and
a pointwise native witness. Its cutoff precedes the parameter, weight and
site enumeration. -/
structure PacketFiveCanonicalPreparedSelector {L : Type} (l : Filter L)
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (W : CoefficientRgCompactLiquidWeightSet)
    (H εP Buv rate : ℝ) (Nseed : ℝ → ℕ) where
  lower : {v : ℝ // 0 < v}
  upper : {v : ℝ // 0 < v}
  responseConstant : {v : ℝ // 0 < v}
  sourceScale : {v : ℝ // 0 < v}
  radius : Finset CoefficientRgEdge → ℝ
  radius_pos : ∀ E, 0 < radius E
  cold : {v : ℝ // 0 < v}
  size : ∀ β : ℝ, cold.val ≤ β → β ∈ (F.slice β).betaRange → ℕ
  selected : ∀ (β : ℝ) (hβ : cold.val ≤ β) (hb : β ∈ (F.slice β).betaRange)
    (ξ : F.parameterRange) (w : W.weights) (_sites : ℕ ≃ HexCoord),
    PacketFiveCanonicalPreparedAt l hb ξ w.val H εP Buv rate (Nseed β) (size β hβ hb)
      lower.val upper.val responseConstant.val sourceScale.val radius

/-- Choose the selector from the honeycomb-parity, free-liquid and GMT17 inputs. The S-8 request on its
member is kept in the original zero-source form. -/
theorem physicalPacketFive_preparedCanonicalSelector_of_externalInputs
    {L : Type} (l : Filter L) [l.NeBot]
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hBrouwer : BrouwerFixedPointInput) (hPrinted : GMT17Proposition10Input)
    (H : ℝ) (hH : 0 < H) (hShape : F.shapeConstant ≤ H)
    (εP : ℝ) (hεP : 0 < εP) (Buv rate : ℝ) (hBuv : 0 ≤ Buv) (hRate : 0 < rate)
    (Nseed : ℝ → ℕ) :
    Nonempty (PacketFiveCanonicalPreparedSelector l F W H εP Buv rate Nseed) := by
  classical
  obtain ⟨support, _, lo, _, I, c₁, cΓ, _, _, _, κ, ρ, space, hκ, hρ, ε, _, s, b, P, _, _,
    _, a, Cd, cd, C, r, Y, _, _, _, _, _, Cr, hCr, R, hR, hPrepared⟩ :=
    physicalPacketFive_canonicalResponseAndNormalization_of_externalInputs_and_uvWindows
      l F W hexistence hparity hBrouwer hPrinted H hH hShape εP hεP
  obtain ⟨Cdet, A, S, g, RC, Cu, Cq, K, L', hCdet, hA, hS, hg, _, _, _, _, _, _, hPrepared⟩ :=
    hPrepared Buv rate hBuv hRate
  let B := Cdet * Real.exp 1
  let c := B⁻¹ * (g ^ 2 / 8)
  let C₀ := 4 * (B * ((A + S) ^ 2 + S) + 1)
  have hc : 0 < c := by dsimp only [c, B]; positivity
  have hC₀ : 0 < C₀ := by dsimp only [C₀, B]; positivity
  obtain ⟨β₁, hβ₁⟩ := eventually_atTop.1 hPrepared
  let β₀ := max 1 β₁
  have hβ₀ : 0 < β₀ := zero_lt_one.trans_le (le_max_left ..)
  let hDone (β : ℝ) (hβ : β₀ ≤ β) (hb : β ∈ (F.slice β).betaRange) :=
    hβ₁ β ((le_max_right ..).trans hβ) hb (Nseed β)
  refine ⟨⟨⟨c, hc⟩, ⟨C₀, hC₀⟩, ⟨Cr, hCr⟩, ⟨s.val / 2, half_pos s.property⟩,
    R, hR, ⟨β₀, hβ₀⟩, fun β hβ hb => (hDone β hβ hb).choose, ?_⟩⟩
  intro β hβ hb ξ w sites
  apply Classical.choice
  obtain ⟨y, hw, _, _, ⟨hm, coordinates, response, hC, hs, hr, huv, hShell, hlim⟩, hNorm⟩ :=
    (hDone β hβ hb).choose_spec.2 ξ w sites
  let T : Packet8NativeTrajectoryAt (F := packetFiveActiveCarrier F) hb
      (x := ξ.val.1) (y := ξ.val.2) ξ.property w.val (coefficientRgMovingScale Cd cd β) :=
    ⟨W, support, s, b, P, w, rfl, sites, a, ε, y, hm, coordinates⟩
  let cGram := lastMode_physicalShellGramCost H I lo c₁ cΓ
  let Δ := physicalT3NativeVacuumDensity (F.slice β) β ξ.val P w y T.compensated
    (PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated) ρ cGram
  refine ⟨⟨_, T, κ, ρ, hκ.le, by linarith, Δ, response, hC, hs, hr, huv, hShell, hlim, ?_⟩⟩
  intro D₀ T₀ setup hWindows
  obtain ⟨⟨_, _, hn, _⟩, hNear⟩ := hNorm (fun {U} hU => hWindows U hU)
  exact ⟨hn, hNear⟩

/-- The prepared selectors discharge the analytic, normalization and
pressure obligations for the general family. The remaining estimates
are the zero-source receiving windows and the absolute positive-source
T3 bound on those same selected members (Theorem 5.39 [`thm:canonical-local-limit`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]; Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem physicalPacketFive_canonicalLawAndPressure_of_preparedSelectors_and_sourceWindows
    {L : Type} {l : Filter L} (F : TemperatureIndexedFamily (ℝ × ℝ))
    (H : ℝ) (hShape : F.shapeConstant ≤ H) (Buv rate : ℝ) (Nseed : ℝ → ℕ)
    (sites : ℕ ≃ HexCoord)
    (S : ∀ (W : CoefficientRgCompactLiquidWeightSet) (εP : {v : ℝ // 0 < v}),
      PacketFiveCanonicalPreparedSelector l F W H εP.val Buv rate Nseed)
    (hWindows : ∀ W εP β hβ hb,
      (∃ T : ℕ+ → RGTorusShape, (∀ k, T k ∈ (F.slice β).tori) ∧
        Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop) →
      ∀ ξ w, ((S W εP).selected β hβ hb ξ w sites).HasWindows)
    (hSource : ∀ W εP, ∃ C : Finset CoefficientRgEdge → ℝ, (∀ E, 0 < C E) ∧
      ∀ᶠ β : ℝ in atTop, ∃ N : Finset CoefficientRgEdge → ℕ,
        ∀ hβ hb,
          (∃ T : ℕ+ → RGTorusShape, (∀ k, T k ∈ (F.slice β).tori) ∧
            Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop) →
          ∀ ξ w, ((S W εP).selected β hβ hb ξ w sites).HasSourceEstimate C N) :
    CoefficientRgCanonicalLawAtRateScoped F (1 / 2) ∧
    ∀ W : CoefficientRgCompactLiquidWeightSet, ∃ β₀ > (0 : ℝ),
      ∀ (β : ℝ), β₀ ≤ β → ∀ (hb : β ∈ (F.slice β).betaRange),
        (∃ T : ℕ+ → RGTorusShape, (∀ k, T k ∈ (F.slice β).tori) ∧
          Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop) →
        ∀ (ξ : F.parameterRange), ∃ NP : ℕ,
          ∀ U : Set (ℝ × ℝ), Convex ℝ U → U ⊆ interior (coefficientRgLogLiquidCoordinates '' W.weights) →
          ∃ data : CoefficientRgCanonicalPressureTailData (F.slice β) hb
              (coefficientRgMemSliceParameterRange F ξ.property β) U NP,
            ∀ u hu, data.weights u hu ∈ W.weights := by
  have hlocal : CoefficientRgCanonicalLawAtRateScoped F (1 / 2) := by
    apply physicalPacketFive_canonicalLawAtRateScoped_of_source_and_nearFreeNormalization F H hShape
    intro W εP hεP
    let e : {v : ℝ // 0 < v} := ⟨εP, hεP⟩
    let P := S W e
    obtain ⟨C, hC, hSource⟩ := hSource W e
    obtain ⟨β₁, hβ₁⟩ := eventually_atTop.1 hSource
    let β₀ := max P.cold.val β₁
    refine ⟨P.lower, P.upper, P.responseConstant, P.sourceScale,
      P.lower.property, P.upper.property, P.responseConstant.property, P.sourceScale.property,
      fun E => P.radius E / 2, C, fun E => half_pos (P.radius_pos E), hC, β₀,
      P.cold.property.trans_le (le_max_left ..), ?_⟩
    intro β hβ D hb
    have hCold := (le_max_left P.cold.val β₁).trans hβ
    let NP := P.size β hCold hb
    obtain ⟨N, hN⟩ := hβ₁ β ((le_max_right ..).trans hβ)
    let N' (E : Finset CoefficientRgEdge) := max NP (N E)
    refine ⟨N', fun hcofinal ξ hξ w => ?_⟩
    let A := P.selected β hCold hb ⟨ξ, hξ⟩ w sites
    obtain ⟨hn, hp⟩ := A.normalization_of_windows (hWindows W e β hCold hb hcofinal ⟨ξ, hξ⟩ w)
    refine ⟨A.dispersion, A.vacuum, A.response, A.responseConstant.le, A.sourceScale.ge,
      fun E => (half_lt_self (P.radius_pos E)).le.trans (A.sourceRadius E).symm.le,
      A.sourceEstimate_of_le_size P.radius_pos (hN hCold hb hcofinal ⟨ξ, hξ⟩ w) (fun _ => le_max_right ..),
      fun T hT hS => hn T hT ((le_max_left ..).trans hS), hp⟩
  refine ⟨hlocal, fun W => ?_⟩
  let e : {v : ℝ // 0 < v} := ⟨1, one_pos⟩
  let P := S W e
  obtain ⟨β₁, hβ₁, hChart⟩ := coefficientRgCanonicalPressureChart_of_scopedLaw_and_normalization W hlocal
  refine ⟨max P.cold.val β₁, hβ₁.trans_le (le_max_right ..), ?_⟩
  intro β hβ hb hcofinal ξ
  have hCold := (le_max_left P.cold.val β₁).trans hβ
  let NP := P.size β hCold hb
  let A (w : W.weights) := P.selected β hCold hb ξ w sites
  let p (w : W.weights) := hmsosCanonicalBulkExponent (A w).dispersion (A w).vacuum
  have hn (w : W.weights) := ((A w).normalization_of_windows (hWindows W e β hCold hb hcofinal ξ w)).1
  refine ⟨NP, fun U hConv hU => ?_⟩
  obtain ⟨chart, hW, _⟩ := hChart β ((le_max_right ..).trans hβ) hb hcofinal
    ξ.val ξ.property NP P.lower P.upper P.lower.property P.upper.property p hn U hConv hU
  exact ⟨chart, hW⟩

end TiltedIsing.Impl.RG.Packet3
