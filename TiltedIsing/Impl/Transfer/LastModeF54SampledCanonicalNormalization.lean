-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledMemberReadout
public import TiltedIsing.Impl.Transfer.LastModeF54SampledCompactTerminalBounds
public import TiltedIsing.Impl.Transfer.HmsosCanonicalPressure
import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedUpper
import TiltedIsing.Impl.Transfer.InteractingWitnessFourCharacter
import TiltedIsing.Impl.Transfer.LastModeF54SampledFullProduct
import TiltedIsing.Impl.RG.HmsosRgShapeCollection
import TiltedIsing.Impl.Dimers.TorusPressureZeroControl
import Mathlib.Tactic

/-! # Canonical normalization on the compact sampled family -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge Filter
open scoped Topology

private theorem sampledDeletedDeterminant_comparison_of_scaleFloor
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s H : ℝ) (hs : 0 < s) (hH : 0 < H)
    (hscale : ∀ w, s ≤ (F w).s₀.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) :
    ∃ C > 0, ∃ N₀ : ℕ,
      ∀ (w : W) (a : DressedSourceParameter (F w).s₀.val (F w).bStar),
        let P := (F w).physicalSetup a
        let pPlus := rgFourierProjection (physicalDispersionPlusCenter P)
        let pMinus := rgFourierProjection (physicalDispersionMinusCenter P)
        let Dk := rgDressedFourierDispersion P
        ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
        ∀ (y : Fin 3 → ℂ) (kp km : FourierTorus),
        let B := rgKasteleynModeBasis T.basis
        let θ := rgKasteleynModeShift T y
        IsNearestRgMomentum B θ pPlus kp → IsNearestRgMomentum B θ pMinus km →
        let det := deletedDeterminant B θ Dk kp km
        let M := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure Dk)
        C⁻¹ * M ≤ ‖det‖ ∧ ‖det‖ ≤ C * M := by
  obtain ⟨c, hc, hlow⟩ := rgDressedFourierDispersion_globalLower_of_kasteleynScaleFloor
    W hW id F s hs hscale hchart
  obtain ⟨J, hJ, hjet⟩ := rgDressedFourierDispersion_jets_of_kasteleynScaleFloor id F s hs hscale hchart
  let I := Σ w : W, DressedSourceParameter (F w).s₀.val (F w).bStar
  let P (i : I) := (F i.1).physicalSetup i.2
  have hsmooth (i : I) : ContDiff ℝ 3 (physicalDressedDispersion (P i)) := by
    obtain ⟨_, _, _, _, h, _⟩ := (F i.1).toSmall.physicalDressedDispersion_uniformGevreyTwo
    exact (h i.2).of_le (by simp)
  have hhi (i : I) := rgDressedFourierDispersion_globalUpper_of_fderivBound (P i)
    hJ.le ((hsmooth i).differentiable (by norm_num))
    (fun k => by simpa [P] using hjet i.1 i.2 k 1 (by norm_num))
    ((rgDressedFourierDispersion_zero_iff (F i.1) i.2 _).2 (Or.inl rfl))
    ((rgDressedFourierDispersion_zero_iff (F i.1) i.2 _).2 (Or.inr rfl))
  obtain ⟨C, hC, N, hdet⟩ := rgDressedDeletedDeterminant_comparison_of_commonBounds P H hH
    (show 0 < 2 * s by positivity) hc hJ.le hJ
    (fun i => rgDressedFourierDispersion_separation_of_scaleFloor (F i.1) s (hscale i.1) i.2)
    (fun i q => hlow i.1 i.2 q) hhi
    (fun i => rgDressedFourierDispersion_continuous (F i.1) i.2) hsmooth
    (fun i => hjet i.1 i.2)
  refine ⟨C, hC, N, ?_⟩
  intro w a P' pp pm Dk T hT hN y kp km B θ hp hm det M
  have h := hdet ⟨w, a⟩ (rgKasteleynModeTorus T)
    ((rgKasteleynModeTorus_shapeNorm T).trans_le hT) hN θ kp km hp hm
  dsimp only at h
  have hv : rgTorusVolume (rgKasteleynModeTorus T) = rgTorusVolume T :=
    rgKasteleynModeBasis_volume T.basis
  rw [hv] at h
  exact h

/-- The data selected in the bulk before choosing a torus or twist. The
stage-2 application projects these values from the very same realized
member used by the signed first integration. -/
structure LastModeSampledNormalizationMember (F : DressedDispersionSourceExactZeroFamily) where
  param : DressedSourceParameter F.s₀.val F.bStar
  chart : AdaptedInfraredCutoffData
  coordinate_eq : chart.A = dressedSourceAdaptedCoordinateEquiv F.toSmall param
  symbol_eq : chart.shell.D = physicalDressedDispersion (F.physicalSetup param)
  centers_eq : chart.shell.p 0 = physicalDispersionPlusCenter (F.physicalSetup param) ∧
    chart.shell.p 1 = physicalDispersionMinusCenter (F.physicalSetup param)
  interaction : JetKernel chart.shell.p
  history : SourceCriticalHistory
  ultravioletScalar : ℂ

/-- The finite readout of one sampled member, with the scalar and chart
fixed before the torus and twist (Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] def LastModeSampledStoppedReadoutAt
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ}
    (hβ : β ∈ D.betaRange) {ξ : Ξ} (hξ : ξ ∈ D.parameterRange)
    {F : DressedDispersionSourceExactZeroFamily}
    (w : NormalizedLiquidWeight) (M : LastModeSampledNormalizationMember F)
    (N₀ : ℕ) (lo : ℝ) (C : JetFlowConstants) (δ Cr Cu : ℝ) : Prop :=
  let P := F.physicalSetup M.param
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet M.chart M.history.lambda)
  let Δ := lastMode_sampledBulkScalar M.chart M.interaction M.history C.ρ C.cΓ M.ultravioletScalar
  (∀ j, 0 < R.Z j) ∧ (∀ j, |R.z (j + 1)| ≤ 1 / 4) ∧
  ∀ T (hT : T ∈ D.tori), N₀ ≤ T.scale → ∀ y (hy : IsUnitTwist y),
  ∃ S : LastModeMovingCoordinates T y,
    lo ≤ (T.scale : ℝ) * infraredScale M.chart.shell (S.J + 1) ∧
    (∀ ν, rgFourierProjection (M.chart.shell.p ν + S.q ν) = S.mode ν ∧
      ‖S.q ν‖ = dist (S.mode ν) (rgFourierProjection (M.chart.shell.p ν))) ∧
    ∃ data : WitnessLastModeZeroSource T y (rgDressedFourierDispersion P) Δ
      (rgBerezin D β hβ ξ hξ T hT w.toLiquidHoneycombWeights y hy.1 (fun _ => 0)) (Cr * δ),
      data.plusZero = rgFourierProjection (M.chart.shell.p 0) ∧
      data.minusZero = rgFourierProjection (M.chart.shell.p 1) ∧
      data.plusMode = S.mode 0 ∧ data.minusMode = S.mode 1 ∧
      let bare (ν : Fin 2) :=
        let L := linearDispersion M.chart.shell ν (S.q ν)
        (T.scale : ℂ) * (L + (localDispersion M.chart.shell ν (S.q ν) - L) / (R.Z S.J : ℂ))
      ∃ up um v : ℂ, ‖up‖ + ‖um‖ + ‖v‖ ≤ Cu * δ ∧
        data.action = (bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
          v • (pair 0 0 * pair 1 1) ∧ LastModeSampledFourierPrefactor data

/-- Finite readouts with a common cutoff for every admissible sampled
member. The admissibility predicate can pin the compensated first step
and history independently at each temperature and weight. -/
@[expose] def LastModeSampledStoppedReadoutsFor
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight) (F : W → DressedDispersionSourceExactZeroFamily)
    (lo : ℝ)
    (Ready : ∀ (β : ℝ), β ∈ D.betaRange → ∀ ξ : Ξ, ξ ∈ D.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop)
    (C : JetFlowConstants) (δ : ℝ → ℝ) (Cr Cu : ℝ) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ D.betaRange), ∃ N₀ : ℕ,
    ∀ ξ (hξ : ξ ∈ D.parameterRange) (w : W) (M : LastModeSampledNormalizationMember (F w)),
      Ready β hβ ξ hξ w M → LastModeSampledStoppedReadoutAt hβ hξ w.val M N₀ lo C (δ β) Cr Cu

/-- The actual finite readouts at the member's torus-independent bulk scalar.
The cutoff precedes the weight, torus and twist (Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] def LastModeSampledStoppedReadouts
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight) (F : W → DressedDispersionSourceExactZeroFamily)
    (lo : ℝ)
    (member : ∀ β : ℝ, β ∈ D.betaRange → ∀ ξ : Ξ, ξ ∈ D.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w))
    (C : JetFlowConstants) (δ : ℝ → ℝ)
    (Cr Cu : ℝ) : Prop :=
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ D.betaRange), ∃ N₀ : ℕ,
      ∀ ξ (hξ : ξ ∈ D.parameterRange) (w : W),
      let M := member β hβ ξ hξ w
      LastModeSampledStoppedReadoutAt hβ hξ w.val M N₀ lo C (δ β) Cr Cu

/-- A uniform readout applies to any family of admissible members. -/
theorem LastModeSampledStoppedReadoutsFor.select
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {W : Set NormalizedLiquidWeight} {F : W → DressedDispersionSourceExactZeroFamily}
    {lo : ℝ} {C : JetFlowConstants} {δ : ℝ → ℝ} {Cr Cu : ℝ}
    {Ready : ∀ (β : ℝ), β ∈ D.betaRange → ∀ ξ : Ξ, ξ ∈ D.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop}
    (hread : LastModeSampledStoppedReadoutsFor D W F lo Ready C δ Cr Cu)
    (member : ∀ β : ℝ, β ∈ D.betaRange → ∀ ξ : Ξ, ξ ∈ D.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w))
    (hReady : ∀ᶠ β in atTop, ∀ (hβ : β ∈ D.betaRange) ξ (hξ : ξ ∈ D.parameterRange) (w : W),
      Ready β hβ ξ hξ w (member β hβ ξ hξ w)) :
    LastModeSampledStoppedReadouts D W F lo member C δ Cr Cu := by
  filter_upwards [hread, hReady] with β hread hReady
  intro hβ
  obtain ⟨N, hN⟩ := hread hβ
  exact ⟨N, fun ξ hξ w => hN ξ hξ w _ (hReady hβ ξ hξ w)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The finite zero-source comparison of the proof of Proposition 5.42 [`prop:interacting-central-sector`] on the actual
compact sampled readouts. It uses the same dispersion, bulk scalar and
Fourier Jacobian as the stopped identity. The common constant and size
threshold precede the realized member and the torus twist. -/
theorem lastMode_fullProductError_of_sampledStoppedReadoutsFor
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s lo : ℝ) (hs : 0 < s) (hlo : 0 < lo)
    (hscale : ∀ w, s ≤ (F w).s₀.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (Ready : ∀ (β : ℝ), β ∈ D.betaRange → ∀ ξ : Ξ, ξ ∈ D.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop)
    (C : JetFlowConstants) (δ : ℝ → ℝ) (hδ₀ : ∀ β, 0 ≤ δ β) (hδ : Tendsto δ atTop (𝓝 0))
    (Cr Cu : ℝ) (hCr : 0 ≤ Cr) (hCu : 0 ≤ Cu)
    (hread : LastModeSampledStoppedReadoutsFor D W F lo Ready C δ Cr Cu) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ D.betaRange), ∃ N₀ : ℕ,
      ∀ ξ (hξ : ξ ∈ D.parameterRange) (w : W) (m : LastModeSampledNormalizationMember (F w)),
        Ready β hβ ξ hξ w m →
        let P := (F w).physicalSetup m.param
        let Dk := rgDressedFourierDispersion P
        let Δ := lastMode_sampledBulkScalar m.chart m.interaction m.history C.ρ C.cΓ m.ultravioletScalar
        ∀ T (hT : T ∈ D.tori), N₀ ≤ T.scale → ∀ y (hy : IsUnitTwist y),
          let G := rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          let J := torusFirstStepConvolutionFourierJacobian T y
          ‖rgBerezin D β hβ ξ hξ T hT w.val.toLiquidHoneycombWeights y hy.1 (fun _ => 0) -
              J⁻¹ * (Complex.exp ((rgTorusVolume T : ℂ) * Δ) * ∏ k ∈ G, Dk k)‖ ≤
            L * (δ β + Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)) *
              rgDeletedDeterminantNormalization T Dk Δ := by
  let H := D.shapeConstant
  have hH := D.shapeConstant_pos
  obtain ⟨_, _, c, A, B, _, _, hc, hA, hB, hgeom⟩ :=
    lastMode_sampledCompactDispersionBounds_of_scaleFloor W hW F s hs hscale hchart
  obtain ⟨Cdet, hCdet, Nd, hdet⟩ :=
    sampledDeletedDeterminant_comparison_of_scaleFloor W hW F s H hs hH hscale hchart
  obtain ⟨_, K, _, hK, Nq, hbare⟩ :=
    lastMode_sampledBare_bounds_of_uniformDispersion H lo Real.pi c A B hH hlo hc hA.le hB.le
  let Bnear := (2 * Real.pi) * H
  let Cq := (2 * A) * Bnear ^ 2 * (Real.sqrt (Real.pi / lo) + 1)
  let K' := K + Cq
  have hCq : 0 ≤ Cq := by dsimp only [Cq]; positivity
  have hK' : 0 ≤ K' := add_nonneg hK hCq
  let L := Cdet * (2 * Cr * ((K' + 1)^2 + 1) + (2 * K' + 2) * (Cu + Cq))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hsmall (b : ℝ) : ∀ᶠ β in atTop, b * δ β ≤ 1 := by
    have ht : Tendsto (fun β => b * δ β) atTop (𝓝 0) := by
      simpa only [mul_zero] using hδ.const_mul b
    exact ht.eventually_le_const zero_lt_one
  refine ⟨L, hL, ?_⟩
  unfold LastModeSampledStoppedReadoutsFor at hread
  filter_upwards [hread, hsmall Cr, hsmall Cu] with β hread hrSmall huSmall
  intro hβ
  obtain ⟨N, hN⟩ := hread hβ
  refine ⟨max N (max Nd Nq), ?_⟩
  intro ξ hξ w m hReady P Dk Δ T hT hSize y hy G J
  obtain ⟨hZ, hz, hstop⟩ := hN ξ hξ w m hReady
  obtain ⟨S, hloS, hq, data, hp, hm, hkp, hkm, up, um, v, hu, hact, r, hr, hf⟩ :=
    hstop T hT ((le_max_left _ _).trans hSize) y hy
  have hNd : Nd ≤ (T.scale : ℕ) := (le_max_left _ _).trans ((le_max_right _ _).trans hSize)
  have hNq : Nq ≤ (T.scale : ℕ) := (le_max_right _ _).trans ((le_max_right _ _).trans hSize)
  have hshape := D.bounded_shape T hT
  have hnear (ν : Fin 2) : IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (m.chart.shell.p ν)) (S.mode ν) := by
    fin_cases ν
    · change IsNearestRgMomentum _ _ (rgFourierProjection (m.chart.shell.p 0)) (S.mode 0)
      rw [← (show data.plusZero = rgFourierProjection (m.chart.shell.p 0) from hp), ← hkp]
      exact data.plusMode_nearest
    · change IsNearestRgMomentum _ _ (rgFourierProjection (m.chart.shell.p 1)) (S.mode 1)
      rw [← (show data.minusZero = rgFourierProjection (m.chart.shell.p 1) from hm), ← hkm]
      exact data.minusMode_nearest
  have hdet' := (hdet w m.param T hshape hNd y (S.mode 0) (S.mode 1)
    (by simpa only [m.centers_eq.1] using hnear 0)
    (by simpa only [m.centers_eq.2] using hnear 1)).2
  have hdisp := (hgeom w m.param m.chart m.coordinate_eq m.symbol_eq m.centers_eq).2.2
  have hrad : m.chart.shell.dStar.val ≤ Real.pi := by
    linarith only [m.chart.shell.chart_radius, m.chart.shell.dStar.property]
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet m.chart m.history.lambda)
  let bare (ν : Fin 2) :=
    let l := linearDispersion m.chart.shell ν (S.q ν)
    (T.scale : ℂ) * (l + (localDispersion m.chart.shell ν (S.q ν) - l) / (R.Z S.J : ℂ))
  let e := Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)
  have hbare' (ν : Fin 2) : ‖bare ν‖ ≤ K :=
    (hbare m.chart m.history hrad
      (fun ν q => ⟨(hdisp ν q).1, (hdisp ν q).2.1, (hdisp ν q).2.2.2.1⟩)
      hZ hz S hshape hNq hloS ν (hnear ν) (hq ν).2).1
  have herror (ν : Fin 2) : ‖bare ν - (T.scale : ℂ) * Dk (S.mode ν)‖ ≤ Cq * e := by
    have hnear' : ‖S.q ν‖ ≤ Bnear / (T.scale : ℝ) := by
      rw [(hq ν).2]
      obtain ⟨k, hk, hdist⟩ := exists_rgMomentumGrid_dist_le (rgKasteleynModeTorus T)
        ((rgKasteleynModeTorus_shapeNorm T).trans_le hshape) (rgKasteleynModeShift T y)
        (rgFourierProjection (m.chart.shell.p ν))
      change dist k (rgFourierProjection (m.chart.shell.p ν)) ≤
        (2 * Real.pi) * (H / (T.scale : ℝ)) at hdist
      exact ((hnear ν).2 k hk).trans (by simpa only [Bnear, mul_div_assoc] using hdist)
    have hTaylor : ‖localDispersion m.chart.shell ν (S.q ν) -
        linearDispersion m.chart.shell ν (S.q ν)‖ ≤ (2 * A) * ‖S.q ν‖ ^ 2 := by
      refine (hdisp ν (S.q ν)).2.2.2.1.trans ?_
      calc
        _ ≤ A * (Real.sqrt 2 * ‖S.q ν‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (momentumNorm_nonneg _)
            (momentumNorm_le_sqrt_two_mul_productNorm _) 2) hA.le
        _ = _ := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    exact lastMode_sampledBare_sub_scaledSymbol_le S m.chart m.history P ν lo Real.pi Bnear (2 * A)
      hlo hrad (by positivity) hloS hnear' hTaylor m.symbol_eq (hq ν).1 hZ hz
  have he : e ≤ 1 := by
    have hN : (1 : ℝ) ≤ (T.scale : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr T.scale.pos)
    simpa only [e, Real.rpow_eq_pow, Real.one_rpow] using Real.rpow_le_rpow_of_nonpos
      zero_lt_one hN (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
  have hscaled : ‖(T.scale : ℂ) * Dk data.minusMode‖ ≤ K' := by
    rw [hkm]
    have h := norm_sub_le (bare 1) (bare 1 - (T.scale : ℂ) * Dk (S.mode 1))
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add (hbare' 1)
      ((herror 1).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he hCq)))
  exact lastMode_fullProductError_le_of_sampledReadout data (bare 0) (bare 1) up um v r
    K' Cr Cu Cq Cdet (δ β) hK' hCr hCu hCq hCdet.le (hδ₀ β) hr hrSmall hu huSmall
    ((hbare' 0).trans (le_add_of_nonneg_right hCq)) ((hbare' 1).trans (le_add_of_nonneg_right hCq))
    hact hf (by simpa only [hkp, hkm] using hdet') hscaled
    (by simpa only [hkp] using herror 0) (by simpa only [hkm] using herror 1)

/-- Apply the uniform product comparison to a given sampled family. -/
theorem lastMode_fullProductError_of_sampledStoppedReadouts
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s lo : ℝ) (hs : 0 < s) (hlo : 0 < lo)
    (hscale : ∀ w, s ≤ (F w).s₀.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (member : ∀ β : ℝ, β ∈ D.betaRange → ∀ ξ : Ξ, ξ ∈ D.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w))
    (C : JetFlowConstants) (δ : ℝ → ℝ) (hδ₀ : ∀ β, 0 ≤ δ β) (hδ : Tendsto δ atTop (𝓝 0))
    (Cr Cu : ℝ) (hCr : 0 ≤ Cr) (hCu : 0 ≤ Cu)
    (hread : LastModeSampledStoppedReadouts D W F lo member C δ Cr Cu) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ D.betaRange), ∃ N₀ : ℕ,
      ∀ ξ (hξ : ξ ∈ D.parameterRange) (w : W),
        let m := member β hβ ξ hξ w
        let P := (F w).physicalSetup m.param
        let Dk := rgDressedFourierDispersion P
        let Δ := lastMode_sampledBulkScalar m.chart m.interaction m.history C.ρ C.cΓ m.ultravioletScalar
        ∀ T (hT : T ∈ D.tori), N₀ ≤ T.scale → ∀ y (hy : IsUnitTwist y),
          let G := rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          let J := torusFirstStepConvolutionFourierJacobian T y
          ‖rgBerezin D β hβ ξ hξ T hT w.val.toLiquidHoneycombWeights y hy.1 (fun _ => 0) -
              J⁻¹ * (Complex.exp ((rgTorusVolume T : ℂ) * Δ) * ∏ k ∈ G, Dk k)‖ ≤
            L * (δ β + Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)) *
              rgDeletedDeterminantNormalization T Dk Δ := by
  let Ready β hβ ξ hξ w m := m = member β hβ ξ hξ w
  have hall : LastModeSampledStoppedReadoutsFor D W F lo Ready C δ Cr Cu := by
    filter_upwards [hread] with β hread
    intro hβ
    obtain ⟨N, hN⟩ := hread hβ
    refine ⟨N, fun ξ hξ w m hm => ?_⟩
    change m = member β hβ ξ hξ w at hm
    subst m
    exact hN ξ hξ w
  obtain ⟨L, hL, h⟩ := lastMode_fullProductError_of_sampledStoppedReadoutsFor
    D W hW F s lo hs hlo hscale hchart Ready C δ hδ₀ hδ Cr Cu hCr hCu hall
  refine ⟨L, hL, ?_⟩
  filter_upwards [h] with β h
  intro hβ
  obtain ⟨N, hN⟩ := h hβ
  exact ⟨N, fun ξ hξ w => hN ξ hξ w _ rfl⟩

/-- Canonical normalization at each admissible sampled member's actual
dispersion and scalar. The good-twist bounds and size cutoff are common
to the compact class (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem lastMode_canonicalNormalization_of_sampledStoppedReadoutsFor
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s lo : ℝ) (hs : 0 < s) (hlo : 0 < lo)
    (hscale : ∀ w, s ≤ (F w).s₀.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (Ready : ∀ (β : ℝ), β ∈ D.betaRange → ∀ ξ : Ξ, ξ ∈ D.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop)
    (C : JetFlowConstants) (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hrec : ∀ T ∈ D.tori, ∀ w : W, RgFourCharacterReconstruction T w.val.toLiquidHoneycombWeights)
    (Cr Cu : ℝ)
    (hread : LastModeSampledStoppedReadoutsFor D W F lo Ready C δ Cr Cu) :
    ∃ cl Cu' : ℝ, 0 < cl ∧ 0 < Cu' ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (hb : β ∈ D.betaRange), ∃ N : ℕ,
      ∀ ξ (hx : ξ ∈ D.parameterRange) (w : W) (m : LastModeSampledNormalizationMember (F w)),
        Ready β hb ξ hx w m →
        let P := (F w).physicalSetup m.param
        let Dk := rgDressedFourierDispersion P
        let Δ := lastMode_sampledBulkScalar m.chart m.interaction m.history C.ρ C.cΓ m.ultravioletScalar
        ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ (T.scale : ℕ) →
          let Z := ∑' M : RGTorusPerfectEdgeMatching T,
            interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT) w.val.toLiquidHoneycombWeights M
          let bulk := rgDeletedDeterminantNormalization T Dk Δ
          cl * bulk ≤ Z ∧ Z ≤ Cu' * bulk := by
  classical
  obtain ⟨_, _, c, A, B, _, _, hc, hA, hB, hgeometry⟩ :=
    lastMode_sampledCompactDispersionBounds_of_scaleFloor W hW F s hs hscale hchart
  obtain ⟨Cdet, hCdet, Nd, hdet⟩ :=
    sampledDeletedDeterminant_comparison_of_scaleFloor W hW F s D.shapeConstant hs
      D.shapeConstant_pos hscale hchart
  obtain ⟨g, K, hg, hK, Nq, hbare⟩ :=
    lastMode_sampledBare_bounds_of_uniformDispersion D.shapeConstant lo Real.pi c A B
      D.shapeConstant_pos hlo hc hA.le hB.le
  let small := min (g / 2) (g ^ 2 / 8)
  have hsmall : 0 < small := lt_min (by positivity) (by positivity)
  have hTend (m : ℝ) : Tendsto (fun β => m * δ β) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδ.const_mul m
  let B₀ := Cdet * Real.exp 1
  have hB₀ : 0 < B₀ := by dsimp only [B₀]; positivity
  refine ⟨B₀⁻¹ * (g ^ 2 / 8), 4 * (B₀ * ((K + small) ^ 2 + small) + 1),
    by positivity, by positivity, ?_⟩
  unfold LastModeSampledStoppedReadoutsFor at hread
  filter_upwards [hread, (hTend Cr).eventually_le_const (by norm_num : (0 : ℝ) < 1),
    (hTend Cu).eventually_le_const hsmall] with β hread hr hu hb
  obtain ⟨N, hN⟩ := hread hb
  refine ⟨max N (max Nd Nq), ?_⟩
  intro ξ hx i M hReady P Dk Δ T hT hSize Z bulk
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet M.chart M.history.lambda)
  let pp := rgFourierProjection (M.chart.shell.p 0)
  let pm := rgFourierProjection (M.chart.shell.p 1)
  apply canonicalNormalizationAt_of_lastMode_and_deletedDeterminant D hb hx hT
    i.val.toLiquidHoneycombWeights Dk Δ 1 Cdet K small g
    hCdet hK hsmall.le hg (min_le_left _ _) (min_le_right _ _) (hrec T hT i)
  refine ⟨pp, pm, ?_⟩
  intro y hy
  obtain ⟨hZ, hz, hreadT⟩ := hN ξ hx i M hReady
  obtain ⟨S, hloStop, hq, data, hpp, hpm, hkp, hkm, up, um, v, hcorr, hact, _⟩ :=
    hreadT T hT ((le_max_left _ _).trans hSize) y hy
  have hp : IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      pp (S.mode 0) := by
    rw [← (show data.plusZero = pp from hpp), ← hkp]
    exact data.plusMode_nearest
  have hm : IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      pm (S.mode 1) := by
    rw [← (show data.minusZero = pm from hpm), ← hkm]
    exact data.minusMode_nearest
  have hNd : Nd ≤ (T.scale : ℕ) := (le_max_left _ _).trans ((le_max_right _ _).trans hSize)
  have hNq : Nq ≤ (T.scale : ℕ) := (le_max_right _ _).trans ((le_max_right _ _).trans hSize)
  have hshape := D.bounded_shape T hT
  have hDt := hdet i M.param T hshape hNd y (S.mode 0) (S.mode 1)
    (by simpa only [pp, M.centers_eq.1] using hp) (by simpa only [pm, M.centers_eq.2] using hm)
  have hdisp (ν : Fin 2) (q : ℝ × ℝ) :=
    (hgeometry i M.param M.chart M.coordinate_eq M.symbol_eq M.centers_eq).2.2 ν q
  have hrad : M.chart.shell.dStar.val ≤ Real.pi := by
    linarith only [M.chart.shell.chart_radius, M.chart.shell.dStar.property]
  have hbnd := hbare M.chart M.history hrad
    (fun ν q => ⟨(hdisp ν q).1, (hdisp ν q).2.1, (hdisp ν q).2.2.2.1⟩)
    hZ hz S hshape hNq hloStop
  have b₀ := hbnd 0 hp (hq 0).2
  have b₁ := hbnd 1 hm (hq 1).2
  let data' : WitnessLastModeZeroSource T y Dk Δ _ 1 :=
    ⟨data.plusZero, data.minusZero, data.zeros,
      data.plusMode, data.minusMode, data.plusMode_nearest, data.minusMode_nearest,
      data.modes_ne, data.prefactor, data.action, data.action_shape, by
        obtain ⟨phase, r, hphase, hlog, hEq⟩ := data.prefactor_formula
        exact ⟨phase, r, hphase, hlog.trans hr, hEq⟩, data.partition_formula⟩
  refine ⟨data', hpp, hpm, ?_, _, _, up, um, v, hact, b₀.1, b₁.1, hcorr.trans hu, ?_, ?_⟩
  · dsimp only [data']
    rw [hkp, hkm]
    exact hDt
  · simpa only [data', hkp] using b₀.2
  · simpa only [data', hkm] using b₁.2

/-- Compact sampled normalization from the stopped readouts. The
normalization uses the bulk dispersion and scalar of the member chosen
before the volume. The common bare bounds provide the good-twist lower
bound and the deleted-determinant estimate is applied to the actual
selected pair (Lemma 5.38 [`lem:deleted-determinant-comparison`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem canonicalNormalizationBoundPinned_with_memberData_of_sampledStoppedReadouts
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s lo : ℝ) (hs : 0 < s) (hlo : 0 < lo)
    (hscale : ∀ w, s ≤ (F w).s₀.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (member : ∀ β : ℝ, β ∈ D.betaRange → ∀ ξ : Ξ, ξ ∈ D.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w))
    (C : JetFlowConstants) (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hrec : ∀ T ∈ D.tori, ∀ w : W, RgFourCharacterReconstruction T w.val.toLiquidHoneycombWeights)
    (Cr Cu : ℝ) (hCr : 0 ≤ Cr) (hCu : 0 ≤ Cu)
    (hread : LastModeSampledStoppedReadouts D W F lo member C δ Cr Cu) :
    ∃ (Dsp : RgDispersionFamily Ξ) (Δ : RgBulkScalarFamily Ξ),
      CanonicalNormalizationBoundPinned D W Dsp Δ ∧
      ∀ β (hb : β ∈ D.betaRange) ξ (hx : ξ ∈ D.parameterRange) (w : W),
        let m := member β hb ξ hx w
        Dsp β ξ w.val.toLiquidHoneycombWeights = rgDressedFourierDispersion ((F w).physicalSetup m.param) ∧
        Δ β ξ w.val.toLiquidHoneycombWeights =
          lastMode_sampledBulkScalar m.chart m.interaction m.history C.ρ C.cΓ m.ultravioletScalar := by
  classical
  let Dsp : RgDispersionFamily Ξ := fun β ξ w =>
    if hb : β ∈ D.betaRange then
      if hx : ξ ∈ D.parameterRange then
        if hw : pressureWeightCoordinates w ∈ W then
          rgDressedFourierDispersion ((F ⟨pressureWeightCoordinates w, hw⟩).physicalSetup
            (member β hb ξ hx ⟨pressureWeightCoordinates w, hw⟩).param)
        else 0
      else 0
    else 0
  let Δ : RgBulkScalarFamily Ξ := fun β ξ w =>
    if hb : β ∈ D.betaRange then
      if hx : ξ ∈ D.parameterRange then
        if hw : pressureWeightCoordinates w ∈ W then
          let M := member β hb ξ hx ⟨pressureWeightCoordinates w, hw⟩
          lastMode_sampledBulkScalar M.chart M.interaction M.history C.ρ C.cΓ M.ultravioletScalar
        else 0
      else 0
    else 0
  have hdata (β : ℝ) (hb : β ∈ D.betaRange) (ξ : Ξ) (hx : ξ ∈ D.parameterRange) (w : W) :
      let m := member β hb ξ hx w
      Dsp β ξ w.val.toLiquidHoneycombWeights = rgDressedFourierDispersion ((F w).physicalSetup m.param) ∧
      Δ β ξ w.val.toLiquidHoneycombWeights =
        lastMode_sampledBulkScalar m.chart m.interaction m.history C.ρ C.cΓ m.ultravioletScalar := by
    have hw : pressureWeightCoordinates w.val.toLiquidHoneycombWeights = w.val := Subtype.ext rfl
    have hmem : pressureWeightCoordinates w.val.toLiquidHoneycombWeights ∈ W := hw ▸ w.property
    have hi : (⟨pressureWeightCoordinates w.val.toLiquidHoneycombWeights, hmem⟩ : W) = w :=
      Subtype.ext hw
    simp only [Dsp, Δ, dite_eq_left hb, dite_eq_left hx, dite_eq_left hmem]
    let physical (j : W) := (F j).physicalSetup (member β hb ξ hx j).param
    let bulk (j : W) :=
      let m := member β hb ξ hx j
      lastMode_sampledBulkScalar m.chart m.interaction m.history C.ρ C.cΓ m.ultravioletScalar
    exact ⟨congrArg (fun j => rgDressedFourierDispersion (physical j)) hi, congrArg bulk hi⟩
  let Ready β hβ ξ hξ w m := m = member β hβ ξ hξ w
  have hall : LastModeSampledStoppedReadoutsFor D W F lo Ready C δ Cr Cu := by
    filter_upwards [hread] with β hread
    intro hβ
    obtain ⟨N, hN⟩ := hread hβ
    refine ⟨N, fun ξ hξ w m hm => ?_⟩
    change m = member β hβ ξ hξ w at hm
    subst m
    exact hN ξ hξ w
  obtain ⟨cl, cu, hcl, hcu, hnorm⟩ := lastMode_canonicalNormalization_of_sampledStoppedReadoutsFor
    D W hW F s lo hs hlo hscale hchart Ready C δ hδ hrec Cr Cu hall
  refine ⟨Dsp, Δ, ⟨cl, cu, hcl, hcu, ?_⟩, hdata⟩
  filter_upwards [hnorm] with β hnorm hb
  obtain ⟨N, hN⟩ := hnorm hb
  refine ⟨N, fun ξ hx T hT hsize w hw => ?_⟩
  let i : W := ⟨w, hw⟩
  obtain ⟨hDsp, hΔ⟩ := hdata β hb ξ hx i
  rw [hDsp, hΔ]
  exact hN ξ hx i _ rfl T hT hsize

/-- Project the canonical normalization inequality from the normalization
and the member data at the same dispersion and scalar. -/
theorem canonicalNormalizationBoundPinned_of_sampledStoppedReadouts
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s lo : ℝ) (hs : 0 < s) (hlo : 0 < lo)
    (hscale : ∀ w, s ≤ (F w).s₀.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (member : ∀ β : ℝ, β ∈ D.betaRange → ∀ ξ : Ξ, ξ ∈ D.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w))
    (C : JetFlowConstants) (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hrec : ∀ T ∈ D.tori, ∀ w : W, RgFourCharacterReconstruction T w.val.toLiquidHoneycombWeights)
    (Cr Cu : ℝ) (hCr : 0 ≤ Cr) (hCu : 0 ≤ Cu)
    (hread : LastModeSampledStoppedReadouts D W F lo member C δ Cr Cu) :
    ∃ (Dsp : RgDispersionFamily Ξ) (Δ : RgBulkScalarFamily Ξ),
      CanonicalNormalizationBoundPinned D W Dsp Δ := by
  obtain ⟨Dsp, Δ, hbound, _⟩ :=
    canonicalNormalizationBoundPinned_with_memberData_of_sampledStoppedReadouts
      D W hW F s lo hs hlo hscale hchart member C δ hδ hrec Cr Cu hCr hCu hread
  exact ⟨Dsp, Δ, hbound⟩

/-- Conditional producer for the HMSOS pressure port. The only finite-volume
input is the sampled stopped readout at the selected bulk member. Both
partition bounds use its dispersion and its ultraviolet, shell vacuum and
quadratic bulk scalar (Lemma 5.38 [`lem:deleted-determinant-comparison`]; eq. (5.51) [`eq:canonical-normalization-bound`]). -/
theorem hmsosCanonicalNormalizationBound_of_sampledStoppedReadouts
    (hParity : HoneycombTorusParitySignInput)
    (readouts : ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
      (W : Set NormalizedLiquidWeight), IsCompact W →
      let D := (FH K hK).slice 0
      ∃ (F : W → DressedDispersionSourceExactZeroFamily) (s lo : ℝ),
        0 < s ∧ 0 < lo ∧ (∀ w, s ≤ (F w).s₀.val) ∧
        (∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) ∧
        ∃ (member : ∀ β : ℝ, β ∈ D.betaRange → ∀ ξ : ℝ × ℝ, ξ ∈ D.parameterRange →
          ∀ w : W, LastModeSampledNormalizationMember (F w))
          (C : JetFlowConstants) (δ : ℝ → ℝ) (Cr Cu : ℝ),
          Tendsto δ atTop (𝓝 0) ∧ 0 ≤ Cr ∧ 0 ≤ Cu ∧
          LastModeSampledStoppedReadouts D W F lo member C δ Cr Cu) :
    HmsosCanonicalNormalizationBound := by
  intro K hK W hW
  let D := (FH K hK).slice 0
  obtain ⟨F, s, lo, hs, hlo, hscale, hchart, member, C, δ, Cr, Cu, hδ, hCr, hCu, hread⟩ :=
    readouts K hK W hW
  have hrec (T : RGTorusShape) (hT : T ∈ D.tori) (w : W) :
      RgFourCharacterReconstruction T w.val.toLiquidHoneycombWeights := by
    let p := hmsosRgShapePeriods T hT
    exact rgFourCharacterReconstruction_of_diagonal hParity p.1 p.2.1 p.2.2
      (hmsosRgShapePeriods_lattice T hT) w.val.toLiquidHoneycombWeights
  obtain ⟨Dsp, Δ, hbound⟩ := canonicalNormalizationBoundPinned_of_sampledStoppedReadouts
    D W hW F s lo hs hlo hscale hchart member C δ hδ hrec Cr Cu hCr hCu hread
  exact ⟨Dsp, Δ, hbound⟩

end TiltedIsing.Impl.Transfer
