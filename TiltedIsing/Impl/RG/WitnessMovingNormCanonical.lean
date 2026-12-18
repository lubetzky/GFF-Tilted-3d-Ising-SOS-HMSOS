-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingNormReadouts
public import TiltedIsing.Impl.Transfer.WitnessCanonicalNormalizationLastMode
import all TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalNormalization
import Mathlib.Tactic

/-! # Canonical normalization on the diagonal slices

`lastMode_canonicalNormalization_of_sampledStoppedReadoutsFor`
(`TiltedIsing/Impl/Transfer/LastModeF54SampledCanonicalNormalization.lean`) for ONE slice `D`, slice by
slice: the constants `cl, Cu'` use the number `H` in place of `D.shapeConstant` (the twist-separation
radius `pi / (2 H n)` is weaker than the slice's own `pi / (2 D.shapeConstant n)` when
`D.shapeConstant <= H`), and the four-character reconstruction is a hypothesis on the tori
satisfying the predicate `Tgood` (the reconstruction exists only for diagonal lattices,
`rgFourCharacterReconstruction_of_diagonal`).
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal TiltedIsing.Impl.RG.FirstSourceGaussianBanach

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Canonical normalization at each admissible sampled member's actual
dispersion and scalar. The good-twist bounds and size cutoff are common
to the compact class (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem packet6_canonicalNormalizationOn_of_stoppedReadoutsWithFrame
    (sl : ℝ → RGAdmissible (ℝ × ℝ)) (H : ℝ) (hH : 0 < H)
    (hDle : ∀ β, β ∈ (sl β).betaRange → (sl β).shapeConstant ≤ H)
    (hshape : ∀ β, β ∈ (sl β).betaRange → ∀ T ∈ (sl β).tori, rgTorusShapeNorm T ≤ H)
    (Tgood : RGTorusShape → Prop)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s lo : ℝ) (hs : 0 < s) (hlo : 0 < lo)
    (hscale : ∀ w, s ≤ (F w).s₀.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (Ready : ∀ (β : ℝ), β ∈ (sl β).betaRange → ∀ ξ : ℝ × ℝ, ξ ∈ (sl β).parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop)
    (C : JetFlowConstants) (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hrec : ∀ β, β ∈ (sl β).betaRange → ∀ T ∈ (sl β).tori, Tgood T → ∀ w : W,
      RgFourCharacterReconstruction T w.val.toLiquidHoneycombWeights)
    (Cr Cu : ℝ)
    (hread : ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (sl β).betaRange), ∃ N₀ : ℕ,
      ∀ ξ (hξ : ξ ∈ (sl β).parameterRange) (w : W) (M : LastModeSampledNormalizationMember (F w)),
        Ready β hβ ξ hξ w M →
        LastModeSampledStoppedReadoutWithFrameAt hβ hξ w.val M N₀ lo C (δ β) Cr Cu) :
    ∃ cl Cu' : ℝ, 0 < cl ∧ 0 < Cu' ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (hb : β ∈ (sl β).betaRange), ∃ N : ℕ,
      ∀ ξ (hx : ξ ∈ (sl β).parameterRange) (w : W) (m : LastModeSampledNormalizationMember (F w)),
        Ready β hb ξ hx w m →
        let P := (F w).physicalSetup m.param
        let Dk := rgDressedFourierDispersion P
        let Δ := lastMode_sampledBulkScalar m.chart m.interaction m.history C.ρ C.cΓ m.ultravioletScalar
        ∀ (T : RGTorusShape) (hT : T ∈ (sl β).tori), Tgood T → N ≤ (T.scale : ℕ) →
          let Z := ∑' M : RGTorusPerfectEdgeMatching T,
            interactingWitnessCanonicalWeight ((sl β).torusCoefficient β ξ T hT) w.val.toLiquidHoneycombWeights M
          let bulk := rgDeletedDeterminantNormalization T Dk Δ
          cl * bulk ≤ Z ∧ Z ≤ Cu' * bulk := by
  classical
  obtain ⟨_, _, c, A, B, _, _, hc, hA, hB, hgeometry⟩ :=
    lastMode_sampledCompactDispersionBounds_of_scaleFloor W hW F s hs hscale hchart
  obtain ⟨Cdet, hCdet, Nd, hdet⟩ :=
    sampledDeletedDeterminant_comparison_of_scaleFloor W hW F s H hs
      hH hscale hchart
  obtain ⟨g, K, hg, hK, Nq, hbare⟩ :=
    lastMode_sampledBare_bounds_of_uniformDispersion H lo Real.pi c A B
      hH hlo hc hA.le hB.le
  let small := min (g / 2) (g ^ 2 / 8)
  have hsmall : 0 < small := lt_min (by positivity) (by positivity)
  have hTend (m : ℝ) : Tendsto (fun β => m * δ β) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδ.const_mul m
  let B₀ := Cdet * Real.exp 1
  have hB₀ : 0 < B₀ := by dsimp only [B₀]; positivity
  refine ⟨B₀⁻¹ * (g ^ 2 / 8), 4 * (B₀ * ((K + small) ^ 2 + small) + 1),
    by positivity, by positivity, ?_⟩
  filter_upwards [hread, (hTend Cr).eventually_le_const (by norm_num : (0 : ℝ) < 1),
    (hTend Cu).eventually_le_const hsmall] with β hread hr hu hb
  obtain ⟨N, hN⟩ := hread hb
  refine ⟨max N (max Nd Nq), ?_⟩
  intro ξ hx i M hReady P Dk Δ T hT hTg hSize Z bulk
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet M.chart M.history.lambda)
  let pp := rgFourierProjection (M.chart.shell.p 0)
  let pm := rgFourierProjection (M.chart.shell.p 1)
  apply canonicalNormalizationAt_of_lastMode_and_deletedDeterminant (sl β) hb hx hT
    i.val.toLiquidHoneycombWeights Dk Δ 1 Cdet K small g
    hCdet hK hsmall.le hg (min_le_left _ _) (min_le_right _ _) (hrec β hb T hT hTg i)
  refine ⟨pp, pm, ?_⟩
  intro y hy
  obtain ⟨hZ, hz, hreadT⟩ := hN ξ hx i M hReady
  obtain ⟨S, _, hloStop, _, _, _, hq, data, hpp, hpm, hkp, hkm, up, um, v, hcorr, hact, _⟩ :=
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
  have hshapeT := hshape β hb T hT
  have hmono : Real.pi / (2 * H * (T.scale : ℝ)) ≤
      Real.pi / (2 * (sl β).shapeConstant * (T.scale : ℝ)) := by
    have h0 : 0 < (sl β).shapeConstant := (sl β).shapeConstant_pos
    have hT0 : (0 : ℝ) < T.scale := by exact_mod_cast T.scale.pos
    exact div_le_div_of_nonneg_left Real.pi_pos.le (mul_pos (mul_pos two_pos h0) hT0)
      (mul_le_mul_of_nonneg_right (by linarith only [hDle β hb]) hT0.le)
  have hDt := hdet i M.param T hshapeT hNd y (S.mode 0) (S.mode 1)
    (by simpa only [pp, M.centers_eq.1] using hp) (by simpa only [pm, M.centers_eq.2] using hm)
  have hdisp (ν : Fin 2) (q : ℝ × ℝ) :=
    (hgeometry i M.param M.chart M.coordinate_eq M.symbol_eq M.centers_eq).2.2 ν q
  have hrad : M.chart.shell.dStar.val ≤ Real.pi := by
    linarith only [M.chart.shell.chart_radius, M.chart.shell.dStar.property]
  have hbnd := hbare M.chart M.history hrad
    (fun ν q => ⟨(hdisp ν q).1, (hdisp ν q).2.1, (hdisp ν q).2.2.2.1⟩)
    hZ hz S hshapeT hNq hloStop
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
  · intro hd
    have hd' : Real.pi / (2 * H * (T.scale : ℝ)) ≤ dist (S.mode 0) pp := by
      simpa only [data', hkp] using hmono.trans hd
    simpa only [data', hkp] using b₀.2 hd'
  · intro hd
    have hd' : Real.pi / (2 * H * (T.scale : ℝ)) ≤ dist (S.mode 1) pm := by
      simpa only [data', hkm] using hmono.trans hd
    simpa only [data', hkm] using b₁.2 hd'

end

end TiltedIsing.Impl.RG.Weak51

