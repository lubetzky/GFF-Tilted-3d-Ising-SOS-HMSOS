-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceJointPlaneExitProvider
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRowChartFinal
import Mathlib.Tactic

/-! # The joint member's plane-exit chart mass in the S-8 units -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51 Filter Dimers
open scoped ENNReal NNReal Topology

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

attribute [local instance] nativeUVPlanarOuterImagesOrder

/-- Halving the physical scale and chart exponent costs at most a factor two in each chart weight.
The exponent of the scale monomial is at least `-1`; all other scale factors decrease. -/
theorem finiteVolumeJetChartWeight_half_scale_le
    (Γ : AddSubgroup (ℤ × ℤ)) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s)
    (i : FiniteVolumeJetIndex Γ) :
    finiteVolumeJetChartWeight Γ (κ / 2) ρ (s / 2) i ≤
      2 * finiteVolumeJetChartWeight Γ κ ρ s i := by
  unfold finiteVolumeJetChartWeight
  let e : ℝ := ((i.1 : ℝ) + 2) / 2 - 2
  have hi : 0 ≤ (i.1 : ℝ) := Nat.cast_nonneg _
  have he : -1 ≤ e := by dsimp [e]; nlinarith
  have hpow : (s / 2) ^ e ≤ 2 * s ^ e := by
    have hhalf : (2 : ℝ)⁻¹ ≤ (2 : ℝ) ^ e := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    rw [Real.div_rpow hs.le (by norm_num), div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) e)]
    nlinarith only [mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hs.le e)]
  have hbase : ρ ^ (i.1 + 2) * (s / 2) ^ e / (i.1 + 2).factorial ≤
      2 * (ρ ^ (i.1 + 2) * s ^ e / (i.1 + 2).factorial) := by
    calc
      _ = (ρ ^ (i.1 + 2) / (i.1 + 2).factorial) * (s / 2) ^ e := by ring
      _ ≤ (ρ ^ (i.1 + 2) / (i.1 + 2).factorial) * (2 * s ^ e) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  have hjet : (s / 2) ^ jetWordOrder i.2.1 ≤ s ^ jetWordOrder i.2.1 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hd : 0 ≤ finiteVolumeJetDiameter Γ (Fin.cons 0 i.2.2) := by
    unfold finiteVolumeJetDiameter
    exact NNReal.coe_nonneg _
  have hroot : Real.sqrt ((s / 2) * finiteVolumeJetDiameter Γ (Fin.cons 0 i.2.2)) ≤
      Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 i.2.2)) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hd hs.le])
  have hexp : Real.exp ((κ / 2) * Real.sqrt ((s / 2) *
        finiteVolumeJetDiameter Γ (Fin.cons 0 i.2.2))) ≤
      Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 i.2.2))) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (κ / 2) * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 i.2.2)) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
      _ ≤ κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 i.2.2)) := by
        nlinarith [mul_nonneg hκ (Real.sqrt_nonneg
          (s * finiteVolumeJetDiameter Γ (Fin.cons 0 i.2.2)))]
  have htail : (s / 2) ^ jetWordOrder i.2.1 *
        Real.exp ((κ / 2) * Real.sqrt ((s / 2) *
          finiteVolumeJetDiameter Γ (Fin.cons 0 i.2.2))) ≤
      s ^ jetWordOrder i.2.1 * Real.exp (κ *
        Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 i.2.2))) :=
    mul_le_mul hjet hexp (by positivity) (by positivity)
  calc
    _ ≤ (2 * (ρ ^ (i.1 + 2) * s ^ e / (i.1 + 2).factorial)) *
          (s ^ jetWordOrder i.2.1 * Real.exp (κ *
            Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 i.2.2)))) :=
      mul_le_mul hbase htail (by positivity) (by positivity)
    _ = 2 * ((ρ ^ (i.1 + 2) * s ^ e / (i.1 + 2).factorial) *
          (s ^ jetWordOrder i.2.1 * Real.exp (κ *
            Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 i.2.2)))) ) := by ring

/-- The joint member's chart mass in the S-8 units. Root zero is the pinned origin. The estimate is
uniform in the patch and keep predicate, so it can be instantiated for each section window. -/
theorem uvPlaneChartMassAt_jointMember_rootZero_halfScale
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    {κwork c ρ t aE cm H : ℝ} (hκ : 0 ≤ κwork) (hc : 0 < c) (hρ : 0 ≤ ρ)
    (ht : 0 < t) (haE : 0 < aE)
    (hRatio : 8 * (ρ * Real.sqrt s.val / t) < 1)
    (hH : 0 < H) (hShape : F.shapeConstant ≤ H)
    (hAt : ∀ {Cd cd Y : ℝ}, 0 < Cd → 0 < cd → cd ≤ cm → 0 ≤ Y →
      UVPlaneChartMassAt F P κwork c ρ t aE Cd cd Y) :
    0 < c * Real.sqrt (min (1 / (144 * H)) F.cstar) ∧
    ∀ {Cd cd Y : ℝ}, 0 < Cd → 0 < cd → cd ≤ cm → 0 ≤ Y →
    ∀ᶠ β : ℝ in atTop, let D := F.slice β
      ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
        (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
        (i : W.weights) (y : DressedSourceParameter s.val b) (e : Fin 2 → CoefficientRgEdge)
        (sites : ℕ ≃ HexCoord) (patch : Finset HexVertex)
        (keep : TorusFirstTreesPlanarInput → Prop) [DecidablePred keep]
        {n d' : ℕ} (loc : HexVertex → Fin n) (x : Fin n → Pt)
        (hsite : ∀ v ∈ patch, x (loc v) = torusFirstStepModeCoordinates v.1)
        (V : Finset Pt) (hV : ∀ v ∈ V, ∃ q : Fin d', firstTreeWindowSite sites d' q = -v)
        {T : RGTorusShape} (hT : T ∈ D.tori)
        (hkeep : ∀ P', UVSectionKeep D T 0 P' → keep P')
        (Gr : CoefficientRgSampledPhysicalGrid T)
        (I : Finset (ℕ × FiniteVolumeJetIndex Γ[T]))
        (hy : ‖y.val‖ ≤ Y * coefficientRgMovingScale Cd cd β),
      let O := P.O i y
      let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
      let D₀ := physicalNativeShellChart (movingNativeChart O)
      let Zs := (vacuumPlanarWindowInputs patch).filter keep
      let K₀ := physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites
        (uvPlanarFitsIn (vacuumPlanarWindowInputs patch))
      let U (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀ j) []
      let K₀Z := physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites (uvPlanarFitsIn Zs)
      let UZ (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀Z j) []
      ∑ q ∈ I, finiteVolumeJetChartWeight Γ[T] (κwork / 2) ρ (s.val / 2) q.2 *
        ‖uvFieldPlanarTaggedImageRow Gr D₀ g UZ (q.1 + 1) q.2 -
          uvFieldPlanarTaggedImageRow Gr D₀ g U (q.1 + 1) q.2‖ ≤
        (2 * (Real.exp (c * Real.sqrt s.val) *
          uvPlaneSeriesConst s.val t ρ (6 * P.C.externalMass * (aE / Cd)) Y)) *
          coefficientRgMovingScale Cd cd β *
          Real.exp (-(c * Real.sqrt (min (1 / (144 * H)) F.cstar)) *
            Real.sqrt ((T.scale : ℝ) * (s.val / 2))) := by
  have hminPos : 0 < min (1 / (144 * H)) F.cstar :=
    lt_min (by positivity) F.cstar_pos
  refine ⟨mul_pos hc (Real.sqrt_pos.mpr hminPos), ?_⟩
  intro Cd cd Y hCd hcd hcdcm hY
  filter_upwards [hAt hCd hcd hcdcm hY] with β hβAt
  intro D hβ ξ hξ Q i y e sites patch keep _ n d' loc x hsite V hV T hT hkeep Gr I hy
  let O := P.O i y
  let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
  let D₀ := physicalNativeShellChart (movingNativeChart O)
  let Zs := (vacuumPlanarWindowInputs patch).filter keep
  let K₀ := physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites
    (uvPlanarFitsIn (vacuumPlanarWindowInputs patch))
  let U (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀ j) []
  let K₀Z := physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites (uvPlanarFitsIn Zs)
  let UZ (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀Z j) []
  change
    ∑ q ∈ I, finiteVolumeJetChartWeight Γ[T] (κwork / 2) ρ (s.val / 2) q.2 *
      ‖uvFieldPlanarTaggedImageRow Gr D₀ g UZ (q.1 + 1) q.2 -
        uvFieldPlanarTaggedImageRow Gr D₀ g U (q.1 + 1) q.2‖ ≤
      (2 * (Real.exp (c * Real.sqrt s.val) *
        uvPlaneSeriesConst s.val t ρ (6 * P.C.externalMass * (aE / Cd)) Y)) *
        coefficientRgMovingScale Cd cd β *
        Real.exp (-(c * Real.sqrt (min (1 / (144 * H)) F.cstar)) *
          Real.sqrt ((T.scale : ℝ) * (s.val / 2)))
  let K' := I.sup (fun q : ℕ × FiniteVolumeJetIndex Γ[T] => q.1 + 1)
  have hIK : ∀ q ∈ I, q.1 + 1 ≤ K' := by
    intro q hq
    exact Finset.le_sup (f := fun q : ℕ × FiniteVolumeJetIndex Γ[T] => q.1 + 1) hq
  have hroot : firstIntegrationLatticeLength ((0 : Pt) - torusFirstStepModeCoordinates (0 : HexCoord)) ≤ 0 :=
    uvPlane_origin_latticeLength
  have hShapeβ : D.shapeConstant ≤ H := (F.shapeConstant_bound β hβ).trans hShape
  have hmass0 := hβAt hβ ξ hξ Q i y e sites patch keep loc x hsite V hV K' hT hShapeβ
    (0 : HexCoord) hkeep 0 (by norm_num) hroot Gr I hIK hy
  have hmass :
      (∑ q ∈ I, finiteVolumeJetChartWeight Γ[T] κwork ρ s.val q.2 *
        ‖uvFieldPlanarTaggedImageRow Gr D₀ g UZ (q.1 + 1) q.2 -
          uvFieldPlanarTaggedImageRow Gr D₀ g U (q.1 + 1) q.2‖) ≤
      (Real.exp (c * Real.sqrt s.val) *
        uvPlaneSeriesConst s.val t ρ (6 * P.C.externalMass * (aE / Cd)) Y) *
        coefficientRgMovingScale Cd cd β *
        Real.exp (-(c * Real.sqrt (min (1 / (144 * H)) D.cstar)) *
          Real.sqrt ((T.scale : ℝ) * s.val)) := by
    simpa [O, g, D₀, Zs, K₀, U, K₀Z, UZ, add_zero, mul_one] using hmass0
  have hsum :
      (∑ q ∈ I, finiteVolumeJetChartWeight Γ[T] (κwork / 2) ρ (s.val / 2) q.2 *
        ‖uvFieldPlanarTaggedImageRow Gr D₀ g UZ (q.1 + 1) q.2 -
          uvFieldPlanarTaggedImageRow Gr D₀ g U (q.1 + 1) q.2‖) ≤
      2 * (∑ q ∈ I, finiteVolumeJetChartWeight Γ[T] κwork ρ s.val q.2 *
        ‖uvFieldPlanarTaggedImageRow Gr D₀ g UZ (q.1 + 1) q.2 -
          uvFieldPlanarTaggedImageRow Gr D₀ g U (q.1 + 1) q.2‖) := by
    calc
      _ ≤ ∑ q ∈ I, 2 * (finiteVolumeJetChartWeight Γ[T] κwork ρ s.val q.2 *
          ‖uvFieldPlanarTaggedImageRow Gr D₀ g UZ (q.1 + 1) q.2 -
            uvFieldPlanarTaggedImageRow Gr D₀ g U (q.1 + 1) q.2‖) := by
        apply Finset.sum_le_sum
        intro q hq
        calc
          _ ≤ (2 * finiteVolumeJetChartWeight Γ[T] κwork ρ s.val q.2) *
              ‖uvFieldPlanarTaggedImageRow Gr D₀ g UZ (q.1 + 1) q.2 -
                uvFieldPlanarTaggedImageRow Gr D₀ g U (q.1 + 1) q.2‖ :=
            mul_le_mul_of_nonneg_right
              (finiteVolumeJetChartWeight_half_scale_le Γ[T] hκ hρ s.property q.2)
              (norm_nonneg _)
          _ = _ := by ring
      _ = _ := by rw [Finset.mul_sum]
  have hscale : Real.sqrt ((T.scale : ℝ) * (s.val / 2)) ≤
      Real.sqrt ((T.scale : ℝ) * s.val) := by
    apply Real.sqrt_le_sqrt
    have hTscale : 0 ≤ (T.scale : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hTscale (le_of_lt s.property)]
  have hmin : min (1 / (144 * H)) F.cstar ≤ min (1 / (144 * H)) D.cstar :=
    min_le_min le_rfl (F.cstar_bound β hβ)
  have hcoef : c * Real.sqrt (min (1 / (144 * H)) F.cstar) ≤
      c * Real.sqrt (min (1 / (144 * H)) D.cstar) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmin) hc.le
  have hdecay : (c * Real.sqrt (min (1 / (144 * H)) F.cstar)) *
        Real.sqrt ((T.scale : ℝ) * (s.val / 2)) ≤
      (c * Real.sqrt (min (1 / (144 * H)) D.cstar)) *
        Real.sqrt ((T.scale : ℝ) * s.val) := by
    calc
      _ ≤ (c * Real.sqrt (min (1 / (144 * H)) F.cstar)) *
            Real.sqrt ((T.scale : ℝ) * s.val) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
  have hexp : Real.exp (-(c * Real.sqrt (min (1 / (144 * H)) D.cstar)) *
        Real.sqrt ((T.scale : ℝ) * s.val)) ≤
      Real.exp (-(c * Real.sqrt (min (1 / (144 * H)) F.cstar)) *
        Real.sqrt ((T.scale : ℝ) * (s.val / 2))) :=
    Real.exp_le_exp.mpr (by nlinarith only [hdecay])
  have hseries : 0 ≤ uvPlaneSeriesConst s.val t ρ
      (6 * P.C.externalMass * (aE / Cd)) Y := by
    unfold uvPlaneSeriesConst
    have hratio0 : 0 ≤ 8 * (ρ * Real.sqrt s.val / t) := by positivity
    have hden : 0 < 1 - 8 * (ρ * Real.sqrt s.val / t) := by linarith
    have hcoef0 := uvPlaneChartCoef_nonneg hρ (le_of_lt s.property) 0
    have ha1 : 0 ≤ 6 * P.C.externalMass * (aE / Cd) :=
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) P.C.externalMass_pos.le)
        (div_nonneg haE.le hCd.le)
    have h7 : 0 ≤ 7 * t ^ 2 * s.val * Y :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) (sq_nonneg t))
        (le_of_lt s.property)) hY
    have hnum : 0 ≤ 6 * P.C.externalMass * (aE / Cd) +
        4 * (6 * P.C.externalMass * (aE / Cd) + 7 * t ^ 2 * s.val * Y) := by
      nlinarith [ha1, h7]
    have h14 : 0 ≤ 14 * s.val * Y :=
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 14) (le_of_lt s.property)) hY
    apply add_nonneg
    · apply mul_nonneg
      · positivity
      · apply mul_nonneg
        · exact hnum
        · exact div_nonneg (sq_nonneg _) hden.le
    · exact mul_nonneg hcoef0 h14
  have hfactor : 0 ≤ Real.exp (c * Real.sqrt s.val) *
      uvPlaneSeriesConst s.val t ρ (6 * P.C.externalMass * (aE / Cd)) Y := by positivity
  have hδ : 0 ≤ coefficientRgMovingScale Cd cd β := by
    unfold coefficientRgMovingScale
    positivity
  have hpre : 0 ≤ (Real.exp (c * Real.sqrt s.val) *
      uvPlaneSeriesConst s.val t ρ (6 * P.C.externalMass * (aE / Cd)) Y) *
      coefficientRgMovingScale Cd cd β := mul_nonneg hfactor hδ
  have hbound := mul_le_mul_of_nonneg_left hexp hpre
  calc
    _ ≤ 2 * (∑ q ∈ I, finiteVolumeJetChartWeight Γ[T] κwork ρ s.val q.2 *
        ‖uvFieldPlanarTaggedImageRow Gr D₀ g UZ (q.1 + 1) q.2 -
          uvFieldPlanarTaggedImageRow Gr D₀ g U (q.1 + 1) q.2‖) := hsum
    _ ≤ 2 * ((Real.exp (c * Real.sqrt s.val) *
        uvPlaneSeriesConst s.val t ρ (6 * P.C.externalMass * (aE / Cd)) Y) *
        coefficientRgMovingScale Cd cd β *
        Real.exp (-(c * Real.sqrt (min (1 / (144 * H)) D.cstar)) *
          Real.sqrt ((T.scale : ℝ) * s.val))) := by
      exact mul_le_mul_of_nonneg_left hmass (by norm_num)
    _ ≤ _ := by
      calc
        _ ≤ 2 * ((Real.exp (c * Real.sqrt s.val) *
            uvPlaneSeriesConst s.val t ρ (6 * P.C.externalMass * (aE / Cd)) Y) *
            coefficientRgMovingScale Cd cd β *
            Real.exp (-(c * Real.sqrt (min (1 / (144 * H)) F.cstar)) *
              Real.sqrt ((T.scale : ℝ) * (s.val / 2)))) :=
          mul_le_mul_of_nonneg_left hbound (by norm_num)
        _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3
