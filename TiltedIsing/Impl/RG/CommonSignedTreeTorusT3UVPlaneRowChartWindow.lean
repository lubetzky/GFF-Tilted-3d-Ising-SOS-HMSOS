-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRowChartFinal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneChildMaskRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRowGauge
import Mathlib.Tactic

/-! # The chart mass of the physical readback rows of the exit, on the physical window

`uvPlaneRows_chartMass_le_rate_of_window` composes `uvPlaneRows_chartMass_le_rate` with the data of the
bridge `physicalT3_uvPlaneExit_eq_maskedRow_sub_row`: the masked children `K₀Z` (patterns in the kept
set `Zs`) and `K₀` (all patterns of the window inputs of `patch`) of a member, restricted to
a window `V` of the output window. The hypotheses `hKa`, `hKb`, `hord`, `hZs` of the chart mass are
discharged by `uvPlane_hKa_of_window`, `uvPlane_hKb_of_window`,
`uvPlaneFastAddressOrder_le_of_range` and the unit gauge `uvPlaneOriginalRow_unit_gauge`; the unit of
the window emission is `1` (and the radius of `hCap` is `2 * t`).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

attribute [local instance] nativeUVPlanarOuterImagesOrder

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The scale of the outer cutoff chart of a member is the member scale. -/
theorem uvPlane_outer_dStar_eq {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) : (P.O i y).shell.dStar.val = s.val := by
  have h := (P.chart i y).1
  rw [h]
  rfl

/-- **The chart mass of the difference of the readback rows of the physical window, in the rate and
the factor `δ` of the consumer.** The children are the masks of the compensated window raw kernel of
the member to the kept inputs `Zs = (vacuumPlanarWindowInputs patch).filter keep` and to all inputs of
the window `patch`, restricted to a window `V` of the output window; the rows are those of the exit
bridge `physicalT3_uvPlaneExit_eq_maskedRow_sub_row`. -/
theorem uvPlaneRows_chartMass_le_rate_of_window
    {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (e : Fin 2 → CoefficientRgEdge)
    (sites : ℕ ≃ HexCoord) (patch : Finset HexVertex)
    (keep : TorusFirstTreesPlanarInput → Prop) [DecidablePred keep]
    {n d : ℕ} (loc : HexVertex → Fin n) (x : Fin n → Pt)
    (hsite : ∀ v ∈ patch, x (loc v) = torusFirstStepModeCoordinates v.1)
    (V : Finset Pt) (hV : ∀ t ∈ V, ∃ q : Fin d, firstTreeWindowSite sites d q = -t)
    {κ c Ci Cg Cp t : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing
        (sourceRGShellPairing (P.O i y) (movingNativeCorrectionSymbol (P.O i y))) s.val)
        (κ + 2*c) s.val Ci Cg Cp)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c) (ht : 0 < t) (cap : ℝ≥0∞)
    (hCap : ∀ pin : Pt, ∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree,
      ∑' x' : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s.val * h.2.2.val.outgoingLength
        (h.pinnedWord root pin x')))) * h.assignedMass D β ξ (P.K i).weights
          ((P.K i).covariance.kernel y) ((P.K i).externalKernel y) (2*t) κ s.val pin root x' ≤ cap)
    (K : ℕ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {H : ℝ} (hH : D.shapeConstant ≤ H)
    (root : HexCoord) (hkeep : ∀ P', UVSectionKeep D T root P' → keep P')
    (ρ₀ : ℝ) (hρ₀0 : 0 ≤ ρ₀)
    (hρ₀ : firstIntegrationLatticeLength ((0 : Pt) - torusFirstStepModeCoordinates root) ≤ ρ₀)
    (Gr : CoefficientRgSampledPhysicalGrid T) {ρ : ℝ} (hρ : 0 < ρ)
    (hr : 8 * (ρ * Real.sqrt s.val / t) < 1)
    (I : Finset (ℕ × FiniteVolumeJetIndex Γ[T])) (hI : ∀ q ∈ I, q.1 + 1 ≤ K)
    {δ a₁ Y : ℝ} (hδ : 0 ≤ δ) (ha₁ : 0 ≤ a₁) (hY : 0 ≤ Y)
    (hcapδ : cap ≤ ENNReal.ofReal (a₁ * δ))
    (hmag : ((coefficientRgCompensatingJet y.val).magnitude : ℝ) ≤ Y * δ)
    (hb : 512*(ENNReal.ofReal t)⁻¹^2*(2*((Fintype.card JetLeg : ℝ≥0∞) *
            ENNReal.ofReal (Ci/s.val)))*
          (cap + (ENNReal.ofReal (t^2) *
            ENNReal.ofReal (14*s.val*((coefficientRgCompensatingJet y.val).magnitude : ℝ)))/2) ≤ 2⁻¹)
    (hg : 1024*(ENNReal.ofReal t)⁻¹^2*ENNReal.ofReal (Cg*s.val) ≤ 2⁻¹) :
    let O := P.O i y
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let D₀ := physicalNativeShellChart (movingNativeChart O)
    let Zs := (vacuumPlanarWindowInputs patch).filter keep
    let K₀ := physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites
      (uvPlanarFitsIn (vacuumPlanarWindowInputs patch))
    let U (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀ j) []
    let K₀Z := physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites (uvPlanarFitsIn Zs)
    let UZ (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀Z j) []
    ∑ q ∈ I, finiteVolumeJetChartWeight Γ[T] κ ρ s.val q.2 *
        ‖uvFieldPlanarTaggedImageRow Gr D₀ g UZ (q.1 + 1) q.2 -
          uvFieldPlanarTaggedImageRow Gr D₀ g U (q.1 + 1) q.2‖ ≤
      (Real.exp (c * Real.sqrt (s.val * (1 + ρ₀))) * uvPlaneSeriesConst s.val t ρ a₁ Y) * δ *
        Real.exp (-(c * Real.sqrt (min (1 / (144 * H)) D.cstar)) *
          Real.sqrt ((T.scale : ℝ) * s.val)) := by
  intro O g D₀ Zs K₀ U K₀Z UZ
  have hZall : ∀ a ∈ vacuumPlanarWindowInputs patch, a.support ⊆ patch := fun a ha =>
    (mem_vacuumPlanarWindowInputs patch a).mp ha
  have hsub : Zs ⊆ vacuumPlanarWindowInputs patch := Finset.filter_subset _ _
  have hZ : ∀ a ∈ Zs, a.support ⊆ patch := fun a ha => hZall a (hsub ha)
  have hsc : (Real.sqrt P.C.scale : ℂ) ≠ 0 := by
    have : 0 < P.C.scale := by rw [P.scale_eq]; exact P.d_pos
    exact_mod_cast (Real.sqrt_pos.mpr this).ne'
  have hsA : ∀ a ∈ vacuumPlanarWindowInputs patch, ∀ v ∈ a.support,
      x (loc v) = torusFirstStepModeCoordinates v.1 := fun a ha v hv => hsite v (hZall a ha hv)
  have hKa : ∀ z ≤ K, ∀ m, 2 ≤ m → ∀ (α : Fin m → JetLeg) (w : Fin m → Pt),
      (if ∀ t, w t ∈ V then K₀Z z m α w else 0) =
        ∑ j : UVPlaneFastRawAddress (vacuumPlanarWindowInputs patch) (Finset.range K) d,
          if uvPlaneFastAddressOrder j = z ∧ uvPlaneFastAddressInPatterns Zs j then
            uvPlaneOriginalRow D β ξ (P.K i).weights ((P.K i).covariance.kernel y)
              ((P.K i).externalKernel y) x loc (uvPlaneChartInv sites) 1
              (vacuumPlanarWindowInputs patch) (Finset.range K) (P.O i y).shell.p y.val s.val V
              j m α w else 0 := by
    intro z hz m hm α w
    rw [uvPlane_hKa_of_window Q P i y e sites patch Zs (vacuumPlanarWindowInputs patch) hsub hZ K
      loc x hsite V hV z hz m hm α w]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : uvPlaneFastAddressOrder j = z ∧ uvPlaneFastAddressInPatterns Zs j
    · rw [ite_eq_left hj, ite_eq_left hj, uvPlane_outer_dStar_eq P i y]
      exact uvPlaneOriginalRow_unit_gauge D β ξ (P.K i).weights ((P.K i).covariance.kernel y)
        ((P.K i).externalKernel y) x loc (uvPlaneChartInv sites) hsc _ _ _ _ _ _ _ _ _ _
    · rw [ite_eq_right hj, ite_eq_right hj]
  have hKb : ∀ z ≤ K, ∀ m, 2 ≤ m → ∀ (α : Fin m → JetLeg) (w : Fin m → Pt),
      (if ∀ t, w t ∈ V then K₀ z m α w else 0) =
        ∑ j : UVPlaneFastRawAddress (vacuumPlanarWindowInputs patch) (Finset.range K) d,
          if uvPlaneFastAddressOrder j = z then
            uvPlaneOriginalRow D β ξ (P.K i).weights ((P.K i).covariance.kernel y)
              ((P.K i).externalKernel y) x loc (uvPlaneChartInv sites) 1
              (vacuumPlanarWindowInputs patch) (Finset.range K) (P.O i y).shell.p y.val s.val V
              j m α w else 0 := by
    intro z hz m hm α w
    rw [uvPlane_hKb_of_window Q P i y e sites patch (vacuumPlanarWindowInputs patch) hZall K loc x
      hsite V hV z hz m hm α w]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : uvPlaneFastAddressOrder j = z
    · rw [ite_eq_left hj, ite_eq_left hj, uvPlane_outer_dStar_eq P i y]
      exact uvPlaneOriginalRow_unit_gauge D β ξ (P.K i).weights ((P.K i).covariance.kernel y)
        ((P.K i).externalKernel y) x loc (uvPlaneChartInv sites) hsc _ _ _ _ _ _ _ _ _ _
    · rw [ite_eq_right hj, ite_eq_right hj]
  have h1 : 2 * (t * max ‖(1 : ℂ)‖ ‖(1 : ℂ)⁻¹‖) = 2 * t := by simp
  have hCap' : ∀ pin : Pt, ∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree,
      ∑' x' : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s.val * h.2.2.val.outgoingLength
        (h.pinnedWord root pin x')))) * h.assignedMass D β ξ (P.K i).weights
          ((P.K i).covariance.kernel y) ((P.K i).externalKernel y)
          (2 * (t * max ‖(1 : ℂ)‖ ‖(1 : ℂ)⁻¹‖)) κ s.val pin root x' ≤ cap := by
    intro pin
    rw [h1]
    exact hCap pin
  have hZs : ∀ P' ∈ vacuumPlanarWindowInputs patch, UVSectionKeep D T root P' → P' ∈ Zs :=
    fun P' hP' hk => Finset.mem_filter.mpr ⟨hP', hkeep P' hk⟩
  have hmain := uvPlaneRows_chartMass_le_rate D β ξ (P.K i).weights ((P.K i).covariance.kernel y)
    ((P.K i).externalKernel y) x loc (uvPlaneChartInv sites) 1 (vacuumPlanarWindowInputs patch)
    (Finset.range K) hsA y.val g G hκ hc ht cap hCap' V K Zs
    (fun j => uvPlaneFastAddressOrder_le_of_range j)
    K₀Z K₀ hKa hKb hT hH root hZs ρ₀ hρ₀0 hρ₀
    Gr D₀ hρ hr I hI hδ ha₁ hY hcapδ hmag hb hg
  refine le_of_eq_of_le (Finset.sum_congr rfl fun q _ => ?_) hmain
  rw [norm_sub_rev]
  rfl

end TiltedIsing.Impl.RG.Packet3
