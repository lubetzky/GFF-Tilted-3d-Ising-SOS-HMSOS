-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRowChartRate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneDatumKeepHnk
import Mathlib.Tactic

/-! # The chart mass of the difference of the kept and all-inputs rows, in the rate of the consumer

`uvPlaneRows_chartMass_le_rate`: for `V`-restricted children over the kept inputs `Zs` (`Ka`) and over
all inputs `A` (`Kb`) of a torus `T ∈ D.tori` of shape norm at most `H`, a root `root` and a finite set
`I` of primitive orders and anchored coordinates with `q.1 + 1 ≤ K`, the real chart mass
`∑_{q ∈ I} finiteVolumeJetChartWeight q.2 * ‖Row Kb (q.1+1) q.2 - Row Ka (q.1+1) q.2‖` is at most
`Cexp * Cser * δ * exp (-rate * √(T.scale * s))` with `rate = c √(min (1/(144 H)) cstar)`. Inputs: the cap
`hCap` and `cap ≤ ofReal (a₁ δ)`, the magnitude `mag ≤ Y δ`, the two ratio conditions `hb`, `hg`, the
ratio `8 ρ √s / t < 1`, the representations `hKa`, `hKb`, and `hZs` (every kept input lies in `Zs`);
the far-or-oversize hypothesis is discharged by `uvSection_hnk`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

theorem uvPlane_inv_four_le_of_inv_two {X Y : ℝ≥0∞} (hX : X ≤ 2⁻¹) (hY : Y ≤ 2⁻¹) :
    (4 : ℝ≥0∞)⁻¹ ≤ (1 - X) * (1 - Y) := by
  have h2 : (2⁻¹ : ℝ≥0∞) ≤ 1 - X := by
    calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := ENNReal.one_sub_inv_two.symm
      _ ≤ 1 - X := tsub_le_tsub_left hX 1
  have h2' : (2⁻¹ : ℝ≥0∞) ≤ 1 - Y := by
    calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := ENNReal.one_sub_inv_two.symm
      _ ≤ 1 - Y := tsub_le_tsub_left hY 1
  calc (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num
    _ ≤ _ := mul_le_mul' h2 h2'

/-- The section root at the origin: the pinned position `0` is at the centre of the mode coordinates, so
that `ρ₀ = 0` is admissible. -/
theorem uvPlane_origin_latticeLength :
    firstIntegrationLatticeLength ((0 : Pt) - torusFirstStepModeCoordinates 0) ≤ 0 := by
  have h : ((0 : Pt) - torusFirstStepModeCoordinates 0) = 0 := by
    rw [map_zero, sub_zero]
  rw [h]
  simp [firstIntegrationLatticeLength, momentumNorm]

/-- **The chart mass of the difference of the readback rows, in the rate and the factor `δ` of the
consumer.** -/
theorem uvPlaneRows_chartMass_le_rate
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n b : ℕ} (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (A : Finset TorusFirstTreesPlanarInput) (O : Finset ℕ)
    (hsite : ∀ P ∈ A, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    {p : Fin 2 → ℝ × ℝ} (y : PhysicalChartParameter)
    (g : JetKernelOneStepPairingData p) {κ s c Ci Cg Cp t : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) (κ + 2*c) s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c) (ht : 0 < t) (cap : ℝ≥0∞)
    (hCap : ∀ pin : Pt, ∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree,
      ∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord root pin x)))) * h.assignedMass D β ξ weights fast emit
          (2*(t * max ‖u‖ ‖u⁻¹‖)) κ s pin root x ≤ cap)
    (V : Finset Pt) (K : ℕ)
    (Zs : Finset TorusFirstTreesPlanarInput)
    (hord : ∀ j : UVPlaneFastRawAddress A O b, uvPlaneFastAddressOrder j ≤ K)
    (Ka Kb : ℕ → SourceRGRawKernel)
    (hKa : ∀ z ≤ K, ∀ m, 2 ≤ m → ∀ (α : Fin m → JetLeg) (x : Fin m → Pt),
      (if ∀ t, x t ∈ V then Ka z m α x else 0) =
        ∑ j : UVPlaneFastRawAddress A O b, if uvPlaneFastAddressOrder j = z ∧
          uvPlaneFastAddressInPatterns Zs j then
          uvPlaneOriginalRow D β ξ weights fast emit site loc sites u A O p y s V j m α x else 0)
    (hKb : ∀ z ≤ K, ∀ m, 2 ≤ m → ∀ (α : Fin m → JetLeg) (x : Fin m → Pt),
      (if ∀ t, x t ∈ V then Kb z m α x else 0) =
        ∑ j : UVPlaneFastRawAddress A O b, if uvPlaneFastAddressOrder j = z then
          uvPlaneOriginalRow D β ξ weights fast emit site loc sites u A O p y s V j m α x else 0)
    {T : RGTorusShape} (hT : T ∈ D.tori) {H : ℝ} (hH : D.shapeConstant ≤ H)
    (root : HexCoord) (hZs : ∀ P ∈ A, UVSectionKeep D T root P → P ∈ Zs)
    (ρ₀ : ℝ) (hρ₀0 : 0 ≤ ρ₀)
    (hρ₀ : firstIntegrationLatticeLength ((0 : Pt) - torusFirstStepModeCoordinates root) ≤ ρ₀)
    (Gr : CoefficientRgSampledPhysicalGrid T)
    (D₀ : AdaptedInfraredCutoffData) {ρ : ℝ} (hρ : 0 < ρ)
    (hr : 8 * (ρ * Real.sqrt s / t) < 1)
    (I : Finset (ℕ × FiniteVolumeJetIndex Γ[T])) (hI : ∀ q ∈ I, q.1 + 1 ≤ K)
    {δ a₁ Y : ℝ} (hδ : 0 ≤ δ) (ha₁ : 0 ≤ a₁) (hY : 0 ≤ Y)
    (hcapδ : cap ≤ ENNReal.ofReal (a₁ * δ))
    (hmag : ((coefficientRgCompensatingJet y).magnitude : ℝ) ≤ Y * δ)
    (hb : 512*(ENNReal.ofReal t)⁻¹^2*(2*((Fintype.card JetLeg : ℝ≥0∞) *
            ENNReal.ofReal (Ci/s)))*
          (cap + (ENNReal.ofReal (t^2) *
            ENNReal.ofReal (14*s*((coefficientRgCompensatingJet y).magnitude : ℝ)))/2) ≤ 2⁻¹)
    (hg : 1024*(ENNReal.ofReal t)⁻¹^2*ENNReal.ofReal (Cg*s) ≤ 2⁻¹) :
    ∑ q ∈ I, finiteVolumeJetChartWeight Γ[T] κ ρ s q.2 *
        ‖uvFieldPlanarTaggedImageRow Gr D₀ g
              (fun z m α z' => if ∀ t, z' t ∈ V then Kb z m α z' else 0) (q.1 + 1) q.2 -
          uvFieldPlanarTaggedImageRow Gr D₀ g
              (fun z m α z' => if ∀ t, z' t ∈ V then Ka z m α z' else 0) (q.1 + 1) q.2‖ ≤
      (Real.exp (c * Real.sqrt (s * (1 + ρ₀))) * uvPlaneSeriesConst s t ρ a₁ Y) * δ *
        Real.exp (-(c * Real.sqrt (min (1 / (144 * H)) D.cstar)) *
          Real.sqrt ((T.scale : ℝ) * s)) := by
  have hs : 0 < s := G.scale_pos
  have hmag0 : 0 ≤ ((coefficientRgCompensatingJet y).magnitude : ℝ) := by positivity
  set R : ℝ := (vacuumTreeSystole T / 4 - 1 - ρ₀) / 6 with hR
  have hnk := uvSection_hnk D β ξ weights T root A Zs hZs ρ₀ R (by rw [hR]; linarith)
  have hmain := uvPlaneRows_chartMass_le_of_notKept D β ξ weights fast emit site loc sites u A O
    hsite y g G hκ hc ht cap hCap V K Zs hord Ka Kb hKa hKb (torusFirstStepModeCoordinates root) ρ₀
    R (D.cstar * (T.scale : ℝ)) hρ₀ hnk Gr D₀ hρ.le hr I hI
  have hden := uvPlane_inv_four_le_of_inv_two hb hg
  have hser := uvPlane_seriesConst_le (cap := cap) hs ht hρ.le hr hδ ha₁ hY hmag0 hmag hcapδ hden
  have hdec := uvPlane_decay_le_rate D hT hH (s := s) (c := c) (ρ₀ := ρ₀) hs.le hc hρ₀0
  have hE : ENNReal.ofReal (Real.exp (-c * Real.sqrt (s * min R (D.cstar * (T.scale : ℝ) - 1)))) ≤
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * (1 + ρ₀))) *
        Real.exp (-(c * Real.sqrt (min (1 / (144 * H)) D.cstar)) * Real.sqrt ((T.scale : ℝ) * s))) :=
    ENNReal.ofReal_le_ofReal hdec
  have hfin := hmain.trans (mul_le_mul' hE hser)
  rw [← ENNReal.ofReal_mul (by positivity)] at hfin
  have hcw : ∀ q ∈ I, 0 ≤ finiteVolumeJetChartWeight Γ[T] κ ρ s q.2 := fun q _ =>
    (finiteVolumeJetChartWeight_pos Γ[T] κ ρ s hρ hs q.2).le
  have hsum : ENNReal.ofReal (∑ q ∈ I, finiteVolumeJetChartWeight Γ[T] κ ρ s q.2 *
        ‖uvFieldPlanarTaggedImageRow Gr D₀ g
              (fun z m α z' => if ∀ t, z' t ∈ V then Kb z m α z' else 0) (q.1 + 1) q.2 -
          uvFieldPlanarTaggedImageRow Gr D₀ g
              (fun z m α z' => if ∀ t, z' t ∈ V then Ka z m α z' else 0) (q.1 + 1) q.2‖) =
      ∑ q ∈ I, ENNReal.ofReal (finiteVolumeJetChartWeight Γ[T] κ ρ s q.2) *
        ‖uvFieldPlanarTaggedImageRow Gr D₀ g
              (fun z m α z' => if ∀ t, z' t ∈ V then Kb z m α z' else 0) (q.1 + 1) q.2 -
          uvFieldPlanarTaggedImageRow Gr D₀ g
              (fun z m α z' => if ∀ t, z' t ∈ V then Ka z m α z' else 0) (q.1 + 1) q.2‖ₑ := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun q hq => mul_nonneg (hcw q hq) (norm_nonneg _))]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [ENNReal.ofReal_mul (hcw q hq), ofReal_norm]
  rw [← hsum] at hfin
  have hpos : 0 ≤ (Real.exp (c * Real.sqrt (s * (1 + ρ₀))) *
        Real.exp (-(c * Real.sqrt (min (1 / (144 * H)) D.cstar)) * Real.sqrt ((T.scale : ℝ) * s))) *
        (δ * uvPlaneSeriesConst s t ρ a₁ Y) := by
    have hser0 : 0 ≤ uvPlaneSeriesConst s t ρ a₁ Y := by
      unfold uvPlaneSeriesConst
      have hr0 : 0 ≤ 8 * (ρ * Real.sqrt s / t) := by positivity
      have := uvPlaneChartCoef_nonneg hρ.le hs.le 0
      have hq : 0 ≤ (8 * (ρ * Real.sqrt s / t)) ^ 2 / (1 - 8 * (ρ * Real.sqrt s / t)) :=
        div_nonneg (by positivity) (by linarith)
      positivity
    positivity
  have := (ENNReal.ofReal_le_ofReal_iff hpos).mp hfin
  calc _ ≤ _ := this
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3
