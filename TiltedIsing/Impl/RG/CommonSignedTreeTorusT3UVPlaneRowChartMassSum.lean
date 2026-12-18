-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRowChartMass
import Mathlib.Tactic

/-! # The chart mass of the difference of two image rows, summed over the anchored coordinates

For two families `Ua`, `Ub` of children and an order `k`, the chart mass
`∑' j, ofReal (finiteVolumeJetChartWeight j) * ‖Row Ub k j - Row Ua k j‖ₑ` of the difference of
the readback rows is at most `∑' n, ofReal (uvPlaneChartCoef ρ s n) * M n k`, where `M n k`
(`uvPlaneRootsDiffMassFam`) is the pinned mass of the difference of the tagged roots at `n + 2`
external legs and order `k` (`uvPlaneRows_chartMass_le`). Hence, for a finite set `I` of orders and
coordinates with `p.1 + 1 ≤ K`, the chart mass over `I` of the differences at the successor orders is at most
`∑' n, ofReal (uvPlaneChartCoef ρ s n) * uvPlaneRootsDiffMass … K …` (`uvPlaneRows_chartMass_finset_le`),
the order-summed pinned mass of the datum bounds.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

/-- The coefficient of the chart weight at `n + 2` legs. -/
@[expose] noncomputable def uvPlaneChartCoef (ρ s : ℝ) (n : ℕ) : ℝ :=
  ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) / ((n + 2).factorial : ℝ)

theorem uvPlaneChartCoef_nonneg {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (n : ℕ) :
    0 ≤ uvPlaneChartCoef ρ s n := by
  unfold uvPlaneChartCoef
  positivity

/-- The chart weight is at most the coefficient times the pinned weight of every lift. -/
theorem uvPlane_chartWeight_le {T : RGTorusShape} {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (hs : 0 ≤ s) (n : ℕ) (a : Fin (n+2) → JetLeg) (q : Fin (n+1) → Q[T])
    (u₁ : Fin (n+1) → Γ[T]) :
    finiteVolumeJetChartWeight Γ[T] κ ρ s ⟨n, a, q⟩ ≤
      uvPlaneChartCoef ρ s n *
        (s ^ jetWordOrder a * jetPositionWeight κ s (uvPlanePinnedImage q u₁)) := by
  have hd := finiteVolumeJetDiameter_le_lift Γ[T] (uvPlanePinnedImage q u₁)
  rw [uvPlanePinnedImage_quotient] at hd
  unfold finiteVolumeJetChartWeight jetPositionWeight
  refine mul_le_mul_of_nonneg_left ?_ (uvPlaneChartCoef_nonneg hρ hs n)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hκ)
  exact mul_le_mul_of_nonneg_left hd hs

/-- The pinned mass at order `k` of the difference of the tagged roots of two families. -/
@[expose] noncomputable def uvPlaneRootsDiffMassFam {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (Ua Ub : ℕ → SourceRGRawKernel) (κ s : ℝ) {e : ℕ}
    (pin : Fin e) (x₀ : Pt) (k : ℕ) : ℝ≥0∞ :=
  ∑' y : {y : Fin e → JetLeg × Pt // (y pin).2 = x₀},
    ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val) *
      jetPositionWeight κ s (Prod.snd ∘ y.val)) *
      ∑' u : OrderedFieldRoot,
        ‖physicalT3NativeUVPlanarTaggedRoot g Ub k u e
            (Prod.fst ∘ y.val) (Prod.snd ∘ y.val) -
          physicalT3NativeUVPlanarTaggedRoot g Ua k u e
            (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)‖ₑ

/-- The order-summed mass of the datum bounds is the sum of the masses at the single orders. -/
theorem uvPlaneRootsDiffMass_eq_sum_fam {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (K : ℕ) (Ka Kb : ℕ → SourceRGRawKernel) (κ s : ℝ) {e : ℕ} (pin : Fin e)
    (x₀ : Pt) :
    uvPlaneRootsDiffMass g V K Ka Kb κ s pin x₀ = ∑ k ∈ Finset.range (K+1),
      uvPlaneRootsDiffMassFam g (fun z m α z' => if ∀ t, z' t ∈ V then Ka z m α z' else 0)
        (fun z m α z' => if ∀ t, z' t ∈ V then Kb z m α z' else 0) κ s pin x₀ k :=
  rfl

/-- The difference of two image rows at a pinned coordinate. -/
theorem uvPlaneRow_enorm_sub_le {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (Ua Ub : ℕ → Raw) (k n : ℕ) (a : Fin (n+2) → JetLeg) (q : Fin (n+1) → Q[T]) :
    ‖uvFieldPlanarTaggedImageRow G D g Ub k ⟨n, a, q⟩ -
        uvFieldPlanarTaggedImageRow G D g Ua k ⟨n, a, q⟩‖ₑ ≤
      ∑' u₁ : Fin (n+1) → Γ[T], ∑' u : OrderedFieldRoot,
        ‖physicalT3NativeUVPlanarTaggedRoot g Ub k u (n+2) a (uvPlanePinnedImage q u₁) -
          physicalT3NativeUVPlanarTaggedRoot g Ua k u (n+2) a (uvPlanePinnedImage q u₁)‖ₑ := by
  unfold uvFieldPlanarTaggedImageRow
  dsimp only
  refine (uvPlane_enorm_tsum_sub_tsum_le _ _).trans ?_
  rw [ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun u₁ => ENNReal.tsum_le_tsum fun u => le_of_eq ?_
  have hphase : ‖∏ h, finiteVolumeBBFGridRowPhase Γ[T] (G.flavorTwist D) (a h.succ).1 (u₁ h)‖ₑ
      = 1 := by
    rw [← ofReal_norm, norm_prod]
    simp [uvPlane_flavorPhase_norm_eq_one]
  rw [← mul_sub, enorm_mul, hphase, one_mul]
  rfl

/-- **The chart mass of the difference of two image rows at one order.** -/
theorem uvPlaneRows_chartMass_le {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (Ua Ub : ℕ → Raw) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (k : ℕ) :
    ∑' j : FiniteVolumeJetIndex Γ[T],
        ENNReal.ofReal (finiteVolumeJetChartWeight Γ[T] κ ρ s j) *
          ‖uvFieldPlanarTaggedImageRow G D g Ub k j - uvFieldPlanarTaggedImageRow G D g Ua k j‖ₑ ≤
      ∑' n : ℕ, ENNReal.ofReal (uvPlaneChartCoef ρ s n) *
        uvPlaneRootsDiffMassFam g Ua Ub κ s (0 : Fin (n+2)) 0 k := by
  rw [ENNReal.tsum_sigma']
  refine ENNReal.tsum_le_tsum fun n => ?_
  let F : (Fin (n+2) → JetLeg) → (Fin (n+2) → Pt) → ℝ≥0∞ := fun a x =>
    ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s x) *
      ∑' u : OrderedFieldRoot,
        ‖physicalT3NativeUVPlanarTaggedRoot g Ub k u (n+2) a x -
          physicalT3NativeUVPlanarTaggedRoot g Ua k u (n+2) a x‖ₑ
  have hcoef := uvPlaneChartCoef_nonneg hρ hs n
  calc ∑' w : (Fin (n+2) → JetLeg) × (Fin (n+1) → Q[T]),
        ENNReal.ofReal (finiteVolumeJetChartWeight Γ[T] κ ρ s ⟨n, w.1, w.2⟩) *
          ‖uvFieldPlanarTaggedImageRow G D g Ub k ⟨n, w.1, w.2⟩ -
            uvFieldPlanarTaggedImageRow G D g Ua k ⟨n, w.1, w.2⟩‖ₑ
      ≤ ∑' w : (Fin (n+2) → JetLeg) × (Fin (n+1) → Q[T]),
          ENNReal.ofReal (uvPlaneChartCoef ρ s n) *
            ∑' u₁ : Fin (n+1) → Γ[T], F w.1 (uvPlanePinnedImage w.2 u₁) := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        calc _ ≤ ENNReal.ofReal (finiteVolumeJetChartWeight Γ[T] κ ρ s ⟨n, w.1, w.2⟩) *
              ∑' u₁ : Fin (n+1) → Γ[T], ∑' u : OrderedFieldRoot,
                ‖physicalT3NativeUVPlanarTaggedRoot g Ub k u (n+2) w.1
                    (uvPlanePinnedImage w.2 u₁) -
                  physicalT3NativeUVPlanarTaggedRoot g Ua k u (n+2) w.1
                    (uvPlanePinnedImage w.2 u₁)‖ₑ :=
              mul_le_mul' le_rfl (uvPlaneRow_enorm_sub_le G D g Ua Ub k n w.1 w.2)
          _ = ∑' u₁ : Fin (n+1) → Γ[T],
              ENNReal.ofReal (finiteVolumeJetChartWeight Γ[T] κ ρ s ⟨n, w.1, w.2⟩) *
              ∑' u : OrderedFieldRoot,
                ‖physicalT3NativeUVPlanarTaggedRoot g Ub k u (n+2) w.1
                    (uvPlanePinnedImage w.2 u₁) -
                  physicalT3NativeUVPlanarTaggedRoot g Ua k u (n+2) w.1
                    (uvPlanePinnedImage w.2 u₁)‖ₑ := ENNReal.tsum_mul_left.symm
          _ ≤ ∑' u₁ : Fin (n+1) → Γ[T],
              ENNReal.ofReal (uvPlaneChartCoef ρ s n) * F w.1 (uvPlanePinnedImage w.2 u₁) := by
              refine ENNReal.tsum_le_tsum fun u₁ => ?_
              simp only [F]
              rw [← mul_assoc, ← ENNReal.ofReal_mul hcoef]
              exact mul_le_mul'
                (ENNReal.ofReal_le_ofReal (uvPlane_chartWeight_le hκ hρ hs n w.1 w.2 u₁)) le_rfl
          _ = _ := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (uvPlaneChartCoef ρ s n) *
          ∑' w : (Fin (n+2) → JetLeg) × (Fin (n+1) → Q[T]),
            ∑' u₁ : Fin (n+1) → Γ[T], F w.1 (uvPlanePinnedImage w.2 u₁) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (uvPlaneChartCoef ρ s n) * uvPlaneRootsDiffMassFam g Ua Ub κ s
          (0 : Fin (n+2)) 0 k :=
        mul_le_mul' le_rfl (uvPlane_tsum_pinnedImages_le n F)

/-- **The chart mass over a finite set of orders and coordinates.** For `V`-restricted families
`Ka`, `Kb` and a finite set `I` of pairs (primitive order, coordinate) with `p.1 + 1 ≤ K`, the chart
mass of the difference of the readback rows at the successor orders is at most
`∑' n, uvPlaneChartCoef ρ s n * (order-summed pinned mass at n + 2 legs)`. -/
theorem uvPlaneRows_chartMass_finset_le {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (K : ℕ) (Ka Kb : ℕ → SourceRGRawKernel) {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (I : Finset (ℕ × FiniteVolumeJetIndex Γ[T])) (hI : ∀ q ∈ I, q.1 + 1 ≤ K) :
    ∑ q ∈ I, ENNReal.ofReal (finiteVolumeJetChartWeight Γ[T] κ ρ s q.2) *
        ‖uvFieldPlanarTaggedImageRow G D g
              (fun z m α z' => if ∀ t, z' t ∈ V then Kb z m α z' else 0) (q.1 + 1) q.2 -
          uvFieldPlanarTaggedImageRow G D g
              (fun z m α z' => if ∀ t, z' t ∈ V then Ka z m α z' else 0) (q.1 + 1) q.2‖ₑ ≤
      ∑' n : ℕ, ENNReal.ofReal (uvPlaneChartCoef ρ s n) *
        uvPlaneRootsDiffMass g V K Ka Kb κ s (0 : Fin (n+2)) 0 := by
  let Ua : ℕ → Raw := fun z m α z' => if ∀ t, z' t ∈ V then Ka z m α z' else 0
  let Ub : ℕ → Raw := fun z m α z' => if ∀ t, z' t ∈ V then Kb z m α z' else 0
  let f : ℕ → FiniteVolumeJetIndex Γ[T] → ℝ≥0∞ := fun k j =>
    ENNReal.ofReal (finiteVolumeJetChartWeight Γ[T] κ ρ s j) *
      ‖uvFieldPlanarTaggedImageRow G D g Ub (k + 1) j - uvFieldPlanarTaggedImageRow G D g Ua (k + 1) j‖ₑ
  have h1 : ∑ q ∈ I, f q.1 q.2 ≤ ∑ k ∈ Finset.range K, ∑' j, f k j := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := I) (t := Finset.range K) (g := Prod.fst)
      (fun q hq => Finset.mem_range.mpr (Nat.lt_of_succ_le (hI q hq)))]
    refine Finset.sum_le_sum fun k _ => ?_
    have hinj : Set.InjOn Prod.snd (↑(I.filter fun q => q.1 = k) : Set (ℕ × FiniteVolumeJetIndex Γ[T])) := by
      intro q hq q' hq' h
      have e1 := (Finset.mem_filter.mp hq).2
      have e2 := (Finset.mem_filter.mp hq').2
      exact Prod.ext (e1.trans e2.symm) h
    calc ∑ q ∈ I.filter (fun q => q.1 = k), f q.1 q.2
        = ∑ q ∈ I.filter (fun q => q.1 = k), f k q.2 :=
          Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]
      _ = ∑ j ∈ (I.filter (fun q => q.1 = k)).image Prod.snd, f k j :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑' j, f k j := ENNReal.sum_le_tsum _
  have h2 : ∀ k, ∑' j, f k j ≤ ∑' n : ℕ, ENNReal.ofReal (uvPlaneChartCoef ρ s n) *
      uvPlaneRootsDiffMassFam g Ua Ub κ s (0 : Fin (n+2)) 0 (k + 1) := fun k =>
    uvPlaneRows_chartMass_le G D g Ua Ub hκ hρ hs (k + 1)
  calc ∑ q ∈ I, f q.1 q.2 ≤ ∑ k ∈ Finset.range K, ∑' n : ℕ,
        ENNReal.ofReal (uvPlaneChartCoef ρ s n) *
          uvPlaneRootsDiffMassFam g Ua Ub κ s (0 : Fin (n+2)) 0 (k + 1) :=
        h1.trans (Finset.sum_le_sum fun k _ => h2 k)
    _ = ∑' n : ℕ, ∑ k ∈ Finset.range K, ENNReal.ofReal (uvPlaneChartCoef ρ s n) *
          uvPlaneRootsDiffMassFam g Ua Ub κ s (0 : Fin (n+2)) 0 (k + 1) :=
        (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
    _ ≤ _ := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      rw [← Finset.mul_sum, uvPlaneRootsDiffMass_eq_sum_fam]
      refine mul_le_mul' le_rfl ?_
      rw [Finset.sum_range_succ']
      exact le_self_add

end TiltedIsing.Impl.RG.Packet3
