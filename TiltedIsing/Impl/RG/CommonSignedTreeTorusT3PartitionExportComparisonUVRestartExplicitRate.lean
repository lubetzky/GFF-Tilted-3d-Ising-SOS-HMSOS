-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonWindingExplicitRate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarLengthMember
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartS8Vacuum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedInputMonotone

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped Topology

/-- Preflight the original UV restart on the comparison frame. A common
packing constant covers winding, the bare planar length sum and the
ordinary initializer's packing requirement. -/
theorem s8Stopped_comparisonUVRestart_of_explicitComparisonCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {hL : FreeLiquidLawExistenceInput} {hP : HoneycombTorusParitySignInput}
    {pressure : {x : ℝ // 0 < x}} {lo extBound ρW : ℝ}
    {hlo : 0 < lo} {hExt : 0 < extBound} {hρW : 0 < ρW}
    {hFree : ∀ i : W.weights, pressure.val ≤ freeDimerPressure i.val}
    (hGuard : S8SelectedExplicitComparisonCaps S hL hP pressure hlo hExt hρW hFree)
    (hReceiver : S8SelectedReceiverGuards S pressure) (Kpack : ℝ) :
    ∃ κMax c C Bw B σ τ : ℝ, 0 < κMax ∧ 0 < c ∧ 0 < C ∧ Kpack ≤ C ∧
      0 < Bw ∧ 0 < B ∧ 0 < σ ∧ 0 < τ ∧
      c ≤ min (τ * Real.sqrt (1 / (48 * S.H.val))) (σ / (96 * S.H.val)) ∧
    ∀ᶠ β : ℝ in atTop, ∀ _hβ : β ∈ (F.D.slice β).betaRange, ∃ N₀ : ℕ,
    ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β), N₀ ≤ p.T.scale →
      let O := S.P.O p.i p.y
      let A := movingNativeChart O
      ∀ (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
        (selected : Fin 2 → Fin p.G.modes),
      PhysicalT3TerminalGeometry p.G A u selected p.frame.J lo (2 * lo) →
      ∀ r : ℝ, r ≠ 0 → ∀ {κ : ℝ} (hκ : 0 ≤ κ), κ ≤ κMax →
      ∀ E : Finset CoefficientRgEdge,
      O.shell.dStar.val ≤ 1 ∧ (∀ i, physicalTorusUVJetFactor p.G p.frame O 0 i ≠ 0) ∧
      physicalT3_uvSmoothAlternatingWindingAt (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
        (S.P.cut p.i) r (fun q => q.out) E κ ρW O.shell.dStar.val c C Bw hκ hρW O.shell.dStar.property ∧
      ∀ m (e : Fin (m + 1) → E),
        physicalFieldBarePlanarSmoothLengthBound (F.D.slice β) β p.ξ.val (S.P.cut p.i).cutoff.weights p.G
          p.frame O (Subtype.val ∘ e) κ ρW O.shell.dStar.val σ τ hρW O.shell.dStar.property (B * C ^ (m + 1)) := by
  obtain ⟨κw, cw, Cw, Bw, hκw, hcw, hCw, hBw, hWind⟩ :=
    s8Stopped_comparisonUVWinding_of_explicitComparisonCaps hGuard
  let lengthSpec := physicalFieldBarePlanarSmoothChart_lengthMass_of_memberCaps
    F.D W hL hP S.support.property hExt hρW
  obtain ⟨κl, σ, τ, Cl, B, hκl, hσ, hτ, hCl, hB, hLength⟩ :=
    lengthSpec.choose_spec.2 S.P hGuard.lengthScale hGuard.externalMass
  let rateTail := min (τ * Real.sqrt (1 / (48 * S.H.val))) (σ / (96 * S.H.val))
  have hPositiveShape : 0 < S.H.val := S.H.property
  have hRateTail : 0 < rateTail := by
    dsimp only [rateTail]
    exact lt_min (mul_pos hτ (Real.sqrt_pos.2 (by positivity))) (by positivity)
  let c := min cw rateTail
  let C := max Kpack (max Cw Cl)
  have hCw' : Cw ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hCl' : Cl ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨min κw κl, c, C, Bw, B, σ, τ, lt_min hκw hκl, lt_min hcw hRateTail,
    hCw.trans_le hCw', le_max_left .., hBw, hB, hσ, hτ, min_le_right .., ?_⟩
  filter_upwards [hWind, hLength] with β hWind hLength
  intro hβ
  obtain ⟨N₀, hWind⟩ := hWind hβ
  refine ⟨N₀, ?_⟩
  intro Nseed p hSize O A u selected hGeo r hr κ hκ hκMax E
  have hScale : O.shell.dStar = S.s := (S.P.chart p.i p.y).1
  refine ⟨by rw [hScale]; exact hReceiver.scale_le_one,
    p.uvJetFactor_zero_ne, ?_, ?_⟩
  · exact physicalT3_uvSmoothAlternatingWindingAt_mono (F.D.slice β) β p.ξ.val p.hT
      p.G p.frame O (S.P.cut p.i) r (fun q => q.out) E hκ hρW O.shell.dStar.property
      hCw hBw.le hCw' le_rfl (min_le_left ..)
      (hWind p hSize u selected hGeo r hr (fun q => q.out) Quotient.out_eq hκ
        (hκMax.trans (min_le_left ..)) E)
  · intro m e
    have hrow := hLength hβ p.ξ.val (coefficientRgSlopeMemSlice F.range p.ξ.property β) p.cert
      p.G p.i p.frame p.hf hκ (hκMax.trans (min_le_right ..)) (Subtype.val ∘ e)
    rw [p.member_eq] at hrow
    have hBound : B * Cl ^ (m + 1) ≤ B * C ^ (m + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hCl.le hCl' _) hB.le
    rw [hScale]
    exact ⟨hrow.1, hrow.2.trans hBound⟩

end TiltedIsing.Impl.RG.Packet3
