-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeTrackProbeInputs
public import TiltedIsing.Impl.RG.RouteBReferenceNativeUnaryAssembly
import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeMassLimit
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.PositionStepRatioRun
import all TiltedIsing.Impl.Reference.NativeMarkedContactComparison

/-! # Proper unary probe limits on the concrete restored track -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- The actual native unary contraction converges on the same incoming
rows as the rooted positive-order comparison, for either tested chirality. -/
theorem routeB_nativeTrackUnaryProbe_tendsto_of_comparedTracks
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ cap : ℝ, 1 ≤ Γ ∧ 0 < cap ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (w wOut : ℤˣ) (g : ℂ) (j : ℕ)
      (B κ ρ : ℝ), 0 < κ → κ ≤ cap → 0 < ρ → 20 * Real.sqrt Γ ≤ ρ →
    let D := packet7C3SelectedChart P i
    ∀ (ordT : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
      (ordP : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2),
    routeB_nativeOrdinaryTrackAt D g κ ρ B ordT ordP j →
    routeB_nativeRestoredTrackAt D g w κ ρ ordP j →
    packet7C3ComplexOutgoingDensity D g 0 w ≠ 0 →
    let c := packet7InitialRadius D
    let d := (nativeDivisor D g j)⁻¹
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let base := nativePositionOrdinaryTrackSeedLabels
    let O := (nativePositionTrackLabels base j).2
    let M := (routeB_nativeRestoredTrackLabels D w j).2
    let L := nativeColumnLabels O M
    let q := packet7C3ComplexOutgoingDensity D g 0 w
    let V := nativeColumnWords O M (nativePositionPlaneTrack base D g 1 0 ordP j 0)
      (q • routeB_nativeRestoredPlaneTrack D g w ordP j 1)
    Tendsto (fun t => nativeOutgoingProbe D g wOut t (j+1) (nativeSelfContraction D g t j
        (nativePositionTorusTrackTarget D g w 0 j t 1))) atTop
      (𝓝 (∑' l, ∑' K : NativePositionProperUnarySubset (L.colors 1 l),
        let dirs : Fin 1 → Fin (L.degree 1 l) → List (Fin 2) := fun _ => L.directions 1 l
        routeBPlaneOutgoingProbe D g wOut (j+1) a K.val.colors (K.val.directions dirs)
          (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs (fun k => ⟨0,k⟩)
            (fun _ => V 1 l) (fun _ => d) 1))) := by
  obtain ⟨Γ, cap, hΓ, hcap, hProbe⟩ := routeB_nativeSelf_tendsto_plane_of_maskedInput P
  refine ⟨Γ, cap, hΓ, hcap, ?_⟩
  intro i w wOut g j B κ ρ hκ hκcap hρ hGram D ordT ordP hOrd hMark hq c d a base O M L q V
  obtain ⟨U, hDirs, _, hMass, hCmp, hRead⟩ :=
    routeB_nativeTrackProbeInputs_of_comparedTracks D g w j κ ρ B hκ hρ hq ordT ordP hOrd hMark
  let R := ((2 : ℝ)^j)⁻¹
  let T (t : ℝ) := c/2*t
  let A := ρ/2
  have hA : 0 < A := half_pos hρ
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hd : ‖d‖ ≤ 4 := (nativeDivisor_inv_norm_le_of_smallStepRatio D g j hOrd.1).trans (by norm_num)
  have hPrice : Real.sqrt ‖d‖ * A ≤ ρ := by
    have hs := (Real.sqrt_le_sqrt hd).trans_eq (show Real.sqrt 4 = 2 by norm_num)
    exact (mul_le_mul_of_nonneg_right hs hA.le).trans_eq (by dsimp [A]; ring)
  have hWin l : (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(V 1 l).variation) < ⊤ := by
    have h := (ENNReal.le_tsum l).trans_lt hMass
    exact ENNReal.lt_top_of_mul_ne_top_right h.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hTree : Γ ≤ (A/4)^2 := by
    have hh : Real.sqrt Γ ≤ A/4 := by dsimp [A]; linarith [Real.sqrt_nonneg Γ]
    simpa only [Real.sq_sqrt (zero_le_one.trans hΓ)] using pow_le_pow_left₀ (Real.sqrt_nonneg Γ) hh 2
  have hScaled := routeB_nativeProbe_scaled_difference_tendsto (L.degree 1)
    (L.directions 1) T κ ρ R 4 hρ.le hR.le (by norm_num) d hd (fun t => U t 1)
    (fun _ => V 1) (hCmp 1)
  let : ∀ l, IsFiniteMeasure (V 1 l).variation :=
    isFiniteMeasure_variation_of_planeFamilyMass_lt_top (L.degree 1) (L.positive 1)
      κ ρ R R hκ.le hρ hR (L.directions 1) (V 1) hMass
  exact hProbe i g wOut j (hOrd.1.trans (by norm_num)) κ hκ hκcap L (hDirs 1) U V
    (A/2) A (half_pos hA) hA (by linarith only [hA]) hTree hWin
    ((plane_degreeReserve L 1 κ ρ R A hA.le d (by simpa only [mul_comm A] using hPrice) V).trans_lt hMass)
    (by simpa only [show Real.sqrt 4 = 2 by norm_num, A, Pi.sub_apply] using hScaled)
    (fun t => nativePositionTorusTrackTarget D g w 0 j t 1)
    (hRead.mono fun t ht hp => ⟨(ht hp).1 1, fun z => ((ht hp).2 1 z).2⟩)

end TiltedIsing.Impl.Reference.Packet7R1
