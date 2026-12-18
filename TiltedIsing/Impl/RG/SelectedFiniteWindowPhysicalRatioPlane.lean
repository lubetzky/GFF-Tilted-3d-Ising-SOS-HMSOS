-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalRatioLimit
public import TiltedIsing.Impl.Reference.ReceivingInteraction
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import TiltedIsing.Impl.Reference.C3SeedKineticVolume
import all TiltedIsing.Impl.Reference.C3WardUVKineticVolume

/-! # The iterated cutoff and spatial limit of the physical quadratic mesh -/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Packet7R1

/-- The physical-period scalar mesh of the UV seed has the same cutoff-first
plane limit as the native zeroth step ratio. -/
theorem finiteWindow_physicalSeedRatio_iteratedLimit
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
      ∀ (g : ℝ), ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ →
      let c := packet7InitialRadius D
      let P := packet7C3Parameters D
      let Z (L : ℝ) := P.scalarRatio (finiteLocalValues c L
        (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian (g : ℂ) L))
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun N : ℕ => P.scalarRatio (finiteLocalValues c L
          (ordinary ⟨D,L,hL,N⟩ g 0 L))) atTop (𝓝 (Z L))) ∧
      Tendsto Z atTop (𝓝 (nativeStepRatio D (g : ℂ) 0)) := by
  obtain ⟨γ, hγ, hUV⟩ := finiteWindow_physicalSeedRatio_tendsto_nativeRestart K hK hpos
  obtain ⟨η, hη, hPlane⟩ := packet7C3Native_gradTwo_tendsto_of_seedOrders_on_compact K hK hpos
  obtain ⟨_, _, _, _, H⟩ := nativeUVC3Top_ordinaryDisplacementLimit_on_compact_allTop K hK hpos
  choose U V hU hV _ using H
  refine ⟨min γ η, lt_min hγ hη, ?_⟩
  intro D hWidth g hg c P Z
  let s := c / 2
  let w : K := ⟨s, hWidth⟩
  have hs : 0 < s := Packet7R1.packet7InitialRadius_half_pos D
  have hc : 0 < c := by dsimp [s] at hs; linarith
  refine ⟨?_, ?_⟩
  · have hModes : ∀ᶠ L : ℝ in atTop,
        ∀ n ∈ ({(0,0),(0,-1),(-1,0),(-1,-1)} : Finset (ℤ × ℤ)), n ∈ irModes c L :=
      (eventually_all.mpr (fun n : ↥({(0,0),(0,-1),(-1,0),(-1,-1)} :
        Finset (ℤ × ℤ)) => wardKinetic_mode_eventually c hc n)).mono
          fun L h n hn => h ⟨n, hn⟩
    filter_upwards [eventually_ge_atTop (1/s), hModes] with L hL hMode
    intro hposL
    have hSide : 1 ≤ s * L := by rw [mul_comm]; exact (div_le_iff₀ hs).mp hL
    exact hUV D hWidth L hposL hSide g (hg.trans_le (min_le_left _ _)) hMode
  · have hGrad := hPlane D hWidth (fun β => U β w) (fun β => V β w)
      (fun β L top r => hU β w L top r)
      (fun β r => (hV β w r).congr'
        (Eventually.of_forall fun _ => VectorMeasure.etvDist_comm _ _))
      (g : ℂ) (hg.trans_le (min_le_right _ _))
    have hRatio := hGrad.neg.div_const (P.sqrtDisc : ℂ)
    unfold nativeStepRatio
    rw [gmt20NativePotential]
    change Tendsto Z atTop (𝓝 (-(limUnder atTop fun L : ℝ =>
      ((finiteLocalValues c L (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian
        (g : ℂ) L)).grad 1).2) / (P.sqrtDisc : ℂ)))
    rw [hGrad.limUnder_eq]
    exact hRatio

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
