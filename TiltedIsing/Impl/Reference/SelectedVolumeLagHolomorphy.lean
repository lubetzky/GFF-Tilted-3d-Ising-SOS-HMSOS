-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedFiniteLagBounds

/-! # Holomorphy of the selected signed volume lags -/

public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The actual signed lags are holomorphic on a common selected coupling
disc. At maximal lag the finite-period function includes the UV remainder. -/
theorem selectedNativeLagHolomorphic_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let D := packet7C3SelectedChart P
      ∃ d > 0, ∀ i (w : ℤˣ) (j l : ℕ), l ≤ j →
        DifferentiableOn ℂ (fun g => limUnder atTop (fun L : ℝ =>
          nativeBirthColumn (D i) g w L j (j-l) +
            if l = j then nativeInitialColumn (D i) g w L j else 0)) (ball 0 d) := by
  obtain ⟨S₁, hS₁, hBounds⟩ :=
    selectedNativeFiniteLag_uniformBound_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂, hS₂, hHol⟩ :=
    selectedNativeLagHolomorphic_of_proposition10_and_uniformBounds support hsupport hPrinted
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, ?_⟩
  intro W b s P hs D
  obtain ⟨d₁, hd₁, hB⟩ := hBounds P (hs.trans (min_le_left ..))
  obtain ⟨d₂, hd₂, hH⟩ := hHol P (hs.trans (min_le_right ..))
  let r := min d₁ d₂
  have hr : 0 < r := lt_min hd₁ hd₂
  refine ⟨r/2, half_pos hr, hH r hr (min_le_right ..) ?_⟩
  intro i w j l hl
  obtain ⟨M, hM, h⟩ := hB i w j l hl
  exact ⟨M, hM, h.mono fun L hL g hg => hL g (ball_subset_ball (min_le_left ..) hg)⟩

end TiltedIsing.Impl.Reference.Packet7R1
