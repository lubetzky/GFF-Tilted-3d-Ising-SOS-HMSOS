-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedFiniteLagHolomorphy
import TiltedIsing.Impl.Reference.SelectedSignedRows
import TiltedIsing.Impl.Reference.NativeLagReflection
import Mathlib.Tactic

/-! # Holomorphy from bounded finite-period signed lags -/

public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- A common finite-period bound at each fixed lag promotes the actual
signed volume limits to holomorphic functions. The constant and period
threshold may depend on the chart, chirality, depth and lag. -/
theorem selectedNativeLagHolomorphic_of_proposition10_and_uniformBounds
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let D := packet7C3SelectedChart P
      let F i (w : ℤˣ) (j l : ℕ) (L : ℝ) (g : ℂ) :=
        nativeBirthColumn (D i) g w L j (j-l) + if l = j then nativeInitialColumn (D i) g w L j else 0
      ∃ d > 0, ∀ r : ℝ, 0 < r → r ≤ d →
        (∀ i w j l, l ≤ j → ∃ M ≥ 0, ∀ᶠ L in atTop, ∀ g ∈ ball (0 : ℂ) r,
          ‖F i w j l L g‖ ≤ M) →
        ∀ i w j l, l ≤ j →
          DifferentiableOn ℂ (fun g => limUnder atTop (fun L => F i w j l L g)) (ball 0 (r/2)) := by
  obtain ⟨Sf,hSf,hFinite⟩ := selectedNativeFiniteLag_analyticOnNhd_of_proposition10 support hsupport hPrinted
  obtain ⟨Ss,hSs,hSigned⟩ := selectedNativeSignedRows_of_proposition10 support hsupport hPrinted
  refine ⟨min Sf Ss, lt_min hSf hSs, ?_⟩
  intro W b s P hs D F
  obtain ⟨df,hdf,hF⟩ := hFinite P (hs.trans (min_le_left ..))
  obtain ⟨ds,A,hds,hA,hOrd,k,u,hk,hu,hRec⟩ := hSigned P (hs.trans (min_le_right ..))
  refine ⟨min df ds, lt_min hdf hds, ?_⟩
  intro r hr hrd hBounds i w j l hl
  obtain ⟨M,hM,hB⟩ := hBounds i w j l hl
  have hK (g : ℂ) (hg : g ∈ ball (0 : ℂ) r) :
      Tendsto (fun L => F i w j l L g) atTop
        (𝓝 (limUnder atTop (fun L => F i w j l L g))) := by
    have hg' := ball_subset_ball (hrd.trans (min_le_right ..)) hg
    have hLim : Tendsto (fun L => F i w j l L g) atTop
        (𝓝 (k i w j (j-l) g + if l = j then u i w j g else 0)) := by
      apply (hk i w g hg' j (j-l) (Nat.sub_le ..)).add
      split_ifs with he
      · exact hu i w g hg' j
      · exact tendsto_const_nhds
    rwa [hLim.limUnder_eq]
  refine nativeLag_holomorphic_of_finite_column_bounds (D i) w j l hr hM
    (fun g => limUnder atTop (fun L => F i w j l L g)) ?_ hK
  filter_upwards [hF i w j l, hB] with L hFL hBL
  exact ⟨hFL.differentiableOn.mono (ball_subset_ball (hrd.trans (min_le_left ..))), hBL⟩

end TiltedIsing.Impl.Reference.Packet7R1
