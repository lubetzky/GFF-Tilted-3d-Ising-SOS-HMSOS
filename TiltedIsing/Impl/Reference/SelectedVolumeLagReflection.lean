-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedVolumeLagHolomorphy
import TiltedIsing.Impl.Reference.SelectedSignedRows
import TiltedIsing.Impl.Reference.NativeSignedLagReality

/-! # Reflection of the signed selected volume lag -/

public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The signed volume lags are real on the real diameter of one common
selected coupling disc. This uses the finite receiving reflection and
analytic continuation of the actual signed limits. -/
theorem selectedNativeLagReflection_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let D := packet7C3SelectedChart P
      ∃ d > 0, ∀ i (w : ℤˣ) (j l : ℕ), l ≤ j → ∀ g : ℝ, |g| < d →
        (limUnder atTop (fun L : ℝ => nativeBirthColumn (D i) g w L j (j-l) +
          if l = j then nativeInitialColumn (D i) g w L j else 0)).im = 0 := by
  obtain ⟨S₁, hS₁, hDiff⟩ := selectedNativeLagHolomorphic_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂, hS₂, hSigned⟩ := selectedNativeSignedRows_of_proposition10 support hsupport hPrinted
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, ?_⟩
  intro W b s P hs D
  obtain ⟨d₁, hd₁, hHol⟩ := hDiff P (hs.trans (min_le_left ..))
  obtain ⟨d₂, _, hd₂, _, hOrd, k, u, hk, hu, _⟩ := hSigned P (hs.trans (min_le_right ..))
  let d := min d₁ d₂
  have hd : 0 < d := lt_min hd₁ hd₂
  refine ⟨d, hd, ?_⟩
  intro i w j l hl
  let F (g : ℂ) (L : ℝ) := nativeBirthColumn (D i) g w L j (j-l) +
    if l = j then nativeInitialColumn (D i) g w L j else 0
  let K (g : ℂ) := limUnder atTop (F g)
  apply selectedNativeLag_im_eq_zero_on_disc_of_column_limits P i w j l hd K
    ((hHol i w j l hl).mono (ball_subset_ball (min_le_left ..)))
  · exact fun g hg k => ((hOrd i).1 g (hg.trans_le (min_le_right ..)) k).1
  · intro g hg
    have hg₂ : (g : ℂ) ∈ ball 0 d₂ := by
      apply mem_ball_zero_iff.mpr
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hg.trans_le (min_le_right ..)
    have hLimit : Tendsto (F g) atTop (𝓝 (k i w j (j-l) g + if l = j then u i w j g else 0)) := by
      apply (hk i w g hg₂ j (j-l) (Nat.sub_le ..)).add
      split_ifs
      · exact hu i w g hg₂ j
      · exact tendsto_const_nhds
    change Tendsto (F g) atTop (𝓝 (limUnder atTop (F g)))
    rwa [hLimit.limUnder_eq]

end TiltedIsing.Impl.Reference.Packet7R1
