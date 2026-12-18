-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedLagPathBound
import TiltedIsing.Impl.Reference.SelectedSignedRows
import Mathlib.Tactic

/-! # The selected volume lag pays the source-path gain -/

public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The signed receiving lag, including the initial-source column at
maximal lag, obeys the one-source path bound on a common selected disc. -/
theorem selectedNativeLagPath_le_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let D := packet7C3SelectedChart P
      ∃ d A : ℝ, 0 < d ∧ 0 < A ∧
      ∀ i (w : ℤˣ) (j l : ℕ), l ≤ j → ∀ g ∈ ball (0 : ℂ) d,
        ‖limUnder atTop (fun L : ℝ => nativeBirthColumn (D i) g w L j (j-l) +
          if l = j then nativeInitialColumn (D i) g w L j else 0)‖
          ≤ A * ‖g‖ * decay (3/4)^l := by
  obtain ⟨S₁, hS₁, hPath⟩ :=
    selectedNativeFiniteLag_path_le_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂, hS₂, hSigned⟩ := selectedNativeSignedRows_of_proposition10 support hsupport hPrinted
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, ?_⟩
  intro W b s P hs D
  obtain ⟨d₁, A, hd₁, hA, hB⟩ := hPath P (hs.trans (min_le_left ..))
  obtain ⟨d₂, _, hd₂, _, _, k, u, hk, hu, _⟩ := hSigned P (hs.trans (min_le_right ..))
  refine ⟨min d₁ d₂, A, lt_min hd₁ hd₂, hA, ?_⟩
  intro i w j l hl g hg
  have hg₂ := ball_subset_ball (min_le_right d₁ d₂) hg
  have hLimit : Tendsto (fun L : ℝ => nativeBirthColumn (D i) g w L j (j-l) +
      if l = j then nativeInitialColumn (D i) g w L j else 0)
      atTop (𝓝 (k i w j (j-l) g + if l = j then u i w j g else 0)) := by
    apply (hk i w g hg₂ j (j-l) (Nat.sub_le ..)).add
    split_ifs
    · exact hu i w g hg₂ j
    · exact tendsto_const_nhds
  rw [hLimit.limUnder_eq]
  exact le_of_tendsto hLimit.norm (hB i w g (ball_subset_ball (min_le_left d₁ d₂) hg) j l hl)

end TiltedIsing.Impl.Reference.Packet7R1
