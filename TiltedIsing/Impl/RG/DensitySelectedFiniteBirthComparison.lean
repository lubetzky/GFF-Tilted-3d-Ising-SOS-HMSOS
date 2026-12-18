-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityInitialForcingComparison
public import TiltedIsing.Impl.RG.DensitySelectedInitialColumnBound

/-! # Selected reference initial forcing and signed birth comparison -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Finset Metric
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Reference.GMT17Printed

/-- On the selected chart a common cap and coupling disc supply the reference
memory limits and the separate UV price. The physical initial forcing and
the signed pure unit-column comparison are the remaining estimates. -/
theorem packet8_markedContraction_le_of_selectedFiniteBirthComparison
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Proposition10Input) :
    ∃ cap > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
      ∃ r > 0, ∃ B > 0, ∀ i (g : ℝ), |g| < r →
        ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
          (S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) X)
          (Γ : ℕ → Fin 2 → Fin 2 → ℂ) (state₀ : X) (j : ℕ) (ω : Fin 2)
          {A M G K d : ℝ},
          0 ≤ A → 0 ≤ M → 0 ≤ G → 0 ≤ d →
          let D := packet7C3SelectedChart P i
          let w := packet7C3Chirality (referenceLatticeOrientedFlavor D ω)
          let unit (a : Fin 2 × Fin 2) (u v : Fin 2) : ℂ := if (u, v) = a then 1 else 0
          let path := ∑ l ∈ range (j + 1), decay (1 / 4) ^ (j-l) * decay (1 / 8) ^ l
          ‖S.forcing state₀ j ω ω‖ ≤ A * d * decay (3 / 4) ^ j →
          ‖Γ 0 ω ω‖ ≤ M → |g| ≤ G * d →
          (∀ t ≤ j, ∀ a : Fin 2 × Fin 2, ∀ᶠ L : ℝ in atTop,
            ‖S.memory j t (unit a) ω ω -
              (if a = (ω, ω) then nativeBirthColumn D g w L j t else 0)‖ ≤
              K * d * path * decay (1 / 4) ^ (j-t)) →
          ‖S.forcing state₀ j ω ω +
              (∑ t ∈ range (j+1), ∑ a : Fin 2 × Fin 2,
                S.memory j t (unit a) ω ω * Γ t a.1 a.2) -
              ∑ t ∈ range (j+1), packet8ReferenceMemory D g ω j t * Γ t ω ω‖ ≤
            (A + B * G * M) * d * decay (1 / 4) ^ j + K * d * path *
              ∑ t ∈ range (j+1), decay (1 / 4) ^ (j-t) * ∑ a : Fin 2 × Fin 2, ‖Γ t a.1 a.2‖ := by
  obtain ⟨capMem, hcapMem, hMemory⟩ :=
    packet8_referenceMemory_tendsto_of_proposition10 support hsupport hPrinted
  obtain ⟨capUV, hcapUV, hUV⟩ :=
    selectedNativeInitialColumn_path_le_of_proposition10 support hsupport hPrinted
  refine ⟨min capMem capUV, lt_min hcapMem hcapUV, ?_⟩
  intro W b s P hcap
  obtain ⟨rMem, hrMem, hMem⟩ := hMemory P (hcap.trans (min_le_left ..))
  obtain ⟨rUV, B, hrUV, hB, hInitial⟩ := hUV P (hcap.trans (min_le_right ..))
  refine ⟨min rMem rUV, lt_min hrMem hrUV, B, hB, ?_⟩
  intro i g hg X _ _ S Γ state₀ j ω A M G K d hA hM hG hd D w unit path
    hForcing hSource hCoupling hBirth
  have hgUV : (g : ℂ) ∈ ball 0 rUV := by
    simpa [mem_ball_zero_iff] using hg.trans_le (min_le_right rMem rUV)
  have hUVPrice : ∀ᶠ L : ℝ in atTop,
      ‖nativeInitialColumn D g w L j‖ ≤ B * |g| * decay (3 / 4) ^ j := by
    simpa using hInitial i w g hgUV j
  exact packet8_markedContraction_le_of_finitePureBirthComparison D g S Γ state₀ j ω
    (A + B * G * M) K d
    (hMem i g (hg.trans_le (min_le_left rMem rUV)) ω j)
    (packet8_initialForcingComparison_of_bounds D g ω j (S.forcing state₀ j ω ω) (Γ 0 ω ω)
      hA hB.le hM hG hd hForcing hSource hCoupling hUVPrice)
    hBirth

end TiltedIsing.Impl.RG.Weak51
