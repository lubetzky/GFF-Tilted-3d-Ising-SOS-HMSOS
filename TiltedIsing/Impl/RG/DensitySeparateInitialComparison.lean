-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityMarkedBirthColumns

/-! # Finite-volume comparison with the initial remainder priced separately -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Finset
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped Topology

/-- The initial forcing difference pays the quarter rate from the UV.
The two-depth estimate applies to columns born at local source insertions. -/
theorem packet8_markedContraction_le_of_finitePureBirthComparison
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (D : AdaptedInfraredCutoffData) (g : ℝ)
    (S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) X)
    (Γ : ℕ → Fin 2 → Fin 2 → ℂ) (state₀ : X) (j : ℕ) (ω : Fin 2)
    (A B d : ℝ) :
    let unit (b : Fin 2 × Fin 2) (u v : Fin 2) : ℂ := if (u, v) = b then 1 else 0
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D ω)
    let born (L : ℝ) (t : ℕ) := nativeBirthColumn D g w L j t
    let initial (L : ℝ) := nativeInitialColumn D g w L j
    let path := ∑ l ∈ range (j + 1), decay (1 / 4) ^ (j-l) * decay (1 / 8) ^ l
    (∀ t ≤ j, Tendsto (fun L => born L t + if t = 0 then initial L else 0)
      atTop (𝓝 (packet8ReferenceMemory D g ω j t))) →
    (∀ᶠ L : ℝ in atTop,
      ‖S.forcing state₀ j ω ω - initial L * Γ 0 ω ω‖ ≤ A * d * decay (1 / 4) ^ j) →
    (∀ t ≤ j, ∀ b : Fin 2 × Fin 2, ∀ᶠ L : ℝ in atTop,
      ‖S.memory j t (unit b) ω ω - (if b = (ω, ω) then born L t else 0)‖ ≤
        B * d * path * decay (1 / 4) ^ (j-t)) →
    ‖S.forcing state₀ j ω ω +
        (∑ t ∈ range (j+1), ∑ b : Fin 2 × Fin 2, S.memory j t (unit b) ω ω * Γ t b.1 b.2) -
        ∑ t ∈ range (j+1), packet8ReferenceMemory D g ω j t * Γ t ω ω‖ ≤
      A * d * decay (1 / 4) ^ j + B * d * path *
        ∑ t ∈ range (j+1), decay (1 / 4) ^ (j-t) * ∑ b : Fin 2 × Fin 2, ‖Γ t b.1 b.2‖ := by
  intro unit w born initial path hRef hInitial hBirth
  let lattice := ∑ t ∈ range (j+1), ∑ b : Fin 2 × Fin 2,
    S.memory j t (unit b) ω ω * Γ t b.1 b.2
  let ref L := ∑ t ∈ range (j+1), (born L t + if t = 0 then initial L else 0) * Γ t ω ω
  have hLimit := tendsto_finsetSum (range (j+1)) (fun t ht =>
    (hRef t (Nat.lt_succ_iff.mp (mem_range.mp ht))).mul_const (Γ t ω ω))
  refine le_of_tendsto ((tendsto_const_nhds (x := S.forcing state₀ j ω ω + lattice)).sub
    (show Tendsto ref atTop _ from hLimit)).norm ?_
  have hBirthAll : ∀ᶠ L : ℝ in atTop, ∀ t ∈ range (j + 1), ∀ b : Fin 2 × Fin 2,
      ‖S.memory j t (unit b) ω ω - (if b = (ω, ω) then born L t else 0)‖ ≤
        B * d * path * decay (1 / 4) ^ (j-t) := by
    apply (eventually_all_finset (range (j + 1))).mpr
    intro t ht
    exact eventually_all.mpr (hBirth t (Nat.lt_succ_iff.mp (mem_range.mp ht)))
  filter_upwards [hInitial, hBirthAll] with L hI hK
  have hRefSplit : ref L = (∑ t ∈ range (j+1), born L t * Γ t ω ω) + initial L * Γ 0 ω ω := by
    dsimp [ref]
    simp_rw [add_mul, ite_mul, zero_mul]
    rw [sum_add_distrib, sum_ite_eq']
    simp
  have hPick (t : ℕ) : (∑ b : Fin 2 × Fin 2,
      (if b = (ω, ω) then born L t else 0) * Γ t b.1 b.2) = born L t * Γ t ω ω := by
    simp [ite_mul, sum_ite_eq']
  change ‖S.forcing state₀ j ω ω + lattice - ref L‖ ≤ _
  have hSplit : S.forcing state₀ j ω ω + lattice - ref L =
      (S.forcing state₀ j ω ω - initial L * Γ 0 ω ω) +
        ∑ t ∈ range (j+1), ((∑ b : Fin 2 × Fin 2, S.memory j t (unit b) ω ω * Γ t b.1 b.2) -
          ∑ b : Fin 2 × Fin 2, (if b = (ω, ω) then born L t else 0) * Γ t b.1 b.2) := by
    rw [hRefSplit, sum_sub_distrib]
    simp_rw [hPick]
    dsimp only [lattice]
    abel
  rw [hSplit]
  refine (norm_add_le _ _).trans (add_le_add hI ?_)
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  rw [← sum_sub_distrib, ← mul_assoc, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hK t ht b) (norm_nonneg _)

end TiltedIsing.Impl.RG.Weak51
