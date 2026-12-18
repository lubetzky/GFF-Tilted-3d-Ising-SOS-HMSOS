-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceBoundedSourceActivity

/-! # Choosing the source price at a fixed field price -/

public section

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- A finite sum of bounded-order activities fits the connected reserve
by adjusting the source price at the existing field price. The
ordinary-sector bound supplies the strict reserve at source price zero. -/
theorem packet9RouteB_boundedActivity_of_degreeSums
    (M j : ℕ) (κ A t : ℝ) (ht : 0 ≤ t) (U : SelectedPlaneWords)
    (C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) (hSmall : t * C 0 < 1/2)
    (hDegree : ∀ m, m ≤ M →
      (∑' f, ∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
        boundedSourceInputActivity M κ A 1 j U ⟨f,m,z⟩) ≤ ENNReal.ofReal (C m)) :
    ∃ δ : ℝ, 0 < δ ∧
      let E := ∑' p, boundedSourceInputActivity M κ A δ j U p
      E < ⊤ ∧ ENNReal.ofReal t * E < (2 : ℝ≥0∞)⁻¹ := by
  let L (x : ℝ) := ∑ m ∈ Finset.range (M+1), x^m * C m
  have hL₀ : L 0 = C 0 := by
    unfold L
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm
      simp [zero_pow hm]
    · simp
  have hcont : Continuous (fun x => t * L x) := by
    unfold L
    fun_prop
  have hNear : ∀ᶠ x : ℝ in 𝓝[>] 0, t * L x < 1/2 :=
    ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa only [hL₀] using hSmall))
  have hPos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδSmall⟩ := (hPos.and hNear).exists
  let e := boundedSourceInputActivity M κ A δ j U
  let e₁ := boundedSourceInputActivity M κ A 1 j U
  have hScale f m (z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) :
      e ⟨f,m,z⟩ = ENNReal.ofReal (δ^m) * e₁ ⟨f,m,z⟩ := by
    unfold e e₁ boundedSourceInputActivity
    dsimp only
    split
    · rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hδ.le _), one_pow, mul_one]
      congr 2
      ring
    · simp
  have hSum : (∑' p, e p) ≤ ENNReal.ofReal (L δ) := by
    rw [ENNReal.tsum_sigma']
    simp_rw [ENNReal.tsum_sigma']
    rw [ENNReal.tsum_comm]
    rw [tsum_eq_sum (s := Finset.range (M+1)) (fun m hm => by
      have hm' : ¬m ≤ M := fun h => hm (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      simp [e, boundedSourceInputActivity, hm'])]
    rw [show ENNReal.ofReal (L δ) =
      ∑ m ∈ Finset.range (M+1), ENNReal.ofReal (δ^m * C m) from
      ENNReal.ofReal_sum_of_nonneg fun m _ => mul_nonneg (pow_nonneg hδ.le _) (hC m)]
    refine Finset.sum_le_sum fun m hm => ?_
    simp_rw [hScale, ENNReal.tsum_mul_left]
    rw [ENNReal.ofReal_mul (pow_nonneg hδ.le _)]
    exact mul_le_mul' le_rfl (hDegree m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))
  refine ⟨δ,hδ,hSum.trans_lt ENNReal.ofReal_lt_top, (mul_le_mul' le_rfl hSum).trans_lt ?_⟩
  rw [← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by simpa [one_div] using hδSmall)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
