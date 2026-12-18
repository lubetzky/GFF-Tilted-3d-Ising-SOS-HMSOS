-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceSourcedOneStep
public import TiltedIsing.Impl.RG.InfraredTorusDistance
import TiltedIsing.Impl.RG.DiracParityShellMoments
import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights

/-! # Spatial price of the smooth receiving displacements -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

/-- Moving the emitted fields in the sourced chart costs one spatial
weight per receiving displacement. The source positions stay fixed. -/
theorem physicalT3_uvSourcedDiameterWeight_le_of_receivingDisplacements
    (Γ : AddSubgroup (ℤ × ℤ)) {m d : ℕ}
    (e : Fin m → (ℤ × ℤ) ⧸ Γ)
    (z x : Fin d → (ℤ × ℤ) ⧸ Γ)
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e (fun i => x i + z i)))) ≤
      Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e z))) *
        ∏ i, Real.exp ((κ * Real.sqrt s) * Real.sqrt (infraredTorusDistance Γ (x i))) := by
  letI := finiteVolumeJetPseudoMetric Γ
  let u := Sum.elim e z
  let v := Sum.elim e (fun i => x i + z i)
  let cost := Sum.elim (fun _ : Fin m => (0 : ℝ))
    (fun i => Real.sqrt (s * infraredTorusDistance Γ (x i)))
  have hcost (i : Fin m ⊕ Fin d) : 0 ≤ cost i := by
    cases i <;> simp [cost, Real.sqrt_nonneg]
  have hmove (i : Fin m ⊕ Fin d) :
      Real.sqrt (s * dist (v i) (u i)) ≤ cost i := by
    cases i with
    | inl i => simp [u, v, cost]
    | inr i =>
      change Real.sqrt (s * finiteVolumeJetDistance Γ (x i + z i - z i)) ≤ _
      rw [add_sub_cancel_right]
      obtain ⟨a, ha, hd⟩ := infraredTorusDistance_attained Γ (x i)
      apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left _ hs
      rw [hd, ← ha]
      exact (finiteVolumeJetDistance_le_lift Γ a).trans (diracLatticeNorm_le_momentumNorm a)
  have hdiam : Real.sqrt (s * quotientTupleDiameter Γ v) ≤
      Real.sqrt (s * quotientTupleDiameter Γ u) + ∑ i, cost i := by
    rw [quotientTupleDiameter_eq_diam Γ v, quotientTupleDiameter_eq_diam Γ u]
    let B := Real.sqrt (s * Metric.diam (Set.range u)) + ∑ i, cost i
    have hB : 0 ≤ B := add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun i _ => hcost i)
    have hp (i j : Fin m ⊕ Fin d) : Real.sqrt (s * dist (v i) (v j)) ≤ B := by
      by_cases hij : i = j
      · subst j
        simpa using hB
      have hd : dist (v i) (v j) ≤
          dist (v i) (u i) + dist (u i) (u j) + dist (v j) (u j) := by
        calc
          _ ≤ dist (v i) (u i) + dist (u i) (v j) := dist_triangle _ _ _
          _ ≤ _ := by
            rw [add_assoc, dist_comm (v j) (u j)]
            exact add_le_add le_rfl (dist_triangle (u i) (u j) (v j))
      have hu : dist (u i) (u j) ≤ Metric.diam (Set.range u) :=
        Metric.dist_le_diam_of_mem (Set.finite_range u).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩
      have hpair : cost i + cost j ≤ ∑ k, cost k := by
        rw [← Finset.sum_pair hij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hcost k)
      have ha : 0 ≤ s * dist (v i) (u i) := by positivity
      have hb : 0 ≤ s * dist (u i) (u j) := by positivity
      have hc : 0 ≤ s * dist (v j) (u j) := by positivity
      calc
        _ ≤ Real.sqrt (s * (dist (v i) (u i) + dist (u i) (u j) + dist (v j) (u j))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs)
        _ ≤ _ := by
          rw [mul_add, mul_add]
          have h₁ := real_sqrt_add_le_add_sqrt (add_nonneg ha hb) hc
          have h₂ := real_sqrt_add_le_add_sqrt ha hb
          have h₃ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu hs)
          dsimp only [B]
          linarith [hmove i, hmove j]
    rcases hs.eq_or_lt with rfl | hs
    · simp [cost]
    have hbound : Metric.diam (Set.range v) ≤ B^2 / s := by
      apply Metric.diam_le_of_forall_dist_le (div_nonneg (sq_nonneg _) hs.le)
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      apply (le_div_iff₀ hs).mpr
      rw [mul_comm]
      calc
        _ = Real.sqrt (s * dist (v i) (v j))^2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hp i j) 2
    exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbound hs.le)).trans_eq (by
      rw [mul_div_cancel₀ _ hs.ne', Real.sqrt_sq hB])
  have hsum : (∑ i, cost i) = ∑ i, Real.sqrt (s * infraredTorusDistance Γ (x i)) := by
    simp [cost, Fintype.sum_sum_type]
  rw [hsum] at hdiam
  calc
    _ ≤ Real.exp (κ * (Real.sqrt (s * quotientTupleDiameter Γ u) +
          ∑ i, Real.sqrt (s * infraredTorusDistance Γ (x i)))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdiam hκ)
    _ = _ := by
      rw [mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]
      simp only [u, Real.sqrt_mul hs, mul_assoc]

end TiltedIsing.Impl.RG.Packet3
