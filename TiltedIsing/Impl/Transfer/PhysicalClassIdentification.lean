-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.RootingClasses
public import TiltedIsing.Impl.Tetris.SortingPeriodic
public import TiltedIsing.Impl.Tetris.DotArrow

/-!
# Physical periodic HMSOS class identification

The physical height class, occupied-cube realization, and common translations are those of
§6.2.3 [`sec:hmsos-rooting`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Tetris

/-- Translate an occupied-cube configuration by the source action `τ_v`
(§6.2.3 [`sec:hmsos-rooting`]). -/
def physicalHmsosCubeTranslate (v : ℤ × ℤ × ℤ) (σ : Cube → Bool) : Cube → Bool :=
  fun c => σ (c - v)

/-- A graph configuration from the physical periodic HMSOS class has ends along the first
coordinate, since its first winding is positive (§6.2.3 [`sec:hmsos-rooting`]). -/
private theorem physicalHmsos_graph_hasFiberEnds₀ (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂) :
    HasFiberEnds 0 (occupiedCubeConfiguration H) := by
  intro c
  rcases c with ⟨x₀, y, z⟩
  let N : ℤ := (n : ℕ)
  let T : ℤ := (Θ₁ : ℕ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast n.property
  have hT : 0 < T := by dsimp [T]; exact_mod_cast Θ₁.property
  have hstep (x : ℤ) : H (x + N, y) = H (x, y) - T := by
    simpa [N, T] using (hH (x, y)).1
  have hmul (x k : ℤ) : H (x + k * N, y) = H (x, y) - k * T := by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
        have hs := hstep (x + k * N)
        have hi : x + (k + 1) * N = x + k * N + N := by ring
        rw [hi, hs, ih]
        ring
    | pred k ih =>
        have hs := hstep (x + (-(k : ℤ) - 1) * N)
        have hi : x + (-(k : ℤ) - 1) * N + N = x + (-(k : ℤ)) * N := by ring
        calc
          H (x + (-(k : ℤ) - 1) * N, y) =
              H (x + (-(k : ℤ) - 1) * N + N, y) + T := by
            rw [hs]
            ring
          _ = H (x + (-(k : ℤ)) * N, y) + T := by rw [hi]
          _ = H (x, y) - (-(k : ℤ)) * T + T := by rw [ih]
          _ = H (x, y) - (-(k : ℤ) - 1) * T := by ring
  let S : Finset ℤ := Finset.Ico 0 N
  let B : ℤ := ∑ r ∈ S, |H (r, y)|
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hK : 0 ≤ B + |z| + 1 := by positivity
  have hres (r : ℤ) (hr : r ∈ S) : |H (r, y)| ≤ B := by
    dsimp [B]
    exact Finset.single_le_sum (s := S) (f := fun q : ℤ => |H (q, y)|)
      (fun q hq => abs_nonneg _) hr
  let K : ℤ := B + |z| + 1
  have hK' : 0 ≤ K := by dsimp [K]; exact hK
  have hresBounds (r : ℤ) (hr : r ∈ S) : -B ≤ H (r, y) ∧ H (r, y) ≤ B := by
    have hb := hres r hr
    rw [abs_le] at hb
    exact hb
  refine ⟨?_, ?_⟩
  · refine ⟨-((K + 1) * N), ?_⟩
    intro x hx
    let q := x / N
    let r := x % N
    have hr : r ∈ S := by
      dsimp [S, r]
      rw [Finset.mem_Ico]
      exact ⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩
    have hxrepr : x = r + q * N := by
      dsimp [r, q]
      simpa [Int.mul_comm] using (Int.emod_add_mul_ediv x N).symm
    have hq : q ≤ -(K + 1) := by
      by_contra hnot
      have hq' : -(K + 1) + 1 ≤ q := by omega
      have hmul' := mul_le_mul_of_nonneg_right hq' (le_of_lt hN)
      have hx' : x < -((K + 1) * N) := hx
      rw [hxrepr] at hx'
      have hr0 : 0 ≤ r := (Finset.mem_Ico.mp hr).1
      nlinarith [hN]
    have hval := hmul r q
    rw [← hxrepr] at hval
    have hqt : q * T ≤ -(K + 1) := by
      have hmul' := mul_le_mul_of_nonneg_right hq (le_of_lt hT)
      nlinarith
    have hlow := (hresBounds r hr).1
    have hocc : z < H (x, y) := by
      rw [hval]
      have hKdef : K = B + |z| + 1 := rfl
      nlinarith [hKdef, le_abs_self z]
    change decide (z < H (x, y)) = true
    exact decide_eq_true hocc
  · refine ⟨(K + 1) * N, ?_⟩
    intro x hx
    let q := x / N
    let r := x % N
    have hr : r ∈ S := by
      dsimp [S, r]
      rw [Finset.mem_Ico]
      exact ⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩
    have hxrepr : x = r + q * N := by
      dsimp [r, q]
      simpa [Int.mul_comm] using (Int.emod_add_mul_ediv x N).symm
    have hq : K + 1 ≤ q := by
      by_contra hnot
      have hq' : q ≤ K := by omega
      have hmul' := mul_le_mul_of_nonneg_right hq' (le_of_lt hN)
      have hrN : r < N := (Finset.mem_Ico.mp hr).2
      have hx' : (K + 1) * N ≤ x := hx
      rw [hxrepr] at hx'
      nlinarith
    have hval := hmul r q
    rw [← hxrepr] at hval
    have hqt : K + 1 ≤ q * T := by
      have hmul' := mul_le_mul_of_nonneg_right hq (le_of_lt hT)
      nlinarith
    have hhigh := (hresBounds r hr).2
    have hvac : H (x, y) ≤ z := by
      rw [hval]
      have hKdef : K = B + |z| + 1 := rfl
      nlinarith [hKdef, neg_abs_le z]
    change decide (z < H (x, y)) = false
    exact decide_eq_false_iff_not.mpr (not_lt.mpr hvac)

private theorem physicalHmsosTranslate_graph (v : ℤ × ℤ × ℤ) (H : ℤ × ℤ → ℤ) :
    occupiedCubeConfiguration (physicalHmsosTranslate v H) =
      physicalHmsosCubeTranslate v (occupiedCubeConfiguration H) := by
  rcases v with ⟨vx, ⟨vy, vz⟩⟩
  funext c
  rcases c with ⟨x, ⟨y, z⟩⟩
  apply Bool.decide_congr
  change z < H (x - vx, y - vy) + vz ↔ z - vz < H (x - vx, y - vy)
  omega

/-- The physical periodic HMSOS heights are exactly the graph configurations of the frozen HMSOS
setting. The physical excess energy and first Tetris map commute with the source translations
`τ_v` (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsos_class_identification (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) :
    (H ∈ physicalHmsosHeights n Θ₁ Θ₂ ↔
      occupiedCubeConfiguration H ∈ physicalHmsosConfigurations n Θ₁ Θ₂) ∧
      (∀ v : ℤ × ℤ × ℤ, H ∈ physicalHmsosHeights n Θ₁ Θ₂ →
        physicalHmsosExcessEnergy n Θ₁ Θ₂ (physicalHmsosTranslate v H) =
          physicalHmsosExcessEnergy n Θ₁ Θ₂ H ∧
        tetris 0 (occupiedCubeConfiguration (physicalHmsosTranslate v H)) =
          physicalHmsosCubeTranslate v (tetris 0 (occupiedCubeConfiguration H))) := by
  refine ⟨physical_hmsos_occupied_configuration n Θ₁ Θ₂ H, ?_⟩
  intro v hH
  refine ⟨?_, ?_⟩
  · have hclass : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂ := by
      rw [physicalHmsosRootingClass_eq_periods]
      exact hH
    exact physicalHmsosExcessEnergy_translate n Θ₁ Θ₂ H hclass v
  · have hends := physicalHmsos_graph_hasFiberEnds₀ n Θ₁ Θ₂ H hH
    rw [physicalHmsosTranslate_graph]
    funext c
    change tetris 0 (fun x : Cube => occupiedCubeConfiguration H (x + (-v))) c =
      tetris 0 (occupiedCubeConfiguration H) (c + (-v))
    exact tetris_translate 0 (occupiedCubeConfiguration H) hends (-v) c

end TiltedIsing.Impl.Transfer

end
