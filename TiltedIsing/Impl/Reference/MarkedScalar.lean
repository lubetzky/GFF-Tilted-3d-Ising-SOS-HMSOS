-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.HalfRate
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # A source mark on the dimension-zero scalar, the proof of Proposition 5.50 [`thm:sharp-source-flow`] -/

public section

open Finset Metric Set

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The half-rate factorization bounds the other source uniformly when
the equal-chirality multiplier has modulus at most one. -/
theorem ComplexHalfRateOn.density_le {ι : Type*} {q : ι → ℂ → ℕ → ℂ}
    {r C : ℝ} {rho : ι → ℂ → ℂ} (h : ComplexHalfRateOn q r C rho)
    (hC : 0 ≤ C) (i : ι) {g : ℂ} (hg : g ∈ ball (0 : ℂ) r) (j : ℕ) :
    ‖q i g j‖ ≤ (1 + C * ‖g‖)^2 * ‖rho i g‖^j := by
  obtain ⟨_, _, _, b, _, hb, e, he⟩ := (h i).2.2.2 g hg
  have hb' : ‖b‖ ≤ 1 + C * ‖g‖ := by
    calc
      ‖b‖ = ‖1 + (b - 1)‖ := by ring_nf
      _ ≤ 1 + ‖b - 1‖ := by simpa using norm_add_le (1 : ℂ) (b - 1)
      _ ≤ _ := by gcongr
  have he' : ‖1 + e j‖ ≤ 1 + C * ‖g‖ := by
    calc
      ‖1 + e j‖ ≤ 1 + ‖e j‖ := by simpa using norm_add_le (1 : ℂ) (e j)
      _ ≤ 1 + C * ‖g‖ * decay (1 / 2) ^ j := by gcongr; exact (he j).2
      _ ≤ _ := by
        exact add_le_add le_rfl (mul_le_of_le_one_right (mul_nonneg hC (norm_nonneg g))
          (pow_le_one₀ halfRate_pos.le halfRate_lt_one.le))
  rw [(he j).1, norm_mul, norm_mul, norm_pow]
  calc
    _ ≤ (1 + C * ‖g‖) * ‖rho i g‖ ^ j * (1 + C * ‖g‖) := by gcongr
    _ = _ := by ring

/-- Sum the signed scalar after marking exactly one label. The initial column
includes terms with the marked label in a joint initial source endpoint.
A local column has its marked coefficient factored out. Its bound retains
the path from that insertion, while its constant includes the other label. -/
theorem marked_scalar_le_of_signed_columns {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {q : ℕ → ℂ} {u : E} {K : ℕ → E} {j : ℕ} {B Q s : ℝ}
    (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hs : 0 ≤ s)
    (hq : ∀ t, ‖q t‖ ≤ Q * s ^ t)
    (hu : ‖u‖ ≤ B * decay (1 / 4) ^ j)
    (hK : ∀ t ≤ j, ‖K t‖ ≤ B * decay (1 / 4) ^ (j - t)) :
    ‖u + ∑ t ∈ range (j + 1), q t • K t‖ ≤
      (B * max 1 Q) * (decay (1 / 4) ^ j +
        ∑ t ∈ range (j + 1), decay (1 / 4) ^ (j - t) * s ^ t) := by
  refine (norm_add_le _ _).trans ?_
  rw [mul_add, mul_sum]
  apply add_le_add
  · exact hu.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hB (le_max_left 1 Q)) (pow_nonneg (decay_pos _).le j))
  · refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
    rw [norm_smul]
    calc
      _ ≤ (Q * s ^ t) * (B * decay (1 / 4) ^ (j - t)) :=
        mul_le_mul (hq t) (hK t (Nat.lt_succ_iff.mp (mem_range.mp ht))) (norm_nonneg _)
          (by positivity [decay_pos (1 / 4)])
      _ = (B * Q) * (decay (1 / 4) ^ (j - t) * s ^ t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right 1 Q) hB)
        (mul_nonneg (pow_nonneg (decay_pos _).le _) (pow_nonneg hs _))

/-- The initial path and the local insertion paths are summable in the receiving
shell when the density multiplier lies inside the unit circle. -/
theorem summable_marked_scalar_majorant {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) :
    Summable fun j : ℕ => decay (1 / 4) ^ j +
      ∑ t ∈ range (j + 1), decay (1 / 4) ^ (j - t) * s ^ t := by
  have ha := summable_geometric_of_lt_one (decay_pos (1 / 4)).le
    (decay_lt_one (by norm_num : (0 : ℝ) < 1 / 4))
  have hb := summable_geometric_of_lt_one hs hs₁
  have hp : Summable (fun x : ℕ × ℕ => s ^ x.1 * decay (1 / 4) ^ x.2) :=
    hb.mul_of_nonneg ha (fun j => pow_nonneg hs j) (fun j => pow_nonneg (decay_pos _).le j)
  have hc : Summable (fun j : ℕ =>
      ∑ t ∈ range (j + 1), s ^ t * decay (1 / 4) ^ (j - t)) :=
    summable_sum_mul_range_of_summable_mul (f := fun t => s ^ t)
      (g := fun k => decay (1 / 4) ^ k) hp
  have hc' : Summable (fun j : ℕ =>
      ∑ t ∈ range (j + 1), decay (1 / 4) ^ (j - t) * s ^ t) := by
    simpa only [mul_comm] using hc
  exact ha.add hc'

/-- The marked bound gives locally uniform convergence of the shell
multipliers, including at the origin. -/
theorem continuousOn_scalar_of_marked_majorant {X : Type*} [TopologicalSpace X]
    {U : Set X} {S : ℕ → X → ℂ} {B s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1)
    (hS : ∀ j, ContinuousOn (S j) U)
    (hmark : ∀ j p, p ∈ U → ‖S j p‖ ≤
      B * (decay (1 / 4) ^ j +
        ∑ t ∈ range (j + 1), decay (1 / 4) ^ (j - t) * s ^ t)) :
    ContinuousOn (fun p => ∑' j, S j p) U :=
  continuousOn_tsum hS ((summable_marked_scalar_majorant hs hs₁).mul_left B) hmark

end TiltedIsing.Impl.Reference.Packet7R1
