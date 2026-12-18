-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.JointCutoffWeightError
public import TiltedIsing.Impl.Ising.MultipleSurfacesCutoffTV
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Normalizing rooted cutoff weights

This file isolates the add-and-subtract step in the proof of Proposition 6.26 [`prop:ising-joint-cutoff`].
The physical-interface moment, partition-identity, and positive-budget inputs that produce the
relative unnormalized error are taken as hypotheses, so this is a conditional helper,
not the source node `prop:ising-joint-cutoff#normalization`.
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Transfer
open Filter

/-- The source cutoff `ceil(exp(n^2))`, carried as a positive natural (Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
def isingJointCutoffHeight (n : ℕ+) : ℕ+ :=
  ⟨multipleSurfacesCutoff n, by
    dsimp [multipleSurfacesCutoff]
    exact Nat.ceil_pos.mpr (Real.exp_pos _)⟩

/-- Finite-band one-sheet weights on the physical rooted-interface carrier at the source cutoff.
See the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]. -/
@[expose] def isingJointCutoffWeights (β : ℝ) (Θ₁ Θ₂ : ℕ+ → ℕ+)
    (n : ℕ+) : PhysicalInterfaceRoot n (Θ₁ n) (Θ₂ n) → ℝ :=
  fun I => isingRootedOneSheetCutoffWeight β n (Θ₁ n) (Θ₂ n)
    (isingJointCutoffHeight n) I

/-- Infinite-height one-sheet weights on the same physical rooted-interface carrier.
See the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]. -/
@[expose] def isingJointInfiniteWeights (β : ℝ) (Θ₁ Θ₂ : ℕ+ → ℕ+)
    (n : ℕ+) : PhysicalInterfaceRoot n (Θ₁ n) (Θ₂ n) → ℝ :=
  fun I => isingRootedInfiniteHeightWeight β I

private theorem isingRootedOneSheetCutoffWeight_nonneg (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (N : ℕ+) (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    0 ≤ isingRootedOneSheetCutoffWeight β n Θ₁ Θ₂ N I := by
  classical
  unfold isingRootedOneSheetCutoffWeight
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro k hk
    have hXi := oneSheetErasurePartitionFunction_pos β n Θ₁ Θ₂ (N : ℕ)
      (physicalBandErasureInterface (physicalInterfaceBandOfShift I k))
    have hZ := closedContourPartitionFunction_pos β n Θ₁ Θ₂ (N : ℕ)
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg hXi.le hZ.le)
  · positivity

/-- The normalized finite-band mass, when its normalizing sum is positive. -/
@[expose] def isingJointCutoffMass (β : ℝ) (Θ₁ Θ₂ : ℕ+ → ℕ+)
    (n : ℕ+) (I : PhysicalInterfaceRoot n (Θ₁ n) (Θ₂ n)) : ℝ :=
  isingJointCutoffWeights β Θ₁ Θ₂ n I /
    (∑' J, isingJointCutoffWeights β Θ₁ Θ₂ n J)

/-- The normalized infinite-height mass, when its normalizing sum is positive. -/
@[expose] def isingJointInfiniteMass (β : ℝ) (Θ₁ Θ₂ : ℕ+ → ℕ+)
    (n : ℕ+) (I : PhysicalInterfaceRoot n (Θ₁ n) (Θ₂ n)) : ℝ :=
  isingJointInfiniteWeights β Θ₁ Θ₂ n I /
    (∑' J, isingJointInfiniteWeights β Θ₁ Θ₂ n J)

/-- Total variation in the rooted interface carrier, represented by half the `ℓ¹` distance. -/
@[expose] def isingJointCutoffTV (β : ℝ) (Θ₁ Θ₂ : ℕ+ → ℕ+)
    (n : ℕ+) : ℝ :=
  (1 / 2 : ℝ) * ∑' I : PhysicalInterfaceRoot n (Θ₁ n) (Θ₂ n),
    |isingJointCutoffMass β Θ₁ Θ₂ n I - isingJointInfiniteMass β Θ₁ Θ₂ n I|

/-- **Conditional statement — normalization algebra** (source step
`prop:ising-joint-cutoff#normalization`, the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]).

Verbatim Lean statement:

```lean
theorem isingJointCutoffTV_tendsto_of_relativeError
    (β : ℝ) (Θ₁ Θ₂ : ℕ+ → ℕ+) (η : ℕ+ → ℝ)
    (hcutoff : ∀ n, Summable (isingJointCutoffWeights β Θ₁ Θ₂ n))
    (hinfinite : ∀ n, Summable (isingJointInfiniteWeights β Θ₁ Θ₂ n))
    (hinfinite_pos : ∀ n,
      0 < ∑' I, isingJointInfiniteWeights β Θ₁ Θ₂ n I)
    (hη_tendsto : Tendsto η atTop (nhds 0))
    (hrelative : ∀ᶠ n in atTop,
      ∑' I, |isingJointCutoffWeights β Θ₁ Θ₂ n I -
        isingJointInfiniteWeights β Θ₁ Θ₂ n I| ≤
        η n * (∑' I, isingJointInfiniteWeights β Θ₁ Θ₂ n I)) :
    Tendsto (isingJointCutoffTV β Θ₁ Θ₂) atTop (nhds 0)
```

Source correspondence:
* `w_M` and `w`: `isingJointCutoffWeights` and `isingJointInfiniteWeights`.
* The relative total unnormalized error `η_n`: `hrelative`.
* Its convergence to zero: `hη_tendsto`.
* The finite and infinite partition sums needed for normalization: `hcutoff` and `hinfinite`;
  positivity of the limiting partition sum is `hinfinite_pos`.
* The normalized laws and their total-variation distance: `isingJointCutoffMass`,
  `isingJointInfiniteMass`, and `isingJointCutoffTV`.

This helper formalizes only the last normalization step. Its relative-error input remains
conditional on the physical-interface energy-moment, partition-identity, and positive-budget
steps, as the graph records. -/
theorem isingJointCutoffTV_tendsto_of_relativeError
    (β : ℝ) (Θ₁ Θ₂ : ℕ+ → ℕ+) (η : ℕ+ → ℝ)
    (hcutoff : ∀ n, Summable (isingJointCutoffWeights β Θ₁ Θ₂ n))
    (hinfinite : ∀ n, Summable (isingJointInfiniteWeights β Θ₁ Θ₂ n))
    (hinfinite_pos : ∀ n,
      0 < ∑' I, isingJointInfiniteWeights β Θ₁ Θ₂ n I)
    (hη_tendsto : Tendsto η atTop (nhds 0))
    (hrelative : ∀ᶠ n in atTop,
      ∑' I, |isingJointCutoffWeights β Θ₁ Θ₂ n I -
        isingJointInfiniteWeights β Θ₁ Θ₂ n I| ≤
        η n * (∑' I, isingJointInfiniteWeights β Θ₁ Θ₂ n I)) :
    Tendsto (isingJointCutoffTV β Θ₁ Θ₂) atTop (nhds 0) := by
  have hsmall : ∀ᶠ n : ℕ+ in atTop, η n < 1 := by
    have h := hη_tendsto.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    exact h
  have hbound : ∀ᶠ n : ℕ+ in atTop,
      0 ≤ isingJointCutoffTV β Θ₁ Θ₂ n ∧
        isingJointCutoffTV β Θ₁ Θ₂ n ≤ η n := by
    filter_upwards [hsmall, hrelative] with n hη hrel
    let f := isingJointCutoffWeights β Θ₁ Θ₂ n
    let g := isingJointInfiniteWeights β Θ₁ Θ₂ n
    let S := ∑' I, f I
    let T := ∑' I, g I
    let D := ∑' I, |f I - g I|
    have hf_nonneg : ∀ I, 0 ≤ f I := by
      intro I
      simpa [f, isingJointCutoffWeights] using
        isingRootedOneSheetCutoffWeight_nonneg β n (Θ₁ n) (Θ₂ n)
          (isingJointCutoffHeight n) I
    have hg_nonneg : ∀ I, 0 ≤ g I := by
      intro I
      dsimp [g, isingJointInfiniteWeights, isingRootedInfiniteHeightWeight,
        physicalRootClusterPotential]
      positivity
    have hSsum : Summable f := by simpa [f] using hcutoff n
    have hTsum : Summable g := by simpa [g] using hinfinite n
    have hTpos : 0 < T := by simpa [T, g] using hinfinite_pos n
    have hDsum : Summable (fun I => |f I - g I|) := by
      have h := (hSsum.sub hTsum).norm
      simpa [Real.norm_eq_abs] using h
    have hD_nonneg : 0 ≤ D := by
      dsimp [D]
      exact tsum_nonneg (fun I => abs_nonneg (f I - g I))
    have hD : D ≤ η n * T := by simpa [D, T, f, g] using hrel
    have hSpos : 0 < S := by
      have hdiff : Summable (fun I => g I - f I) := hTsum.sub hSsum
      have hle : ∀ I, g I - f I ≤ |f I - g I| := by
        intro I
        rw [show g I - f I = -(f I - g I) by ring]
        exact neg_le_abs _
      have htsum : T - S ≤ D := by
        have hsum := hTsum.tsum_sub hSsum
        rw [← hsum]
        exact hdiff.tsum_le_tsum hle hDsum
      have hTlower : (1 - η n) * T ≤ S := by nlinarith
      have hmul : 0 < (1 - η n) * T := mul_pos (by linarith) hTpos
      dsimp [S, T]
      exact lt_of_lt_of_le hmul hTlower
    have hSminusT : S - T ≤ D := by
      have hdiff : Summable (fun I => f I - g I) := hSsum.sub hTsum
      have hle : ∀ I, f I - g I ≤ |f I - g I| := fun I => le_abs_self _
      have hsum := hSsum.tsum_sub hTsum
      rw [← hsum]
      exact hdiff.tsum_le_tsum hle hDsum
    have hTminusS : T - S ≤ D := by
      have hdiff : Summable (fun I => g I - f I) := hTsum.sub hSsum
      have hle : ∀ I, g I - f I ≤ |f I - g I| := by
        intro I
        rw [show g I - f I = -(f I - g I) by ring]
        exact neg_le_abs _
      have hsum := hTsum.tsum_sub hSsum
      rw [← hsum]
      exact hdiff.tsum_le_tsum hle hDsum
    have hSTabs : |S - T| ≤ D := abs_le.mpr ⟨by linarith, hSminusT⟩
    have hrelAbs : |S - T| ≤ η n * T := hSTabs.trans hD
    have hmajor : Summable (fun I =>
        |f I - g I| / T + f I * (|S - T| / (S * T))) := by
      exact (hDsum.div_const T).add
        (hSsum.mul_right (|S - T| / (S * T)))
    have hpoint : ∀ I,
        |f I / S - g I / T| ≤
          |f I - g I| / T + f I * (|S - T| / (S * T)) := by
      intro I
      have hiden : f I / S - g I / T =
          (f I - g I) / T + f I * (T - S) / (S * T) := by
        field_simp [ne_of_gt hSpos, ne_of_gt hTpos]
        ring
      have hsecond : |f I * (T - S) / (S * T)| =
          f I * (|S - T| / (S * T)) := by
        have hflip : |T - S| = |S - T| := by
          rw [show T - S = -(S - T) by ring, abs_neg]
        rw [abs_div, abs_mul, abs_of_nonneg (hf_nonneg I), hflip,
          abs_of_pos (mul_pos hSpos hTpos)]
        ring
      rw [hiden]
      calc
        _ ≤ |(f I - g I) / T| +
            |f I * (T - S) / (S * T)| := abs_add_le _ _
        _ = _ := by rw [abs_div, abs_of_pos hTpos, hsecond]
    have hNormalized : Summable (fun I => |f I / S - g I / T|) :=
      Summable.of_nonneg_of_le (fun I => abs_nonneg _)
        hpoint hmajor
    have hnormBound : (∑' I, |f I / S - g I / T|) ≤ 2 * η n := by
      calc
        _ ≤ ∑' I, (|f I - g I| / T +
            f I * (|S - T| / (S * T))) := hNormalized.tsum_le_tsum hpoint hmajor
        _ = D / T + S * (|S - T| / (S * T)) := by
          rw [(hDsum.div_const T).tsum_add
            (hSsum.mul_right (|S - T| / (S * T))), tsum_div_const, tsum_mul_right]
        _ = D / T + |S - T| / T := by
          congr 1
          field_simp [ne_of_gt hSpos, ne_of_gt hTpos]
        _ ≤ η n + η n := by
          have hDdiv : D / T ≤ η n := (div_le_iff₀ hTpos).2 hD
          have hSTdiv : |S - T| / T ≤ η n := (div_le_iff₀ hTpos).2 hrelAbs
          linarith
        _ = 2 * η n := by ring
    have hTVnonneg : 0 ≤ isingJointCutoffTV β Θ₁ Θ₂ n := by
      change 0 ≤ (1 / 2 : ℝ) * (∑' I, |f I / S - g I / T|)
      exact mul_nonneg (by norm_num) (tsum_nonneg fun I => abs_nonneg _)
    have hTVle : isingJointCutoffTV β Θ₁ Θ₂ n ≤ η n := by
      change (1 / 2 : ℝ) *
        (∑' I, |f I / S - g I / T|) ≤ η n
      calc
        _ ≤ (1 / 2 : ℝ) * (2 * η n) :=
          mul_le_mul_of_nonneg_left hnormBound (by norm_num)
        _ = η n := by ring
    exact ⟨hTVnonneg, hTVle⟩
  apply squeeze_zero' (by
    filter_upwards [hbound] with n hn
    exact hn.1) (by
    filter_upwards [hbound] with n hn
    exact hn.2) hη_tendsto

end TiltedIsing.Impl.Ising

end
