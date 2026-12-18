-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.JointCutoffNormalization
public import TiltedIsing.Impl.Ising.FiniteRootedPartitionBound
public import TiltedIsing.Impl.Lozenge.TorusBounds
public import TiltedIsing.Frozen.Defs.IsAdmissibleWinding
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The relative Ising partition estimate, the proof of Proposition 6.26 [`prop:ising-joint-cutoff`] -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open Filter Topology

/-- The unnormalized area moment used in the relative error summation. -/
def isingRootedUnperturbedAreaWeight (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : ℝ :=
  (TiltedIsing.isingEnergy n I.1.1 + 1) * isingRootedUnperturbedWeight β I

/-- The total unnormalized weight error divided by the infinite-height
partition function, the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]. -/
def isingJointCutoffRelativeError (β : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+) : ℝ :=
  (∑' I, |isingJointCutoffWeights β (fun m => (Θ m).1) (fun m => (Θ m).2) n I -
    isingJointInfiniteWeights β (fun m => (Θ m).1) (fun m => (Θ m).2) n I|) /
    ∑' I, isingJointInfiniteWeights β (fun m => (Θ m).1) (fun m => (Θ m).2) n I

/-- The relative partition estimate of Proposition 6.26 [`prop:ising-joint-cutoff`]#normalization,
the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]. K fixes the compact positive slope range. C and β₀
are uniform on K, and δ tends to zero as β tends to infinity. The sums
are finite and the infinite-height partition is positive. Along each
admissible winding sequence the error is bounded by
C(N₀+1) exp(δ(β)N₀)/Mₙ and tends to zero. -/
def IsingJointCutoffNormalizationStatement : Prop :=
  ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧
      ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧
        ∀ β : ℝ, β₀ ≤ β →
          ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
            ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
              (∀ n, Summable (isingJointCutoffWeights β (fun m => (Θ m).1)
                  (fun m => (Θ m).2) n)) ∧
              (∀ n, Summable (isingJointInfiniteWeights β (fun m => (Θ m).1)
                  (fun m => (Θ m).2) n)) ∧
              (∀ n, 0 < ∑' I, isingJointInfiniteWeights β (fun m => (Θ m).1)
                  (fun m => (Θ m).2) n I) ∧
              (∀ᶠ n in atTop,
                isingJointCutoffRelativeError β Θ n ≤
                  (C * (torusArea n (Θ n).1 (Θ n).2 + 1) /
                    (isingJointCutoffHeight n : ℕ)) *
                    Real.exp (δ β * torusArea n (Θ n).1 (Θ n).2)) ∧
              Tendsto (isingJointCutoffRelativeError β Θ) atTop (𝓝 0)

/-- The summation in the proof of Proposition 6.26 [`prop:ising-joint-cutoff`] from the displayed area and
partition bounds. The same ground-state count occurs in both
partition bounds and cancels in the relative error. -/
theorem isingJointCutoffRelativeError_le_of_partition_bounds
    (β Cw Ca εI ε G : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+)
    (hCw : 0 ≤ Cw) (hCa : 0 ≤ Ca)
    (hArea : Summable (fun I : PhysicalInterfaceRoot n (Θ n).1 (Θ n).2 =>
      isingRootedUnperturbedAreaWeight β I))
    (hMoment : (∑' I : PhysicalInterfaceRoot n (Θ n).1 (Θ n).2,
      isingRootedUnperturbedAreaWeight β I) ≤
      Ca * (torusArea n (Θ n).1 (Θ n).2 + 1) *
        ∑' I : PhysicalInterfaceRoot n (Θ n).1 (Θ n).2, isingRootedUnperturbedWeight β I)
    (hUpper : (∑' I : PhysicalInterfaceRoot n (Θ n).1 (Θ n).2,
      isingRootedUnperturbedWeight β I) ≤ G * Real.exp (εI * torusArea n (Θ n).1 (Θ n).2))
    (hLower : G * Real.exp (-ε * torusArea n (Θ n).1 (Θ n).2) ≤
      ∑' I : PhysicalInterfaceRoot n (Θ n).1 (Θ n).2, isingRootedInfiniteHeightWeight β I)
    (hZ : 0 < ∑' I : PhysicalInterfaceRoot n (Θ n).1 (Θ n).2,
      isingRootedInfiniteHeightWeight β I)
    (hWeight : ∀ I : PhysicalInterfaceRoot n (Θ n).1 (Θ n).2,
      |isingRootedOneSheetCutoffWeight β n (Θ n).1 (Θ n).2 (isingJointCutoffHeight n) I -
          isingRootedInfiniteHeightWeight β I| ≤
        (Cw / (isingJointCutoffHeight n : ℕ)) * isingRootedUnperturbedAreaWeight β I) :
    isingJointCutoffRelativeError β Θ n ≤
      (Cw * Ca * (torusArea n (Θ n).1 (Θ n).2 + 1) / (isingJointCutoffHeight n : ℕ)) *
        Real.exp ((εI + ε) * torusArea n (Θ n).1 (Θ n).2) := by
  let A : ℝ := torusArea n (Θ n).1 (Θ n).2
  let M : ℝ := (isingJointCutoffHeight n : ℕ)
  let Z := ∑' I : PhysicalInterfaceRoot n (Θ n).1 (Θ n).2, isingRootedInfiniteHeightWeight β I
  let Z₀ := ∑' I : PhysicalInterfaceRoot n (Θ n).1 (Θ n).2, isingRootedUnperturbedWeight β I
  have hexp : Z₀ ≤ Real.exp ((εI + ε) * A) * Z := by
    calc
      Z₀ ≤ G * Real.exp (εI * A) := hUpper
      _ = Real.exp ((εI + ε) * A) * (G * Real.exp (-ε * A)) := by
        rw [← mul_assoc, mul_comm (Real.exp ((εI + ε) * A)) G, mul_assoc,
          ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp ((εI + ε) * A) * Z :=
        mul_le_mul_of_nonneg_left hLower (Real.exp_pos _).le
  have hsum := hArea.mul_left (Cw / M)
  have herr := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hWeight hsum
  have hscale : 0 ≤ Cw / M := div_nonneg hCw (by dsimp [M]; positivity)
  have hfactor : 0 ≤ Ca * (A + 1) := mul_nonneg hCa (by dsimp [A]; positivity)
  change (∑' I : PhysicalInterfaceRoot n (Θ n).1 (Θ n).2,
    |isingRootedOneSheetCutoffWeight β n (Θ n).1 (Θ n).2 (isingJointCutoffHeight n) I -
      isingRootedInfiniteHeightWeight β I|) / Z ≤
    Cw * Ca * (A + 1) / M * Real.exp ((εI + ε) * A)
  apply (div_le_iff₀ hZ).2
  calc
    _ ≤ ∑' I, (Cw / M) * isingRootedUnperturbedAreaWeight β I :=
      herr.tsum_le_tsum hWeight hsum
    _ = (Cw / M) * ∑' I, isingRootedUnperturbedAreaWeight β I := tsum_mul_left
    _ ≤ (Cw / M) * (Ca * (A + 1) * Z₀) := mul_le_mul_of_nonneg_left hMoment hscale
    _ ≤ (Cw / M) * (Ca * (A + 1) * (Real.exp ((εI + ε) * A) * Z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hfactor) hscale
    _ = _ := by ring

/-- At the source height cutoff, the relative bound tends to zero whenever
the area density is eventually bounded by κ and δκ ≤ 1/2. See the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]. -/
theorem isingJointCutoffRelativeError_tendsto_of_bound
    (β C δ κ : ℝ) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hκ : 0 ≤ κ)
    (hκδ : δ * κ ≤ 1 / 2) (Θ : ℕ+ → ℕ+ × ℕ+)
    (hArea : ∀ᶠ n : ℕ+ in atTop,
      (torusArea n (Θ n).1 (Θ n).2 : ℝ) ≤ κ * ((n : ℕ) : ℝ) ^ 2)
    (hBound : ∀ᶠ n : ℕ+ in atTop, isingJointCutoffRelativeError β Θ n ≤
      (C * (torusArea n (Θ n).1 (Θ n).2 + 1) / (isingJointCutoffHeight n : ℕ)) *
        Real.exp (δ * torusArea n (Θ n).1 (Θ n).2)) :
    Tendsto (isingJointCutoffRelativeError β Θ) atTop (𝓝 0) := by
  let Q (n : ℕ+) := ((n : ℕ) : ℝ) ^ 2
  have hQ : Tendsto Q atTop atTop := by
    exact (tendsto_pow_atTop (n := 2) (by decide)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_PNat_val_atTop_atTop)
  have hdecay : Tendsto (fun n => (Q n / 2) * Real.exp (-(Q n / 2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (hQ.atTop_div_const (by norm_num))
  refine squeeze_zero' (Eventually.of_forall (fun n => div_nonneg
    (tsum_nonneg (fun _ => abs_nonneg _)) (tsum_nonneg (fun _ => (Real.exp_pos _).le)))) ?_
    (by simpa using hdecay.const_mul (2 * C * (κ + 1)))
  filter_upwards [hArea, hBound] with n hA hb
  let A : ℝ := torusArea n (Θ n).1 (Θ n).2
  let M : ℝ := (isingJointCutoffHeight n : ℕ)
  have hn : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hQ1 : 1 ≤ Q n := by dsimp [Q]; nlinarith
  have hM : Real.exp (Q n) ≤ M := Nat.le_ceil _
  have hE : δ * A ≤ Q n / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hA hδ,
      mul_le_mul_of_nonneg_right hκδ (show 0 ≤ Q n from sq_nonneg _)]
  have hN : C * (A + 1) ≤ C * ((κ + 1) * Q n) := by
    exact mul_le_mul_of_nonneg_left (by linarith) hC
  apply hb.trans
  change C * (A + 1) / M * Real.exp (δ * A) ≤
    (2 * C * (κ + 1)) * (Q n / 2 * Real.exp (-(Q n / 2)))
  calc
    _ ≤ C * ((κ + 1) * Q n) / Real.exp (Q n) * Real.exp (Q n / 2) := by
      apply mul_le_mul
      · exact (div_le_div_of_nonneg_right hN ((Real.exp_pos _).le.trans hM)).trans
          (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hM)
      · exact Real.exp_le_exp.mpr hE
      · exact (Real.exp_pos _).le
      · positivity
    _ = _ := by
      rw [div_eq_mul_inv, ← Real.exp_neg]
      calc
        _ = C * ((κ + 1) * Q n) * (Real.exp (-Q n) * Real.exp (Q n / 2)) := by ring
        _ = _ := by
          rw [← Real.exp_add, show -Q n + Q n / 2 = -(Q n / 2) by ring]
          ring

/-- The exact relative estimate implies convergence of the normalized rooted
laws using the existing add-and-subtract lemma in the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]. -/
theorem isingJointCutoffTV_of_normalization
    (h : IsingJointCutoffNormalizationStatement)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
        ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
          Tendsto (isingJointCutoffTV β (fun m => (Θ m).1) (fun m => (Θ m).2))
            atTop (𝓝 0) := by
  obtain ⟨_, β₀, _, hβ₀, _, _, hdata⟩ := h K hK
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβ θ₁ θ₂ hθ Θ hΘ
  obtain ⟨hcutoff, hinfinite, hpos, _, hlim⟩ := hdata β hβ θ₁ θ₂ hθ Θ hΘ
  apply isingJointCutoffTV_tendsto_of_relativeError β _ _ _ hcutoff hinfinite hpos hlim
  exact Eventually.of_forall (fun n => (div_mul_cancel₀ _ (ne_of_gt (hpos n))).ge)

end TiltedIsing.Impl.Transfer
end
