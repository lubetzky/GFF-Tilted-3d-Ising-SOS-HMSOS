-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRootClusterChart
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedChartMass
import Mathlib.Tactic

/-! # Absolute summation in the common anchored norm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical ENNReal InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Sum the single-vertex output and the positive branching orders in
the anchored diameter norm at the next scale (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledRootClusterSeries_le_of_chart
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d m n : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (U : FiniteVolumeJetChart Γ) (mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hc : 0 < cGram) (hΛ : 0 ≤ Λ) (t : ℂ)
    (hreserve : ‖t / (Real.sqrt 2 : ℝ)‖ + 4 * (Real.sqrt cGram / ρ) ≤ 1)
    (anchor : Q[Γ])
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) :
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, (∑' x, ‖J (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) → (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    let c := witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ s U (d := d)
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j)
    let W (i : FiniteVolumeBBFSiteWordIndex Γ n) :=
      witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s / 2) anchor
        (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    let M := ∑ z : WitnessEndpointSampledWordColour d,
      witnessEndpointSampledRootClusterColourMass Γ mark κ ρ s anchor z
    let x := Λ * ‖U‖ / 2
    x < 1 →
    (∑' r : ℕ, ENNReal.ofReal (∑ i, W i *
      ‖witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r) c mark t i‖)) ≤
      ENNReal.ofReal ((4 * (‖t / (Real.sqrt 2 : ℝ)‖ + Real.sqrt cGram / ρ) ^ 2) * M + 2 * M * x / (1 - x)) ∧
    (∀ i : FiniteVolumeBBFSiteWordIndex Γ n, Summable (fun r : ℕ =>
      ‖witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r) c mark t i‖)) ∧
    ENNReal.ofReal (∑ i, W i *
      ‖∑' r : ℕ, witnessEndpointSampledRetainedCoefficients Γ C idx idx
        (r := r) c mark t i‖) ≤ ENNReal.ofReal ((4 * (‖t / (Real.sqrt 2 : ℝ)‖ + Real.sqrt cGram / ρ) ^ 2) * M + 2 * M * x / (1 - x)) := by
  intro J hline hJ hA hB c idx C W M x hx
  have hM : 0 ≤ M := by
    apply Finset.sum_nonneg
    intro z _
    unfold witnessEndpointSampledRootClusterColourMass
    exact Finset.sum_nonneg fun _ _ => mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.exp_pos _).le) (norm_nonneg _)
  have hx₀ : 0 ≤ x := by dsimp only [x]; positivity
  let F (r : ℕ) (i : FiniteVolumeBBFSiteWordIndex Γ n) :=
    witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r) c mark t i
  let S (r : ℕ) := ENNReal.ofReal (∑ i, W i * ‖F r i‖)
  have horder (r : ℕ) := witnessEndpoint_sampledRootClusterCountedMass_le_of_chart Γ
    (r := r) τ hτ g site U mark κ ρ s cGram Λ hκ hρ hs hc hΛ t hreserve anchor A B
    (n := n) hline hJ hA hB
  have hzero : S 0 ≤ ENNReal.ofReal ((4 * (‖t / (Real.sqrt 2 : ℝ)‖ + Real.sqrt cGram / ρ) ^ 2) * M) := by
    have h := horder 0
    simp only [witnessEndpointSampledOrderFactor, ite_true, Nat.zero_add, Nat.cast_one,
      one_mul, pow_zero, mul_one] at h
    exact h.trans_eq (by rw [← ENNReal.ofReal_mul (by positivity)])
  have htail : (∑' r : ℕ, S (r + 1)) ≤ ENNReal.ofReal (2 * M * x / (1 - x)) := by
    calc
      _ ≤ ∑' r : ℕ, ENNReal.ofReal (2 * M * x ^ (r + 1)) := by
        apply ENNReal.tsum_le_tsum
        intro r
        have h := horder (r + 1)
        simp only [witnessEndpointSampledOrderFactor, Nat.succ_ne_zero, ite_false] at h
        refine h.trans ?_
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (norm_nonneg U),
          ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        let k := r + 1
        have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
        have hk₀ : 0 < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk
        change (4 / (((k + 1 : ℕ) : ℝ) * (k : ℝ)) * Λ ^ k *
          (1 / 2 : ℝ) ^ (k + 1)) * (k + 1 : ℕ) * (M * ‖U‖ ^ k) ≤ 2 * M * x ^ k
        have heq : (4 / (((k + 1 : ℕ) : ℝ) * (k : ℝ)) * Λ ^ k *
          (1 / 2 : ℝ) ^ (k + 1)) * (k + 1 : ℕ) * (M * ‖U‖ ^ k) =
            2 * M * x ^ k / k := by
          rw [pow_succ (1 / 2 : ℝ)]
          dsimp only [x]
          rw [show Λ * ‖U‖ / 2 = Λ * ‖U‖ * (1 / 2) by ring, mul_pow, mul_pow]
          field_simp [hk₀.ne', show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity]
          ring
        rw [heq, div_le_iff₀ hk₀]
        exact le_mul_of_one_le_right (by positivity) hk
      _ = _ := by
        have hsum : Summable (fun r : ℕ => x ^ r) := summable_geometric_of_lt_one hx₀ hx
        have hsum' : Summable (fun r : ℕ => 2 * M * x ^ (r + 1)) := by
          simp only [pow_succ']
          exact (hsum.mul_left x).mul_left (2 * M)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum']
        apply congrArg ENNReal.ofReal
        simp only [pow_succ', ← mul_assoc, tsum_mul_left]
        rw [tsum_geometric_of_lt_one hx₀ hx, div_eq_mul_inv]
  have hseries : (∑' r : ℕ, S r) ≤ ENNReal.ofReal ((4 * (‖t / (Real.sqrt 2 : ℝ)‖ + Real.sqrt cGram / ρ) ^ 2) * M + 2 * M * x / (1 - x)) := by
    rw [tsum_eq_zero_add' ENNReal.summable,
      ENNReal.ofReal_add (by positivity : 0 ≤ (4 * (‖t / (Real.sqrt 2 : ℝ)‖ + Real.sqrt cGram / ρ) ^ 2) * M) (by positivity : 0 ≤ 2 * M * x / (1 - x))]
    exact add_le_add hzero htail
  have hW (i : FiniteVolumeBBFSiteWordIndex Γ n) : 0 < W i := by
    unfold W witnessEndpointSampledRetainedAnchorWeight
    refine mul_pos (mul_pos (inv_pos.mpr (pow_pos (half_pos hs) 2)) (Real.exp_pos _)) ?_
    rw [norm_mul, norm_prod]
    apply mul_pos
    · rw [norm_pow, Complex.norm_of_nonneg (by positivity : 0 ≤ ρ * Real.sqrt (s / 2))]
      exact pow_pos (mul_pos hρ (Real.sqrt_pos.mpr (half_pos hs))) _
    · exact Finset.prod_pos fun _ _ => by
        rw [norm_pow, Complex.norm_of_nonneg (half_pos hs).le]
        exact pow_pos (half_pos hs) _
  have hsum := weightedSampledCoefficient_tsum_le F W hW
    (ne_of_lt (lt_of_le_of_lt hseries ENNReal.ofReal_lt_top))
  exact ⟨hseries, hsum.1, hsum.2.trans hseries⟩

end TiltedIsing.Impl.Transfer
