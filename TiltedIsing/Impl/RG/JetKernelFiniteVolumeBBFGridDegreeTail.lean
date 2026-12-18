-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
import Mathlib.Tactic

/-! # Degree truncation in the finite shell chart

The winding estimates are for sums over all input degrees. The grid
logarithm uses a finite degree cap. In the weighted chart norm the
discarded terms are controlled by the occurrence reserve.
-/

public section
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem norm_degree_sum_sub_tsum_le
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {r m : ℕ}
    (F : (Fin r → ℕ) → E) (M : (Fin r → ℕ) → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hM : Summable M) (hm : ∀ f, 0 ≤ M f)
    (hF : ∀ f, ‖F f‖ ≤ q ^ (∑ i, (f i + 2)) * M f) :
    ‖(∑ f : Fin r → Fin m, F (fun i => (f i).val)) - ∑' f, F f‖ ≤
      q ^ (m + 2) * ∑' f, M f := by
  classical
  let e : (Fin r → Fin m) ↪ (Fin r → ℕ) :=
    ⟨fun f i => (f i).val, fun f f' h => funext fun k => Fin.ext (congrFun h k)⟩
  let S := Finset.univ.map e
  have hn : Summable (fun f => ‖F f‖) := hM.of_nonneg_of_le (fun _ => norm_nonneg _) fun f =>
    (hF f).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hq hq₁) (hm f))
  have hsum := hn.of_norm.sum_add_tsum_subtype_compl S
  change ‖(∑ f, F (e f)) - ∑' f, F f‖ ≤ _
  rw [← Finset.sum_map Finset.univ e F]
  change ‖(∑ f ∈ S, F f) - ∑' f, F f‖ ≤ _
  rw [← hsum, sub_add_cancel_left, norm_neg]
  have htail : Summable (fun f : {f // f ∉ S} => ‖F f.val‖) := hn.subtype _
  apply (norm_tsum_le_tsum_norm htail).trans
  have hdom (f : {f // f ∉ S}) : ‖F f.val‖ ≤ q ^ (m + 2) * M f.val := by
    have hex : ∃ i, m ≤ f.val i := by
      by_contra! h
      exact f.property (Finset.mem_map.mpr ⟨fun i => ⟨f.val i, h i⟩, Finset.mem_univ _, rfl⟩)
    obtain ⟨i, hi⟩ := hex
    have hdeg : m + 2 ≤ ∑ j, (f.val j + 2) :=
      (Nat.add_le_add_right hi 2).trans (Finset.single_le_sum (fun j _ => Nat.zero_le (f.val j + 2))
        (Finset.mem_univ i))
    exact (hF f.val).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hq₁ hdeg) (hm _))
  have hMtail : Summable (fun f : {f // f ∉ S} => M f.val) := hM.subtype _
  refine (htail.tsum_le_tsum hdom (hMtail.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (Summable.tsum_subtype_le M {f | f ∉ S} hm hM) (pow_nonneg hq _)

/-- At each order of the actual grid chart the omission of high input
degrees costs one occurrence reserve to the power of the Fourier
degree cap. The majorant uses the full positive sum at that order. -/
theorem finiteVolumeBBFGridOrderChart_sub_fullDegree_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (d r : ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (κ ρ s cΓ : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ) (u : FiniteVolumeJetChart Γ)
    (M : (Fin (r + 1) → ℕ) → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hM : Summable M) (hm : ∀ f, 0 ≤ M f) :
    let F (f : Fin (r + 1) → ℕ) :=
      finiteVolumeBBFColorChartSum Γ τ κ ρ s cΓ hρ hs ζ
        (finiteVolumeJetBBFUnitPairing Γ τ g s (cΓ * s)) f (fun _ => u)
    (∀ f, ‖F f‖ ≤ q ^ (∑ i, (f i + 2)) * M f) →
    ‖finiteVolumeBBFGridOrderChart Γ d τ g κ ρ s cΓ hρ hs ζ u (r + 1) -
      ∑' f, F f‖ ≤ q ^ (2 * d + 2) * ∑' f, M f := by
  intro F hF
  change ‖(∑ f : Fin (r + 1) → Fin (2 * d), F (fun i => (f i).val)) -
    ∑' f, F f‖ ≤ _
  exact norm_degree_sum_sub_tsum_le F M q hq hq₁ hM hm hF

/-- Summation over perturbative orders preserves the same degree reserve.
This controls the difference between the grid recursion step and the
complete degree sums used in the winding estimate. -/
theorem finiteVolumeBBFGridStep_sub_fullDegree_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (d : ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (κ ρ s cΓ : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ) (u : FiniteVolumeJetChart Γ)
    (M : (r : ℕ) → (Fin (r + 1) → ℕ) → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (hM : ∀ r, Summable (M r)) (hm : ∀ r f, 0 ≤ M r f)
    (hsum : Summable (fun r => ∑' f, M r f)) :
    let F (r : ℕ) (f : Fin (r + 1) → ℕ) :=
      finiteVolumeBBFColorChartSum Γ τ κ ρ s cΓ hρ hs ζ
        (finiteVolumeJetBBFUnitPairing Γ τ g s (cΓ * s)) f (fun _ => u)
    (∀ r f, ‖F r f‖ ≤ q ^ (∑ i, (f i + 2)) * M r f) →
    ‖(∑' r, finiteVolumeBBFGridOrderChart Γ d τ g κ ρ s cΓ hρ hs ζ u r) -
      ∑' r, ∑' f, F r f‖ ≤ q ^ (2 * d + 2) * ∑' r, ∑' f, M r f := by
  intro F hF
  let T := finiteVolumeBBFGridOrderChart Γ d τ g κ ρ s cΓ hρ hs ζ u
  let W r := ∑' f, F r f
  let b r := ∑' f, M r f
  have hdiff (r : ℕ) : ‖T (r + 1) - W r‖ ≤ q ^ (2 * d + 2) * b r :=
    finiteVolumeBBFGridOrderChart_sub_fullDegree_le Γ d r τ g κ ρ s cΓ hρ hs ζ u
      (M r) q hq hq₁ (hM r) (hm r) (hF r)
  have hW (r : ℕ) : ‖W r‖ ≤ b r := by
    have hpoint (f : Fin (r + 1) → ℕ) : ‖F r f‖ ≤ M r f :=
      (hF r f).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hq hq₁) (hm r f))
    have hn := (hM r).of_nonneg_of_le (fun f => norm_nonneg (F r f)) hpoint
    exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hpoint (hM r))
  have hWsum : Summable W :=
    (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hW).of_norm
  have hdsum : Summable (fun r => ‖T (r + 1) - W r‖) :=
    (hsum.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hdiff
  have hTsum : Summable (fun r => T (r + 1)) := by
    simpa only [sub_add_cancel] using hdsum.of_norm.add hWsum
  have hT₀ : T 0 = 0 := rfl
  have hT : (∑' r, T r) = ∑' r, T (r + 1) := by
    have he := ((summable_nat_add_iff 1).mp hTsum).sum_add_tsum_nat_add 1
    simpa only [Finset.sum_range_one, hT₀, zero_add] using he.symm
  change ‖(∑' r, T r) - ∑' r, W r‖ ≤ _
  rw [hT, ← hTsum.tsum_sub hWsum]
  exact (norm_tsum_le_tsum_norm hdsum).trans
    ((hdsum.tsum_le_tsum hdiff (hsum.mul_left _)).trans_eq tsum_mul_left)

end TiltedIsing.Impl.RG
