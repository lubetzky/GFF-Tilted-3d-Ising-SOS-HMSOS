-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFCanonicalChart
public import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import Mathlib.Tactic

/-! # Quotient input masses for the degree and color count -/

@[expose] public section
open Classical
open scoped ENNReal
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The degree mass uses the already weighted coordinates of the
quotient chart. -/
noncomputable def finiteVolumeJetChartDegreeMass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (u : FiniteVolumeJetChart Γ) (n : ℕ) : ℝ :=
  ∑ a : Fin (n + 2) → JetLeg, ∑ x : Fin (n + 1) → Q[Γ], ‖u ⟨n, a, x⟩‖

theorem finiteVolumeJetChartDegreeMass_nonneg
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (u : FiniteVolumeJetChart Γ) (n : ℕ) :
    0 ≤ finiteVolumeJetChartDegreeMass Γ u n := by
  unfold finiteVolumeJetChartDegreeMass
  positivity

/-- All degrees are absolutely summable and recover the full chart
norm. The equality is uniform in the size of the quotient. -/
theorem finiteVolumeJetChartDegreeMass_tsum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (u : FiniteVolumeJetChart Γ) :
    Summable (finiteVolumeJetChartDegreeMass Γ u) ∧
    (∑' n, finiteVolumeJetChartDegreeMass Γ u n) = ‖u‖ := by
  have hu : Summable (fun i : FiniteVolumeJetIndex Γ => ‖u i‖) := by
    simpa using (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).mp u.property
  have hsum (n : ℕ) :
      (∑' p : (Fin (n + 2) → JetLeg) × (Fin (n + 1) → Q[Γ]), ‖u ⟨n, p⟩‖) =
        finiteVolumeJetChartDegreeMass Γ u n := by
    rw [tsum_fintype, Fintype.sum_prod_type]
    rfl
  have hs := hu.sigma
  simp_rw [hsum] at hs
  refine ⟨hs, ?_⟩
  have hn : ‖u‖ = ∑' i : FiniteVolumeJetIndex Γ, ‖u i‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) u
  rw [hn, hu.tsum_sigma' (fun _ => Summable.of_finite)]
  exact (tsum_congr hsum).symm

/-- The degree mass in one disjoint complete-word color sector. -/
noncomputable def finiteVolumeJetChartColorMass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (u : FiniteVolumeJetChart Γ) (n : ℕ) (b : Fin (n + 2) → Bool) : ℝ :=
  ∑ a : Fin (n + 2) → JetLeg, ∑ x : Fin (n + 1) → Q[Γ],
    if jetKernelOneStepWordColorMask b a then ‖u ⟨n, a, x⟩‖ else 0

/-- Each original label word contributes to one color sector, so no
color multiplicity enters the quotient estimate. -/
theorem finiteVolumeJetChartColorMass_sum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (u : FiniteVolumeJetChart Γ) (n : ℕ) :
    (∑ b, finiteVolumeJetChartColorMass Γ u n b) = finiteVolumeJetChartDegreeMass Γ u n := by
  simp only [finiteVolumeJetChartColorMass, finiteVolumeJetChartDegreeMass,
    jetKernelOneStepWordColorMask_iff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp

/-- The joint color masses over any subset of valid color patterns
are bounded by the product of the original quotient degree masses. -/
theorem finiteVolumeJetChartColorMass_product_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r : ℕ}
    (d : Fin r → ℕ) (u : Fin r → FiniteVolumeJetChart Γ)
    (B : Finset ((i : Fin r) → Fin (d i + 2) → Bool)) :
    (∑ b ∈ B, ∏ i, finiteVolumeJetChartColorMass Γ (u i) (d i) (b i)) ≤
      ∏ i, finiteVolumeJetChartDegreeMass Γ (u i) (d i) := by
  let m (i : Fin r) (b : Fin (d i + 2) → Bool) :=
    finiteVolumeJetChartColorMass Γ (u i) (d i) b
  let T := (i : Fin r) → Fin (d i + 2) → Bool
  have hm (i : Fin r) (b : Fin (d i + 2) → Bool) : 0 ≤ m i b := by
    unfold m finiteVolumeJetChartColorMass
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      by split_ifs <;> positivity))
  change (∑ b ∈ B, ∏ i, m i (b i)) ≤ _
  calc
    _ ≤ ∑ b : T, ∏ i, m i (b i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun b _ _ => Finset.prod_nonneg (fun i _ => hm i (b i)))
    _ = ∏ i, ∑ b : Fin (d i + 2) → Bool, m i b := (Fintype.prod_sum m).symm
    _ = _ := Finset.prod_congr rfl (fun i _ => finiteVolumeJetChartColorMass_sum Γ (u i) (d i))

end TiltedIsing.Impl.RG
