-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledWordDisplacement
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCreationHistory
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledCreationScales
import Mathlib.Tactic

/-! # The full-word displacement mass summed over creation scales -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The joint internal and external displacement of
each marked word is paid for once, regardless of the subsequent field
selection. The actual marked prefix is decomposed into its signed
pairless carries. With the input prefix bound, the sum of the carried
word first moments decays as (2^{-3j/4}) in scalar units. -/
theorem witnessEndpoint_sampledWordCreationMass_le_of_prefixMass
    {D : AdaptedInfraredCutoffData} {κ₀ ρ₀ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀)
    (H lo : ℝ) (P : JetFlowConstants)
    (hbudget : LastModeSampledF54ShellBudget D O.normalizedShells
      (fun a => (O.referenceNormalization (a + 1) : ℂ) / (O.referenceNormalization a : ℂ)) H lo P)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {n : ℕ} (κ ρ q : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (hq : 0 ≤ q)
    (anchor : Q[Γ]) (marked : ℕ → FiniteVolumeBBFSiteWordIndex Γ n → ℂ) (j : ℕ) :
    let I := FiniteVolumeBBFSiteWordIndex Γ n
    let s := infraredScale D.shell
    let Z := O.referenceNormalization
    let t (a : ℕ) : ℂ := Real.sqrt (Z a / Z (a + 1))
    let row (i : I) := finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2
    let W (κ' : ℝ) k (i : I) :=
      witnessEndpointSampledRetainedAnchorWeight Γ κ' ρ (s k) anchor (i.1.val + 2) (row i)
    (∀ k ≤ j, (∑ i, W κ k i * ‖marked k i‖) ≤ q * (7 / 3 : ℝ) ^ k) →
    let r := (2 : ℝ) ^ (-(3 / 4 : ℝ))
    ∃ (born : ℕ → I → ℂ) (v : (k : Fin (j + 1)) → (i : I) → Fin (i.1.val + 2) → ℤ × ℤ)
      (d : Fin (j + 1) → I → ℝ),
      let carried (k : Fin (j + 1)) (i : I) :=
        (∏ a ∈ Finset.Ico k.val j, t a) ^ (i.1.val + 2) * born k.val i
      (∀ i, marked j i = ∑ k, carried k i) ∧
      (∀ k i u, (v k i u : Q[Γ]) = (row i u).2 - anchor) ∧
      (∀ k i u, ‖rgIntegerDisplacement (v k i u)‖ = finiteVolumeJetDistance Γ ((row i u).2 - anchor)) ∧
      (∀ k i, 0 ≤ d k i) ∧
      (∀ k i u, momentumNorm (rgIntegerDisplacement (v k i u)) ≤ d k i) ∧
      (∑ k, ∑ i, (s j) ^ 2 * W (if k.val = j then κ / 2 else κ) j i * ‖carried k i‖ *
        (s j * d k i * Real.exp ((κ / 16) * Real.sqrt (s j * d k i)))) ≤
        (256 / κ ^ 2) * (3 * D.shell.dStar.val ^ 2 * q) * (r / (r - 1 / 2)) * r ^ j := by
  intro I s Z t row W hprefix r
  have hs (k : ℕ) : 0 < s k := div_pos D.shell.dStar.property (by positivity)
  have ht (a : ℕ) (_ : a < j) : ‖t a / (Real.sqrt 2 : ℝ)‖ ≤ 1 := by
    have htSq : ‖t a‖ ^ 2 ≤ 96 / 95 :=
      witnessEndpoint_sampledFieldRescale_norm_sq_le O H lo P hbudget a
    have hden : ‖(Real.sqrt 2 : ℂ)‖ ^ 2 = 2 := by
      rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : ‖t a / (Real.sqrt 2 : ℝ)‖ ^ 2 ≤ 48 / 95 := by rw [norm_div, div_pow, hden]; linarith
    nlinarith only [hsq, norm_nonneg (t a / (Real.sqrt 2 : ℝ))]
  obtain ⟨born, _, _, hdecomp, hBorn⟩ :=
    witnessEndpoint_sampledCreationHistory_of_prefixMass Γ κ ρ D.shell.dStar.val q hκ.le hρ
      D.shell.dStar.property hq anchor t marked j ht hprefix
  have hprod (k : ℕ) : (∏ a ∈ Finset.Ico k j, t a) = ∏ a : Fin (j - k), t (k + a.val) := by
    rw [Finset.prod_Ico_eq_prod_range]
    exact (Fin.prod_univ_eq_prod_range (fun a => t (k + a)) (j - k)).symm
  have hrow (k : Fin (j + 1)) (i : I) :=
    witnessEndpoint_sampledMemberCarriedWordDisplacement_le O H lo P hbudget Γ
      (by omega : 2 ≤ i.1.val + 2) anchor (row i) (ρ := ρ) hκ j k.val
      (Nat.lt_succ_iff.mp k.isLt) (born k.val i)
  choose v d hd hproj hdist hmax hm using hrow
  refine ⟨born, v, d, ?_, hproj, hdist, hd, hmax, ?_⟩
  · intro i
    rw [hdecomp j i]
    exact (Fin.sum_univ_eq_sum_range (fun k => (∏ a ∈ Finset.Ico k j, t a) ^
      (i.1.val + 2) * born k i) (j + 1)).symm
  let C := 256 / κ ^ 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hr : 1 / 2 < r := by
    change (1 / 2 : ℝ) < (2 : ℝ) ^ (-(3 / 4 : ℝ))
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hrpow (k : ℕ) : r ^ k = (2 : ℝ) ^ (-(3 / 4 : ℝ) * k) := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ))]
  let M := 3 * D.shell.dStar.val ^ 2 * q
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hmass (k : Fin (j + 1)) :
      (∑ i, (s k.val) ^ 2 * W κ k.val i * ‖born k.val i‖) ≤ M * r ^ k.val := by
    rw [hrpow]
    refine le_trans ?_ (hBorn k.val (Nat.lt_succ_iff.mp k.isLt))
    apply Finset.sum_le_sum
    intro i _
    change (s k.val) ^ 2 * W κ k.val i * ‖born k.val i‖ ≤
      W κ k.val i * ‖(s k.val : ℂ) ^ 2 * born k.val i‖
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg (hs k.val).le]
    exact le_of_eq (by ring)
  calc
    _ ≤ ∑ k : Fin (j + 1), C * (24 / 95 : ℝ) ^ (j - k.val) * (M * r ^ k.val) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hrows (i : I) :
          (s j) ^ 2 * W (if k.val = j then κ / 2 else κ) j i *
            ‖(∏ a ∈ Finset.Ico k.val j, t a) ^ (i.1.val + 2) * born k.val i‖ *
            (s j * d k i * Real.exp ((κ / 16) * Real.sqrt (s j * d k i))) ≤
          (C * (24 / 95 : ℝ) ^ (j - k.val)) * ((s k.val) ^ 2 * W κ k.val i * ‖born k.val i‖) := by
        rw [hprod k.val]
        exact hm k i
      refine (Finset.sum_le_sum fun i _ => hrows i).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hmass k) (by positivity)
    _ ≤ (C * M) * ∑ k : Fin (j + 1), (1 / 2 : ℝ) ^ (j - k.val) * r ^ k.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 24 / 95)
        (by norm_num : (24 / 95 : ℝ) ≤ 1 / 2) (j - k.val)
      have hr₀ : 0 ≤ r := (show (0 : ℝ) ≤ 1 / 2 by norm_num).trans hr.le
      calc
        _ ≤ C * (1 / 2 : ℝ) ^ (j - k.val) * (M * r ^ k.val) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC)
            (mul_nonneg hM (pow_nonneg hr₀ _))
        _ = _ := by ring
    _ ≤ (C * M) * ((r / (r - 1 / 2)) * r ^ j) := by
      have h := Fin.sum_univ_eq_sum_range (fun k : ℕ => (1 / 2 : ℝ) ^ (j - k) * r ^ k) (j + 1)
      rw [h]
      exact mul_le_mul_of_nonneg_left (witnessCreationScale_sum_le hr j) (mul_nonneg hC hM)
    _ = _ := by dsimp only [C, M]; ring

end TiltedIsing.Impl.Transfer
