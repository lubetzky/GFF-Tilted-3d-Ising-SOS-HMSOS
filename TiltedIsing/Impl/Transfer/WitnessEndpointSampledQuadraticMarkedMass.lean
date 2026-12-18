-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledWordCreationSum
import Mathlib.Tactic

/-! # The creation-scale estimate in quadratic readout units -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The normalized marked rows in the quadratic
defect have no extra spatial weight. The reserve from their creation-scale
norm therefore supplies the stronger displacement exponent `κ / 8`
needed when the prefix is measured at half the shell budget's `κ`.
The same shortest lifts are used for every later field selection.
The estimate is uniform in the anchored support and degree. -/
theorem witnessEndpoint_sampledQuadraticMarkedMass_le_of_prefixMass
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
      (∑ k, ∑ i, (ρ * Real.sqrt (s j)) ^ (i.1.val + 2) *
      (s j) ^ (∑ u, (row i u).1.2.order) * ‖carried k i‖ *
        (s j * d k i * Real.exp ((κ / 8) * Real.sqrt (s j * d k i)))) ≤
        (256 / κ ^ 2) * (3 * D.shell.dStar.val ^ 2 * q) * (r / (r - 1 / 2)) * r ^ j := by
  intro I s Z t row W hprefix r
  obtain ⟨born, v, d, hrepr, hproj, hdist, hd, hv, hmass⟩ :=
    witnessEndpoint_sampledWordCreationMass_le_of_prefixMass
      O H lo P hbudget Γ κ ρ q hκ hρ hq anchor marked j hprefix
  let pos (i : I) : Fin (i.1.val + 2 + 1) → Q[Γ] := Fin.cons anchor (fun u => (row i u).2)
  let diameter (i : I) := (finiteVolumeJetDiameter Γ (pos i) : ℝ)
  let carried (k : Fin (j + 1)) (i : I) :=
    (∏ a ∈ Finset.Ico k.val j, t a) ^ (i.1.val + 2) * born k.val i
  let d' (k : Fin (j + 1)) (i : I) := min (d k i) (2 * diameter i)
  have hdiam (i : I) : 0 ≤ diameter i := NNReal.coe_nonneg _
  have hs : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  refine ⟨born, v, d', hrepr, hproj, hdist, fun k i => le_min (hd k i) (mul_nonneg (by norm_num) (hdiam i)),
    ?_, ?_⟩
  · intro k i u
    refine le_min (hv k i u) ?_
    have hpos := Finset.le_sup (s := Finset.univ)
      (f := fun z => Real.toNNReal (finiteVolumeJetDistance Γ (pos i z.1 - pos i z.2)))
      (Finset.mem_univ (u.succ, 0))
    have hdist' : finiteVolumeJetDistance Γ ((row i u).2 - anchor) ≤ diameter i := by
      simpa only [← NNReal.coe_le_coe, Real.coe_toNNReal _ (finiteVolumeJetDistance_nonneg _ _),
        pos, Fin.cons_succ, Fin.cons_zero, diameter, finiteVolumeJetDiameter] using hpos
    calc
      _ ≤ Real.sqrt 2 * ‖rgIntegerDisplacement (v k i u)‖ :=
        momentumNorm_le_sqrt_two_mul_productNorm _
      _ ≤ 2 * diameter i := by
        rw [hdist k i u]
        exact mul_le_mul ((Real.sqrt_le_left (by norm_num)).2 (by norm_num)) hdist'
          (finiteVolumeJetDistance_nonneg _ _) (by norm_num)
  · dsimp only
    refine le_trans ?_ hmass
    apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro i _
    let c := if k.val = j then κ / 2 else κ
    have hc : κ / 2 ≤ c := by unfold c; split_ifs <;> linarith
    have hexp : (κ / 8) * Real.sqrt (s j * d' k i) ≤
        c * Real.sqrt (s j * diameter i) := by
      have hd' : d' k i ≤ 2 * diameter i := min_le_right _ _
      have hscale : Real.sqrt (s j * d' k i) ≤ 2 * Real.sqrt (s j * diameter i) := by
        calc
          _ ≤ Real.sqrt (2 * (s j * diameter i)) :=
            Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_left hd' hs.le])
          _ = Real.sqrt 2 * Real.sqrt (s j * diameter i) := Real.sqrt_mul (by norm_num) _
          _ ≤ _ := mul_le_mul_of_nonneg_right
            ((Real.sqrt_le_left (by norm_num)).2 (by norm_num)) (Real.sqrt_nonneg _)
      calc
        _ ≤ (κ / 8) * (2 * Real.sqrt (s j * diameter i)) :=
          mul_le_mul_of_nonneg_left hscale (by positivity)
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (s j * diameter i)),
          mul_nonneg hκ.le (Real.sqrt_nonneg (s j * diameter i))]
    have hweight : (s j) ^ 2 * W c j i =
        Real.exp (c * Real.sqrt (s j * diameter i)) *
          ((ρ * Real.sqrt (s j)) ^ (i.1.val + 2) * (s j) ^ (∑ u, (row i u).1.2.order)) := by
      unfold W witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
      simp only [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hs.le, Real.norm_of_nonneg (show 0 ≤ ρ * Real.sqrt (s j) by positivity),
        Finset.prod_pow_eq_pow_sum, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul, diameter, pos]
    change _ ≤ (s j) ^ 2 * W c j i * ‖carried k i‖ *
      (s j * d k i * Real.exp ((κ / 16) * Real.sqrt (s j * d k i)))
    rw [hweight]
    have hbase : s j * d' k i * Real.exp ((κ / 8) * Real.sqrt (s j * d' k i)) ≤
        Real.exp (c * Real.sqrt (s j * diameter i)) *
          (s j * d k i * Real.exp ((κ / 16) * Real.sqrt (s j * d k i))) := by
      calc
        _ ≤ (s j * d k i) * Real.exp (c * Real.sqrt (s j * diameter i)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (min_le_left _ _) hs.le)
            (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (mul_nonneg hs.le (hd k i))
        _ ≤ _ := by
          rw [← mul_assoc, mul_comm (Real.exp (c * Real.sqrt (s j * diameter i)))]
          exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg hs.le (hd k i)) (Real.exp_pos _).le)
            (Real.one_le_exp (by positivity))
    calc
      _ ≤ ((ρ * Real.sqrt (s j)) ^ (i.1.val + 2) *
        (s j) ^ (∑ u, (row i u).1.2.order) * ‖carried k i‖) * _ :=
          mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = _ := by ring

end TiltedIsing.Impl.Transfer
