-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWTheorem1Aux
public import TiltedIsing.External.KSWTheorem1

/-! # KSW Theorem 1: assembly

Apply `ksw_localize` (Lemma 6.3) with `V_j = R_j × S_j` (strip grids), split `Π_{V_j}` by
`ksw_pi_v_decomp`, evaluate `Π_cts` by `ksw_pi_cts` (Lemma 6.4) and `Π_θ` by `ksw_pi_theta`
(Lemma 6.5), identify the main terms with `2 log ξ` (`ksw_two_log_xi`) and convert the errors
(`ν = nearestNode ≤ nodeDistance ≤ 3`, `n ≥ c₀ √det / 2`). -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix
open scoped Classical Matrix

noncomputable section

theorem ksw_div_le_three {x u ν : ℝ} (hx : 0 ≤ x) (hu : 0 < u) (hν : 0 < ν) (h3 : ν ≤ 3) :
    x / u ≤ 3 * x / (u * ν) := by
  rw [div_le_div_iff₀ hu (mul_pos hu hν)]
  have : x * u * ν ≤ x * u * 3 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hx hu.le)
  linarith

theorem theorem1 : Theorem1Statement := by
  intro P m zeros H hA hinj hnn hpos C
  have hS : KSWHyp P zeros H := ⟨hA, hinj, hnn, hpos⟩
  obtain ⟨c₀, A₁, D₁, hc₀, hA₁, hD₁, hL⟩ := ksw_localize P m zeros H hS C
  obtain ⟨cH, BH, hcH, hBH, hmem⟩ := ksw_A_mem_gen hS C hc₀
  obtain ⟨K1, hK1, N1, hN1⟩ := ksw_pi_cts (c := cH) BH hcH
  obtain ⟨K2, hK2, N2, hN2⟩ := ksw_pi_theta cH BH hcH
  obtain ⟨N3, hN3⟩ := ksw_pi_v_decomp cH BH hcH
  obtain ⟨N4, hN4⟩ := ksw_eventually_small (ε := 1 / 4) (by norm_num)
  set N : ℕ := max (max N1 N2) (max N3 N4) with hN
  set κ : ℝ := (c₀ / 2) ^ (2 / 5 : ℝ) with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos (by positivity) _
  set M : ℝ := 3 * A₁ + ((m : ℝ) + 1) * (3 * K1 + K2) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M / κ + 1, max D₁ (max (4 / c₀ ^ 2) ((2 * ((N : ℝ) + 1) / c₀) ^ 2)),
    by positivity, lt_of_lt_of_le hD₁ (le_max_left _ _), ?_⟩
  intro E hw hdet χ hχ hν
  simp only [max_le_iff] at hdet
  obtain ⟨hdD, hd4, hdN⟩ := hdet
  have hE : 0 < E.det := hw.1
  have hd0 : (0 : ℝ) < E.det := by exact_mod_cast hE
  obtain ⟨h2, hn1, hn2⟩ := ksw_scale_bounds hc₀ hd4
  set n : ℕ := kswScale c₀ E with hn
  have hsN : 2 * ((N : ℝ) + 1) / c₀ ≤ Real.sqrt (E.det : ℝ) := Real.le_sqrt_of_sq_le hdN
  have hnN : (N : ℝ) + 1 ≤ (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hsN hc₀.le
    rw [mul_div_cancel₀ _ hc₀.ne'] at this
    linarith
  have hn1' : (1 : ℝ) ≤ n := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hnpos : 0 < n := by exact_mod_cast hn1'
  have hn0 : (0 : ℝ) < n := by linarith
  have hNn : N ≤ n := by
    have : (N : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hN1n : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNn
  have hN2n : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNn
  have hN3n : N3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNn
  have hN4n : N4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNn
  have hμ : (n : ℝ) ^ (-(4 / 5 : ℝ)) ≤ 1 / 4 := (hN4 n hN4n).2.1
  -- the node ratios
  have hρu : ∀ j, unitTorus (nodeRatio E χ (zeros j)) := fun j =>
    ksw_unit_nodeRatio hχ (hpos j).1
  set ρ : Fin (m + 1) → TorusPoint := fun j => nodeRatio E χ (zeros j) with hρdef
  set φ : Fin (m + 1) → ℝ := fun j => phaseCoord (ρ j).1 with hφdef
  set ψ : Fin (m + 1) → ℝ := fun j => phaseCoord (ρ j).2 with hψdef
  have hph1 : ∀ j, phase (φ j) = (ρ j).1 := fun j => ksw_phase_phaseCoord (hρu j).1
  have hph2 : ∀ j, phase (ψ j) = (ρ j).2 := fun j => ksw_phase_phaseCoord (hρu j).2
  have hphp : ∀ j, (phase (φ j), phase (ψ j)) = ρ j := fun j =>
    Prod.ext (hph1 j) (hph2 j)
  choose R hR using fun j => ksw_exists_R hnpos (φ j) ((n : ℝ) ^ (-(4 / 5 : ℝ)))
  choose S hSS using fun j => ksw_exists_S hnpos (ψ j)
  have hμ0 : 0 ≤ (n : ℝ) ^ (-(4 / 5 : ℝ)) := Real.rpow_nonneg hn0.le _
  have hadm : ∀ j, KSWAdmissibleSet (1 / (n : ℝ)) (φ j) (ψ j) ((n : ℝ) ^ (-(4 / 5 : ℝ)))
      (R j ×ˢ S j) := by
    intro j
    refine ⟨fun v hv => ?_, fun v hv h1 h2 => ?_⟩
    · rw [Finset.mem_product] at hv
      obtain ⟨⟨i, hi⟩, hr⟩ := (hR j v.1).1 hv.1
      obtain ⟨⟨k, hk⟩, hs1, hs2⟩ := (hSS j v.2).1 hv.2
      exact ⟨⟨i, k, Prod.ext hi hk⟩, by linarith [(abs_le.1 hr).1, (abs_le.1 hr).2],
        abs_le.2 ⟨hs1, hs2.le⟩⟩
    · obtain ⟨i, k, hik⟩ := hv
      rw [Finset.mem_product]
      refine ⟨(hR j v.1).2 ⟨⟨i, by rw [hik]⟩, h1⟩, (hSS j v.2).2 ⟨⟨k, by rw [hik]⟩, ?_, ?_⟩⟩
      · linarith [(abs_le.1 h2).1]
      · linarith [(abs_le.1 h2).2]
  have hloc := hL E hw hdD χ hχ hν φ ψ
    (fun j => ⟨hph1 j, hph2 j⟩) (fun j => R j ×ˢ S j) hadm
  -- nearest node
  have hνj : ∀ j, nearestNode E χ zeros ≤ nodeDistance (ρ j) := fun j =>
    Finset.inf'_le _ (Finset.mem_univ j)
  have hν3 : nearestNode E χ zeros ≤ 3 :=
    (hνj 0).trans (ksw_nodeDistance_le (hρu 0))
  set ν := nearestNode E χ zeros with hνdef
  have hu : 0 < (n : ℝ) ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hn0 _
  set u : ℝ := (n : ℝ) ^ (2 / 5 : ℝ) with hudef
  have hun : u ≤ n := by
    have := Real.rpow_le_rpow_of_exponent_le hn1' (show (2 / 5 : ℝ) ≤ 1 by norm_num)
    simpa using this
  -- per-node estimate
  have key : ∀ j, |kswPiV (1 / (n : ℝ)) (((n : ℝ) ^ 2) • transformed E (H j)) (R j ×ˢ S j) -
      2 * Real.log (xi (ρ j) (shape (transformed E (H j))))| ≤ K1 / n + K2 / (u * ν) := by
    intro j
    set A : Hessian := ((n : ℝ) ^ 2) • transformed E (H j) with hAdef
    have hAm : A ∈ kswPDSet cH BH := hmem E hw hd4 j
    have hn2' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hsh : shape A = shape (transformed E (H j)) := kswShape_smul hn2' _
    have hspec : KSWGridSpec n (φ j) (ψ j) (R j) (S j) := ⟨hR j, hSS j⟩
    have hdec := hN3 A hAm n hN3n (φ j) (ψ j) (R j) (S j) hspec
    obtain ⟨a1, a2, a3⟩ := ksw_phaseCoord_neg (φ j)
    obtain ⟨b1, b2, b3⟩ := ksw_phaseCoord_neg (ψ j)
    have hdist : ν ≤ kswDist (φ j) (ψ j) := by
      rw [← ksw_nodeDistance_phase, hphp]; exact hνj j
    have hdpos : 0 < kswDist (φ j) (ψ j) := lt_of_lt_of_le hν hdist
    have hcts := hN1 A hAm n hN1n (φ j) _ a1 a2 a3 (R j) (hR j)
    have hth := hN2 A hAm n hN2n (φ j) (ψ j) _ _ a1 a2 b1 b2 a3 b3 (R j) (S j) hspec hdpos
    obtain ⟨hθ, hG⟩ := ksw_theta_prod_ne hcH hAm a1 a2 a3 b3 hdpos
    have hxi : 2 * Real.log (xi (ρ j) (shape (transformed E (H j)))) =
        (-(1 / 6) + 2 * (phaseCoord (-(phase (φ j)))) ^ 2) * kswLogQ A +
        2 * Real.log (‖jacobiTheta₂ ((phaseCoord (-(phase (φ j))) : ℂ) * shape A -
          (phaseCoord (-(phase (ψ j))) : ℂ)) (shape A)‖ /
          ‖∏' j : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) + 1) * shape A))‖) := by
      rw [← ksw_two_log_xi A _ _ hθ hG, hsh]
      unfold xi
      simp only [hph1, hph2]
    rw [hxi, hdec]
    have hd1 : K2 / (u * kswDist (φ j) (ψ j)) ≤ K2 / (u * ν) :=
      div_le_div_of_nonneg_left hK2 (mul_pos hu hν) (mul_le_mul_of_nonneg_left hdist hu.le)
    have e : kswPiCts n A (R j) + kswPiTheta n A (R j) (S j) -
        ((-(1 / 6) + 2 * (phaseCoord (-(phase (φ j)))) ^ 2) * kswLogQ A +
          2 * Real.log (‖jacobiTheta₂ ((phaseCoord (-(phase (φ j))) : ℂ) * shape A -
          (phaseCoord (-(phase (ψ j))) : ℂ)) (shape A)‖ /
          ‖∏' j : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) + 1) * shape A))‖)) =
        (kswPiCts n A (R j) - (-(1 / 6) + 2 * (phaseCoord (-(phase (φ j)))) ^ 2) * kswLogQ A) +
        (kswPiTheta n A (R j) (S j) - 2 * Real.log (‖jacobiTheta₂ ((phaseCoord (-(phase (φ j))) : ℂ) *
          shape A - (phaseCoord (-(phase (ψ j))) : ℂ)) (shape A)‖ /
          ‖∏' j : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) + 1) * shape A))‖)) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have hth' : |kswPiTheta n A (R j) (S j) - 2 * Real.log (‖jacobiTheta₂
        ((phaseCoord (-(phase (φ j))) : ℂ) * shape A - (phaseCoord (-(phase (ψ j))) : ℂ))
        (shape A)‖ / ‖∏' j : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) + 1) *
          shape A))‖)| ≤ K2 / (u * kswDist (φ j) (ψ j)) := hth
    linarith
  -- sum up
  have hsum : |Real.log (∏ p ∈ characterGrid E χ, P p) -
      (2 * (E.det : ℝ) * bulk P +
        ∑ j, 2 * Real.log (xi (nodeRatio E χ (zeros j)) (shape (transformed E (H j)))))| ≤
      M / (u * ν) := by
    have e : Real.log (∏ p ∈ characterGrid E χ, P p) -
        (2 * (E.det : ℝ) * bulk P +
          ∑ j, 2 * Real.log (xi (nodeRatio E χ (zeros j)) (shape (transformed E (H j))))) =
        (Real.log (∏ p ∈ characterGrid E χ, P p) - 2 * (E.det : ℝ) * bulk P -
          ∑ j, kswPiV (1 / (n : ℝ)) (((n : ℝ) ^ 2) • transformed E (H j)) (R j ×ˢ S j)) +
        ∑ j, (kswPiV (1 / (n : ℝ)) (((n : ℝ) ^ 2) • transformed E (H j)) (R j ×ˢ S j) -
          2 * Real.log (xi (ρ j) (shape (transformed E (H j))))) := by
      rw [Finset.sum_sub_distrib]; simp only [hρdef]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have hs : |∑ j, (kswPiV (1 / (n : ℝ)) (((n : ℝ) ^ 2) • transformed E (H j)) (R j ×ˢ S j) -
          2 * Real.log (xi (ρ j) (shape (transformed E (H j)))))| ≤
        ((m : ℝ) + 1) * (K1 / n + K2 / (u * ν)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => key j).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]; simp
    have h1 : K1 / (n : ℝ) ≤ 3 * K1 / (u * ν) :=
      (div_le_div_of_nonneg_left hK1 hu hun).trans (ksw_div_le_three hK1 hu hν hν3)
    have h2' : A₁ / u ≤ 3 * A₁ / (u * ν) := ksw_div_le_three hA₁.le hu hν hν3
    have h3 : ((m : ℝ) + 1) * (K1 / n + K2 / (u * ν)) ≤
        ((m : ℝ) + 1) * (3 * K1 / (u * ν) + K2 / (u * ν)) := by
      gcongr
    have hM' : M / (u * ν) = 3 * A₁ / (u * ν) +
        ((m : ℝ) + 1) * (3 * K1 / (u * ν) + K2 / (u * ν)) := by
      rw [hM]; field_simp
    have hloc' : |Real.log (∏ p ∈ characterGrid E χ, P p) - 2 * (E.det : ℝ) * bulk P -
        ∑ j, kswPiV (1 / (n : ℝ)) (((n : ℝ) ^ 2) • transformed E (H j)) (R j ×ˢ S j)| ≤
        A₁ / u := hloc
    linarith
  -- convert u ≥ κ √det^(2/5)
  have hsd : 0 < Real.sqrt (E.det : ℝ) := Real.sqrt_pos.2 hd0
  have hs5 : 0 < Real.sqrt (E.det : ℝ) ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hsd _
  have hu2 : κ * Real.sqrt (E.det : ℝ) ^ (2 / 5 : ℝ) ≤ u := by
    rw [hκ, ← Real.mul_rpow (by positivity) hsd.le, hudef]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  refine hsum.trans ?_
  have hpos1 : 0 < Real.sqrt (E.det : ℝ) ^ (2 / 5 : ℝ) * ν := mul_pos hs5 hν
  calc M / (u * ν) ≤ M / (κ * (Real.sqrt (E.det : ℝ) ^ (2 / 5 : ℝ) * ν)) := by
        apply div_le_div_of_nonneg_left hM0 (by positivity)
        calc κ * (Real.sqrt (E.det : ℝ) ^ (2 / 5 : ℝ) * ν) =
            (κ * Real.sqrt (E.det : ℝ) ^ (2 / 5 : ℝ)) * ν := by ring
          _ ≤ u * ν := mul_le_mul_of_nonneg_right hu2 hν.le
    _ = (M / κ) / (Real.sqrt (E.det : ℝ) ^ (2 / 5 : ℝ) * ν) := by
        rw [div_div]
    _ ≤ (M / κ + 1) / (Real.sqrt (E.det : ℝ) ^ (2 / 5 : ℝ) * ν) :=
        div_le_div_of_nonneg_right (by linarith) hpos1.le

end

end TiltedIsing.KSWDraft

