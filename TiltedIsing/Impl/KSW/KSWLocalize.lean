-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWLocalizePartition
public import TiltedIsing.Impl.KSW.KSWLocalizeGridErr
public import TiltedIsing.Impl.KSW.KSWLocalizeNearSum
public import TiltedIsing.Impl.KSW.KSWLogBound
public import TiltedIsing.External.Defs.KSWWellShaped
public import TiltedIsing.External.Defs.KSWPositiveNode
public import TiltedIsing.External.Defs.KSWUnitTorus
public import TiltedIsing.External.Defs.KSWNodeRatio
public import TiltedIsing.External.Defs.KSWPhaseCoord

/-! # KSW Lemma 6.3 for several nodes: statement and proof

`KSWLocalizeStatement` is the statement; `KSWSetting` is literally
`KSWHyp`. The proof: `ksw_grid_pos` (R0), `ksw_grid_err` (R1) reduce the left-hand side to the sum of
cell errors `kswErr` over the character grid; `ksw_grid_partition` (R2) splits it into the near
copies of the nodes and a far set, on which `ksw_err_far` (R3) gives `K n⁻⁴` per point (at most
`det E ≤ 4n²/c₀²` points); the near copies are `ksw_near_node_concrete`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open scoped Classical Matrix
open Matrix

noncomputable section

/-- Hypotheses of `Theorem1Statement` (analytic, finitely many positive nodes). -/
abbrev KSWSetting {m : ℕ} (P : TorusPoint → ℝ) (zeros : Fin (m + 1) → TorusPoint)
    (H : Fin (m + 1) → Hessian) : Prop :=
  KSWHyp P zeros H

/-- **KSW Lemma 6.3, several nodes** (KSW §6, with the corrections:
simultaneous node neighbourhoods, rectangular model lattice). `h = 1/n`, `μ = n^{-4/5}`,
node-relative lattice phases `(φ_j,ψ_j)` given by the node ratios, model Hessians
`n² · transformed E (H j) = F^t H_j F`, and any admissible `V_j` (`𝐋_μ ⊆ V_j ⊆ 𝐋 ∩ 𝐇`). -/
def KSWLocalizeStatement : Prop :=
  ∀ (P : TorusPoint → ℝ) (m : ℕ) (zeros : Fin (m + 1) → TorusPoint) (H : Fin (m + 1) → Hessian),
    KSWSetting P zeros H →
    ∀ C : ℝ, ∃ c₀ A D : ℝ, 0 < c₀ ∧ 0 < A ∧ 0 < D ∧
      ∀ E : PeriodMatrix, wellShaped C E → D ≤ (E.det : ℝ) →
        ∀ χ : TorusPoint, unitTorus χ → 0 < nearestNode E χ zeros →
          ∀ φ ψ : Fin (m + 1) → ℝ,
            (∀ j, phase (φ j) = (nodeRatio E χ (zeros j)).1 ∧
                  phase (ψ j) = (nodeRatio E χ (zeros j)).2) →
            ∀ V : Fin (m + 1) → Finset (ℝ × ℝ),
              (∀ j, KSWAdmissibleSet (1 / (kswScale c₀ E : ℝ)) (φ j) (ψ j)
                  ((kswScale c₀ E : ℝ) ^ (-(4 / 5) : ℝ)) (V j)) →
              |Real.log (∏ p ∈ characterGrid E χ, P p) - 2 * (E.det : ℝ) * bulk P
                  - ∑ j, kswPiV (1 / (kswScale c₀ E : ℝ))
                      (((kswScale c₀ E : ℝ) ^ 2) • transformed E (H j)) (V j)|
                ≤ A / (kswScale c₀ E : ℝ) ^ (2 / 5 : ℝ)

/-- Far part: at most `det E` points, each of size `K n⁻⁴`, `det E ≤ 4 n² / c₀²`. -/
theorem ksw_far_total {c₀ K n d : ℝ} (hc₀ : 0 < c₀) (hK : 0 ≤ K) (hn1 : 1 ≤ n) (hd : 0 ≤ d)
    (hdn : c₀ * Real.sqrt d / 2 ≤ n) :
    d * (K * (1 / n) ^ 4) ≤ (4 * K / c₀ ^ 2) / n ^ (2 / 5 : ℝ) := by
  have hn0 : 0 < n := by linarith
  have h1 : d ≤ 4 * n ^ 2 / c₀ ^ 2 := by
    have : (c₀ * Real.sqrt d / 2) ^ 2 ≤ n ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdn 2
    have e : (c₀ * Real.sqrt d / 2) ^ 2 = c₀ ^ 2 * d / 4 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hd]; norm_num
    rw [e] at this
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 : n ^ (2 / 5 : ℝ) ≤ n ^ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le hn1 (show (2 / 5 : ℝ) ≤ 2 by norm_num)
    simpa using this
  have h3 : 0 < n ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hn0 _
  calc d * (K * (1 / n) ^ 4) ≤ (4 * n ^ 2 / c₀ ^ 2) * (K * (1 / n) ^ 4) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (4 * K / c₀ ^ 2) / n ^ 2 := by field_simp
    _ ≤ (4 * K / c₀ ^ 2) / n ^ (2 / 5 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) h3 h2

theorem ksw_localize : KSWLocalizeStatement := by
  intro P m zeros H hS C
  obtain ⟨c1a, hc1a, hFar⟩ := ksw_err_far hS C
  obtain ⟨c1b, hc1b, hPart⟩ := ksw_grid_partition hS C
  obtain ⟨c1c, hc1c, hNear⟩ := ksw_near_node_concrete hS C
  set c₀ : ℝ := min (min c1a c1b) c1c with hc₀def
  have hc₀ : 0 < c₀ := lt_min (lt_min hc1a hc1b) hc1c
  have e1 : c₀ ≤ c1a := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : c₀ ≤ c1b := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : c₀ ≤ c1c := min_le_right _ _
  obtain ⟨K, Df, hK, hDf, hFar'⟩ := hFar c₀ hc₀ e1
  obtain ⟨Dp, hDp, hPart'⟩ := hPart c₀ hc₀ e2
  obtain ⟨An, Dn, hAn, hDn, hNear'⟩ := hNear c₀ hc₀ e3
  refine ⟨c₀, ((m : ℝ) + 1) * An + 4 * K / c₀ ^ 2 + 1,
    max (max Df Dp) (max Dn (max (4 / c₀ ^ 2) ((2048 / c₀) ^ 2))), hc₀, by positivity,
    lt_of_lt_of_le hDf ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro E hw hdet0 χ hχ hnear φ ψ hph V hV
  simp only [max_le_iff] at hdet0
  obtain ⟨⟨hdf, hdp⟩, hdn, hd4, hd2048⟩ := hdet0
  have hE : 0 < E.det := hw.1
  have hd0 : (0 : ℝ) < E.det := by exact_mod_cast hE
  obtain ⟨h2, hn1, hn2⟩ := ksw_scale_bounds hc₀ hd4
  set n := kswScale c₀ E with hn
  have hn1024 : (1024 : ℝ) ≤ n := by
    have hs : 2048 / c₀ ≤ Real.sqrt (E.det : ℝ) := Real.le_sqrt_of_sq_le hd2048
    have := mul_le_mul_of_nonneg_left hs hc₀.le
    rw [mul_div_cancel₀ _ hc₀.ne'] at this
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hnpos : 0 < n := by exact_mod_cast hn0
  have hn1' : (1 : ℝ) ≤ n := by linarith
  have hP := ksw_grid_pos hS hE hχ hnear
  have hR1 := ksw_grid_err hS hE hχ hnpos hP
  obtain ⟨F, hF, heq, hFfar⟩ := hPart' E hw hdp χ hχ φ ψ hph
  have hnear_j : ∀ j : Fin (m + 1),
      |∑ w ∈ kswQ (1 / (n : ℝ)) (φ j) (ψ j), kswErr P E n (kswNodes zeros j + kswF E n w) -
        kswPiV (1 / (n : ℝ)) (((n : ℕ) : ℝ) ^ 2 • transformed E (H j)) (V j)| ≤
        An / (n : ℝ) ^ (2 / 5 : ℝ) := by
    intro j
    have hhpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    have hQ : ∀ w ∈ kswQ (1 / (n : ℝ)) (φ j) (ψ j),
        (∃ i k : ℤ, w = (1 / (n : ℝ) * ((i : ℝ) + φ j), 1 / (n : ℝ) * ((k : ℝ) + ψ j))) ∧
          |w.1| ≤ 1 / 2 ∧ |w.2| ≤ 1 / 2 := fun w hw' => by
      obtain ⟨⟨i, k, hik⟩, h1, h2⟩ := (mem_kswQ hhpos w).1 hw'
      exact ⟨⟨i, k, hik⟩, h1, h2⟩
    have hVQ : V j ⊆ kswQ (1 / (n : ℝ)) (φ j) (ψ j) := fun w hw' =>
      (mem_kswQ hhpos w).2 ((hV j).1 w hw')
    have hcont : ∀ w ∈ kswQ (1 / (n : ℝ)) (φ j) (ψ j), |w.1| ≤ (n : ℝ) ^ (-(4 / 5) : ℝ) →
        |w.2| ≤ (n : ℝ) ^ (-(4 / 5) : ℝ) → w ∈ V j := fun w hw' h1 h2 =>
      (hV j).2 w ((mem_kswQ hhpos w).1 hw').1 h1 h2
    have := hNear' E hw hdn j (φ j) (ψ j) _ (V j) hQ hVQ hcont
    have e : ∑ w ∈ kswQ (1 / (n : ℝ)) (φ j) (ψ j), kswErr P E n (kswNodes zeros j + kswF E n w) =
        ∑ w ∈ kswQ (1 / (n : ℝ)) (φ j) (ψ j),
          (kswSimp2 (fun r s => kswPskew P E n (zeros j) (r, s)) w.1 w.2 (1 / (n : ℝ)) -
            kswCellAvg2 (fun r s => kswPskew P E n (zeros j) (r, s)) w.1 w.2 (1 / (n : ℝ))) :=
      Finset.sum_congr rfl fun w _ => (ksw_pskew_err hS j E n w).symm
    rw [e]
    exact this
  have hfar : |∑ p ∈ F, kswErr P E n ![phaseCoord p.1, phaseCoord p.2]| ≤
      (E.det : ℝ) * (K * (1 / (n : ℝ)) ^ 4) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ p ∈ F, |kswErr P E n ![phaseCoord p.1, phaseCoord p.2]| ≤
        K * (1 / (n : ℝ)) ^ 4 := fun p hp =>
      hFar' E hw hdf _ (hFfar p hp)
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (F.card : ℝ) ≤ (E.det : ℝ) := by
      rw [← ksw_cast_natAbs hE, ← kswGrid_card hE χ]
      exact_mod_cast Finset.card_le_card hF
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hfar2 := ksw_far_total (c₀ := c₀) (K := K) (n := (n : ℝ)) (d := (E.det : ℝ)) hc₀ hK hn1'
    hd0.le hn2
  rw [hR1, heq]
  have hsplit : ∑ j, ∑ w ∈ kswQ (1 / (n : ℝ)) (φ j) (ψ j),
        kswErr P E n (kswNodes zeros j + kswF E n w) +
      ∑ p ∈ F, kswErr P E n ![phaseCoord p.1, phaseCoord p.2] -
      ∑ j, kswPiV (1 / (n : ℝ)) (((n : ℕ) : ℝ) ^ 2 • transformed E (H j)) (V j) =
      ∑ j, (∑ w ∈ kswQ (1 / (n : ℝ)) (φ j) (ψ j), kswErr P E n (kswNodes zeros j + kswF E n w) -
        kswPiV (1 / (n : ℝ)) (((n : ℕ) : ℝ) ^ 2 • transformed E (H j)) (V j)) +
      ∑ p ∈ F, kswErr P E n ![phaseCoord p.1, phaseCoord p.2] := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsplit]
  have hnearsum : |∑ j, (∑ w ∈ kswQ (1 / (n : ℝ)) (φ j) (ψ j),
        kswErr P E n (kswNodes zeros j + kswF E n w) -
        kswPiV (1 / (n : ℝ)) (((n : ℕ) : ℝ) ^ 2 • transformed E (H j)) (V j))| ≤
      ((m : ℝ) + 1) * (An / (n : ℝ) ^ (2 / 5 : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hnear_j j).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    simp
  have hpos : 0 < (n : ℝ) ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hn0 _
  refine (abs_add_le _ _).trans ?_
  have : ((m : ℝ) + 1) * (An / (n : ℝ) ^ (2 / 5 : ℝ)) + (4 * K / c₀ ^ 2) / (n : ℝ) ^ (2 / 5 : ℝ) ≤
      (((m : ℝ) + 1) * An + 4 * K / c₀ ^ 2 + 1) / (n : ℝ) ^ (2 / 5 : ℝ) := by
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  linarith

end

end TiltedIsing.KSWDraft

