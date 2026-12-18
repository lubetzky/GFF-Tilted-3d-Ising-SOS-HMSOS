-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeWeightGluing
import TiltedIsing.Impl.RG.JetKernelTrimGeometry
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusTranslation
import Mathlib.Tactic

/-! # Interpolation in the quotient distance of the marked endpoint -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem quotientTaylor_dist_le
    (Γ : AddSubgroup (ℤ × ℤ)) (x p : Q[Γ]) (z y : ℤ × ℤ)
    (hz : (z : Q[Γ]) = p) (r t : ℝ) (hr : ‖rgIntegerDisplacement z‖ ≤ r)
    (hzero : finiteVolumeJetDistance Γ (0 - x) ≤ r)
    (hone : finiteVolumeJetDistance Γ (p - x) ≤ r)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    finiteVolumeJetDistance Γ ((y : Q[Γ]) - x) ≤
      3 / 2 * r + ‖rgIntegerDisplacement y - t • rgIntegerDisplacement z‖ := by
  let v := rgIntegerDisplacement z
  let e := ‖rgIntegerDisplacement y - t • v‖
  obtain ⟨a, ha, hA⟩ := finiteVolumeJetDistance_attained Γ (0 - x)
  obtain ⟨b, hb, hB⟩ := finiteVolumeJetDistance_attained Γ (p - x)
  have hpa : ((y + a : ℤ × ℤ) : Q[Γ]) = (y : Q[Γ]) - x := by
    change QuotientAddGroup.mk' Γ (y + a) = _
    rw [map_add]
    change (y : Q[Γ]) + (a : Q[Γ]) = _
    rw [ha, zero_sub, sub_eq_add_neg]
  have hpb : ((y - z + b : ℤ × ℤ) : Q[Γ]) = (y : Q[Γ]) - x := by
    change QuotientAddGroup.mk' Γ (y - z + b) = _
    rw [map_add, map_sub]
    change (y : Q[Γ]) - (z : Q[Γ]) + (b : Q[Γ]) = _
    rw [hz, hb]
    abel
  rcases le_or_gt t (1 / 2) with ht | ht
  · have hv : ‖t • v‖ ≤ r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht₀]
      calc
        _ ≤ (1 / 2 : ℝ) * r := mul_le_mul ht hr (norm_nonneg _) ((by norm_num))
        _ = _ := by ring
    calc
      _ ≤ ‖rgIntegerDisplacement (y + a)‖ := hpa ▸ finiteVolumeJetDistance_le_lift Γ (y + a)
      _ ≤ (e + ‖t • v‖) + ‖rgIntegerDisplacement a‖ := by
        rw [rgIntegerDisplacement_add', ← sub_add_cancel (rgIntegerDisplacement y) (t • v)]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by linarith only [hv, hzero, hA]
  · have hv : ‖(1 - t) • v‖ ≤ r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht₁)]
      calc
        _ ≤ (1 / 2 : ℝ) * r := mul_le_mul (by linarith only [ht]) hr (norm_nonneg _) (by norm_num)
        _ = _ := by ring
    have he : rgIntegerDisplacement y - v =
        (rgIntegerDisplacement y - t • v) - (1 - t) • v := by
      rw [sub_smul, one_smul]
      abel
    calc
      _ ≤ ‖rgIntegerDisplacement (y - z + b)‖ :=
        hpb ▸ finiteVolumeJetDistance_le_lift Γ (y - z + b)
      _ ≤ (e + ‖(1 - t) • v‖) + ‖rgIntegerDisplacement b‖ := by
        rw [rgIntegerDisplacement_add', jetIntegerDisplacement_sub]
        change ‖(rgIntegerDisplacement y - v) + rgIntegerDisplacement b‖ ≤ _
        rw [he]
        exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ _ := by linarith only [hv, hone, hB]

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. When one slot is sampled along a shortest lift,
the quotient diameter increases by at most half the original diameter,
plus the distance of the sampled lattice point from the interpolation.
The remaining slots stay in their original classes or collapse to
the anchor. The estimate is uniform in the quotient and word length. -/
theorem witnessEndpoint_sampledTaylorQuotientDiameter_le
    (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (p : Fin (n + 1) → Q[Γ])
    (hp : p 0 = 0) (j : Fin (n + 1)) (z y : ℤ × ℤ)
    (hz : (z : Q[Γ]) = p j) (hmin : ‖rgIntegerDisplacement z‖ = finiteVolumeJetDistance Γ (p j))
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    let out (i : Fin (n + 1)) := if i = j then (y : Q[Γ]) else if i.val < j.val then 0 else p i
    finiteVolumeJetDiameter Γ out ≤ 3 / 2 * finiteVolumeJetDiameter Γ p +
      ‖rgIntegerDisplacement y - t • rgIntegerDisplacement z‖ := by
  let quotientMetric := finiteVolumeJetPseudoMetric Γ
  intro out
  let r := finiteVolumeJetDiameter Γ p
  let e := ‖rgIntegerDisplacement y - t • rgIntegerDisplacement z‖
  have hr : 0 ≤ r := NNReal.coe_nonneg _
  have hdist (i l : Fin (n + 1)) : dist (p i) (p l) ≤ r := by
    unfold r
    rw [finiteVolumeJetDiameter_eq_diam]
    exact Metric.dist_le_diam_of_mem (Set.finite_range p).isBounded ⟨i, rfl⟩ ⟨l, rfl⟩
  have hzBound : ‖rgIntegerDisplacement z‖ ≤ r := by
    have h := hdist j 0
    change finiteVolumeJetDistance Γ (p j - p 0) ≤ r at h
    rwa [hp, sub_zero, ← hmin] at h
  let f (i : Fin (n + 1)) := if i.val < j.val then 0 else i
  have hout (i : Fin (n + 1)) (hi : i ≠ j) : out i = p (f i) := by
    simp only [out, ite_eq_right hi, f]
    split_ifs <;> simp [hp]
  have hsample (i : Fin (n + 1)) (hi : i ≠ j) : dist (out j) (out i) ≤ 3 / 2 * r + e := by
    rw [hout i hi, show out j = (y : Q[Γ]) by simp [out]]
    have hzero := hdist 0 (f i)
    change finiteVolumeJetDistance Γ (p 0 - p (f i)) ≤ r at hzero
    rw [hp] at hzero
    exact quotientTaylor_dist_le Γ (p (f i)) (p j) z y hz r t hzBound hzero (hdist j (f i)) ht₀ ht₁
  rw [finiteVolumeJetDiameter_eq_diam]
  apply Metric.diam_le_of_forall_dist_le (by positivity : 0 ≤ 3 / 2 * r + e)
  rintro _ ⟨i, rfl⟩ _ ⟨l, rfl⟩
  by_cases hi : i = j
  · subst i
    by_cases hl : l = j
    · subst l
      rw [dist_self]
      positivity
    · exact hsample l hl
  · by_cases hl : l = j
    · subst l
      rw [dist_comm]
      exact hsample i hi
    · rw [hout i hi, hout l hl]
      have he : 0 ≤ e := norm_nonneg _
      exact (hdist (f i) (f l)).trans (by linarith only [hr, he])

end TiltedIsing.Impl.Transfer
