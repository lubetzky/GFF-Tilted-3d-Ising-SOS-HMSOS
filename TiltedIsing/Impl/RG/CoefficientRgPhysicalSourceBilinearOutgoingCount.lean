-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMatchedLocalization
import Mathlib.Tactic

/-! # Common count for the physical outgoing bilinear majorants -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The three contributions to the outgoing bilinear mass fit the same
selection and color count. The retained sampling constant and the jet
correction affect only the factor at the marked endpoint
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.bilinearOutgoingMajorant_le_localizedDatumBound
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    {s L c₁ cΓ C Csample b : ℝ}
    (hs : 0 ≤ s) (hΓ : 0 ≤ cΓ) (hc₁ : 0 ≤ c₁) (hSample : 0 ≤ Csample)
    (hb : 0 < b) (N : Fin (r + 1) → ℝ) (hN : ∀ i, 0 ≤ N i) :
    let a := d.family
    let q := d.pairs
    let count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees
      (fun v => Nat.card {f : Fin q ⊕ Fin q //
        Sum.elim a.blackVertex a.whiteVertex f = v}))
    let contractedBound := count * ((cΓ * s) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) *
      (∏ v ∈ Finset.univ.erase root, N v) * (max C c₁ * s) ^ r))
    let sampledBound := count * ((cΓ * s) ^ (q - r) * (Csample * (2 / b ^ 2) *
      (∏ v ∈ Finset.univ.erase root, N v) * (c₁ * s) ^ r))
    let jetBound := count * ((Real.sqrt (cΓ * s)) ^ (2 * (q - r)) *
      (∏ i, N i) * (c₁ * s) ^ r)
    (2 * (contractedBound * N root + sampledBound * N root) + jetBound) /
        (∏ v, ((a.words v).length.factorial : ℝ)) ≤
      sourceRGLocalizedDatumBound d s (2 * L + 1 / 2 + Csample / 2 + b ^ 2 / 8)
        c₁ cΓ C b N := by
  intro a q count contractedBound sampledBound jetBound
  let P : ℝ := ∏ v, N v
  let Q : ℝ := count * (cΓ * s) ^ (q - r)
  let h : ℝ := (max C c₁ * s) ^ r
  let l : ℝ := (c₁ * s) ^ r
  have he : (∏ v ∈ Finset.univ.erase root, N v) * N root = P := by
    rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
  have hl : l ≤ h := pow_le_pow_left₀ (mul_nonneg hc₁ hs)
    (mul_le_mul_of_nonneg_right (le_max_right C c₁) hs) _
  have hP : 0 ≤ P := Finset.prod_nonneg fun _ _ => hN _
  have hQ : 0 ≤ Q := by dsimp only [Q, count]; positivity
  have hct : contractedBound * N root = Q * ((4 * L + 2) * (2 / b ^ 2) * P * h) := by
    dsimp only [contractedBound, Q, h]
    rw [← he]
    ring
  have hst : sampledBound * N root = Q * (Csample * (2 / b ^ 2) * P * l) := by
    dsimp only [sampledBound, Q, l]
    rw [← he]
    ring
  have hjt : jetBound = Q * (P * l) := by
    dsimp only [jetBound, Q, l, P]
    rw [pow_mul, Real.sq_sqrt (mul_nonneg hΓ hs)]
    ring
  have hst' : sampledBound * N root ≤ Q * (Csample * (2 / b ^ 2) * P * h) := by
    rw [hst]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity)) hQ
  have hjt' : jetBound ≤ Q * (P * h) := by
    rw [hjt]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hP) hQ
  unfold sourceRGLocalizedDatumBound
  rw [renormalizedExternalExtractionCost_eq_one, one_mul]
  have hcount : count = (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun v => d.degree v + 2 - d.retained v)) : ℝ) := by
    dsimp only [count, a, q]
    simp only [d.capacity]
  rw [← hcount]
  simp only [← d.length]
  apply div_le_div_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  calc
    _ ≤ 2 * (Q * ((4 * L + 2) * (2 / b ^ 2) * P * h) +
        Q * (Csample * (2 / b ^ 2) * P * h)) + Q * (P * h) := by
      rw [hct]
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hst') (by norm_num)) hjt'
    _ = _ := by
      dsimp only [Q, P, h]
      field_simp
      ring

end TiltedIsing.Impl.RG
