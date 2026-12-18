-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceReconstruction
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRemainderInitialization
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceExactRows
import Mathlib.Tactic

/-! # Absolute expansion in the centered source columns -/

public section

namespace TiltedIsing.Impl.RG

/-- The zero-jet subtraction commutes with the absolute weighted
coordinate expansion at each positive even degree. Thus the signed
centered input is the sum of individually centered columns. Its
zero-momentum contact is carried separately
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawMarginalRemainder_eq_centeredColumns_of_weightedCoordinates
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      U (2 * i.1 + 2) i.2.1 i.2.2)
    (k : ℕ) (α : Fin (2 * k + 2) → JetLeg) (x : Fin (2 * k + 2) → ℤ × ℤ) :
    let C (i : SourceRGRawSourceIndex) :=
      sourceRGRawMarginalRemainder (sourceRGRawWeightedCoordinateKernel κ ρ s i)
        (2 * k + 2) α x
    Summable (fun i => ‖v i * C i‖) ∧
    sourceRGRawMarginalRemainder U (2 * k + 2) α x = ∑' i, v i * C i := by
  classical
  intro C
  let X := Fin (2 * k + 2) → ℤ × ℤ
  let W := sourceRGRawWeightedCoordinateKernel κ ρ s
  let F (y : X) (i : SourceRGRawSourceIndex) := v i * W i (2 * k + 2) α y
  let R (y : X) := U (2 * k + 2) α y
  let idx (y : X) : SourceRGRawSourceIndex := ⟨k, α, y⟩
  have hsparse (y : X) (i : SourceRGRawSourceIndex) :
      F y i = if i = idx y then F y (idx y) else 0 := by
    by_cases hi : i = idx y
    · rw [hi, ite_eq_left rfl]
    · simp only [F, W, sourceRGRawWeightedCoordinateKernel_apply_even, ← show
        idx y = ⟨k, α, y⟩ from rfl, ite_eq_right hi, mul_zero]
  have hcenter (y : X) : F y (idx y) =
      if k + jetWordOrder α = 0 ∧ y = 0 then 0 else R y := by
    by_cases hy : k + jetWordOrder α = 0 ∧ y = 0
    · obtain ⟨hk, rfl⟩ := hy
      have hw : sourceRGRawAnchoredRemainderWeight 0 κ ρ s (idx 0) = 0 := by
        have hm : (∑ l : Fin (2 * k + 2), ‖rgIntegerDisplacement ((0 : X) l)‖) = 0 := by
          simp [X, rgIntegerDisplacement]
        unfold sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
        simp only [idx, hk, ite_true, hm, mul_zero, zero_mul]
      rw [ite_eq_left ⟨hk, rfl⟩]
      change v (idx 0) * sourceRGRawWeightedCoordinateKernel κ ρ s (idx 0) (2 * k + 2) α 0 = _
      rw [sourceRGRawWeightedCoordinateKernel_apply_even]
      simp only [idx, ite_true] at hw ⊢
      rw [hw, Complex.ofReal_zero, inv_zero, mul_zero]
    · rw [ite_eq_right hy]
      have h := (sourceRGRawRow_eq_columns_add_contact_of_weightedCoordinates hκ hρ hs U v hv k α y).2
      change R y = (∑' i, F y i) + (if k + jetWordOrder α = 0 ∧ y = 0 then
        _ else 0) at h
      simp only [ite_eq_right hy, add_zero] at h
      rw [tsum_congr (hsparse y), tsum_ite_eq] at h
      exact h.symm
  have hrow (y : X) : (∑' i, F y i) =
      if k + jetWordOrder α = 0 ∧ y = 0 then 0 else R y := by
    rw [tsum_congr (hsparse y), tsum_ite_eq, hcenter y]
  have hfs (y : X) : Summable (fun i => ‖F y i‖) :=
    (sourceRGRawRow_eq_columns_add_contact_of_weightedCoordinates hκ hρ hs U v hv k α y).1
  by_cases hx : k + jetWordOrder α = 0 ∧ x = 0
  · obtain ⟨hk, rfl⟩ := hx
    have hn : 2 * k + 2 = 2 := by omega
    have hjet : jetWordOrder α = 0 := by omega
    have hR : Summable (fun y => ‖R y‖) :=
      sourceRGRawRow_norm_summable_of_weightedCoordinates hκ hρ hs U v hv k α
    have hmass : Summable (fun z : X × SourceRGRawSourceIndex => ‖F z.1 z.2‖) := by
      apply (summable_prod_of_nonneg (fun z => norm_nonneg (F z.1 z.2))).mpr
      refine ⟨hfs, hR.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) ?_⟩
      intro y
      have he : (∑' i, ‖F y i‖) = ‖F y (idx y)‖ := by
        have ht (i : SourceRGRawSourceIndex) :
            ‖F y i‖ = if i = idx y then ‖F y (idx y)‖ else 0 := by
          rw [hsparse y i]
          split <;> simp
        rw [tsum_congr ht, tsum_ite_eq]
      rw [he, hcenter y]
      split
      · exact (norm_zero).trans_le (norm_nonneg _)
      · rfl
    have hmark (i : SourceRGRawSourceIndex) : v i * C i = -(∑' y, F y i) := by
      have hz : F 0 i = 0 := by simp only [hsparse 0 i, hcenter 0, hk, and_self, ite_true, ite_self]
      change v i * (W i (2 * k + 2) α 0 - (if 2 * k + 2 = 2 ∧ jetWordOrder α = 0 ∧ (0 : X) = 0 then
        ∑' y, W i (2 * k + 2) α y else 0)) = _
      simp only [hn, hjet, and_self, ite_true, mul_sub]
      change F 0 i - v i * (∑' y, W i (2 * k + 2) α y) = _
      rw [hz, zero_sub, ← tsum_mul_left]
    have hmass' : Summable (fun z : SourceRGRawSourceIndex × X => ‖F z.2 z.1‖) := hmass.prod_symm
    let A (i : SourceRGRawSourceIndex) := ∑' y, ‖F y i‖
    have hA : Summable A :=
      ((summable_prod_of_nonneg (fun z => norm_nonneg (F z.2 z.1))).mp hmass').2
    refine ⟨hA.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_), ?_⟩
    · rw [hmark, norm_neg]
      exact norm_tsum_le_tsum_norm (hmass'.prod_factor i)
    · have hswap : (∑' i, ∑' y, F y i) = ∑' y, ∑' i, F y i := by
        calc
          _ = ∑' z : SourceRGRawSourceIndex × X, F z.2 z.1 := hmass'.of_norm.tsum_prod.symm
          _ = ∑' z : X × SourceRGRawSourceIndex, F z.1 z.2 :=
            (Equiv.prodComm SourceRGRawSourceIndex X).tsum_eq
              (fun z : X × SourceRGRawSourceIndex => F z.1 z.2)
          _ = _ := hmass.of_norm.tsum_prod
      simp_rw [hmark]
      rw [tsum_neg, hswap]
      simp_rw [hrow, hk, true_and]
      let c (y : X) := if y = 0 then R 0 else 0
      have hc : Summable c := summable_of_ne_finset_zero (s := {0})
        (fun y hy => ite_eq_right (fun h => hy (Finset.mem_singleton.mpr h)))
      have he (y : X) : (if y = 0 then 0 else R y) = R y - c y := by
        by_cases hy : y = 0 <;> simp [c, hy]
      simp_rw [he]
      rw [hR.of_norm.tsum_sub hc, show (∑' y, c y) = R 0 from tsum_ite_eq _ _, neg_sub]
      simp only [R, sourceRGRawMarginalRemainder, hn, hjet, and_self, ite_true]
      rfl
  · have ht : ¬(2 * k + 2 = 2 ∧ jetWordOrder α = 0 ∧ x = 0) := by
      intro h
      exact hx ⟨by omega, h.2.2⟩
    have hcol (i : SourceRGRawSourceIndex) : v i * C i = F x i := by
      simp only [C, sourceRGRawMarginalRemainder, ite_eq_right ht, sub_zero, F, W]
    simp_rw [hcol]
    refine ⟨hfs x, ?_⟩
    simpa only [R, sourceRGRawMarginalRemainder, ite_eq_right ht, sub_zero,
      ite_eq_right hx] using (hrow x).symm

end TiltedIsing.Impl.RG
