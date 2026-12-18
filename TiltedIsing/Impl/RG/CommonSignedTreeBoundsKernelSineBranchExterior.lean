-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickExteriorMass
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedOutputMass

import Mathlib.Tactic

/-! # Exterior average and normalized positive pre-trim masses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

private theorem sineBranch_pretrim_mass_eq {p : Fin 2 → ℝ × ℝ}
    {n : ℕ} (J : JetKernel p) (r : ℕ) (κ b s : ℝ) (ζ : ℂ) (hb : 0 < b) (hs : 0 < s)
    (hj : ∀ k, k ≠ n + 2 → ∀ a x, J.value k a x = 0) :
    let N := (n + 1) + 1
    let C := (J.smul (r.factorial : ℂ)⁻¹).normalize ζ
    let G := J.rescaleJets s
    (wickJoinedReweight C κ s).pretrimNorm κ b s =
      ENNReal.ofReal (b ^ N * (s / 2) ^ ((N : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ (N / 2)‖ *
        ‖(r.factorial : ℂ)⁻¹‖ / (N.factorial : ℝ)) *
        ∑' a : Fin N → JetLeg, ∑' x : RGAnchoredPositionTuple (n + 1),
          ‖G.value N a x.val‖ₑ * ENNReal.ofReal
            ((1 / 2 : ℝ) ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) := by
  intro N C G
  have hother (k : ℕ) (hk : k ≠ n + 2) (a : Fin k → JetLeg) (x : Fin k → Pt) :
      (wickJoinedReweight C κ s).value k a x = 0 := by
    simp only [C, wickJoinedReweight, JetKernel.normalize, JetKernel.smul, hj k hk a x, mul_zero]
  rw [JetKernel.pretrimNorm_eq_of_singleDegree _ κ b s n hother]
  unfold JetKernel.pretrimDegreeNorm
  simp only [RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass _ _ 0]
  unfold RenormalizedCovariantKernel.anchorMass
  have hf : ((n + 2).factorial : ENNReal)⁻¹ =
      ENNReal.ofReal ((N.factorial : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  rw [hf, ← mul_assoc]
  simp only [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro a
  apply tsum_congr
  intro x
  simp only [JetKernel.sector, add_zero, ← ofReal_norm]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ b ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2)),
    ← ENNReal.ofReal_mul (by positivity)]
  rw [← ENNReal.ofReal_mul (norm_nonneg (G.value _ _ _)), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_left_comm ‖(wickJoinedReweight C κ s).value _ a x.val‖, wickJoinedReweight_norm_mul]
  simp only [C, G, N, JetKernel.normalize, JetKernel.smul, JetKernel.rescaleJets, norm_mul,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_pow, one_pow, inv_pow, Nat.cast_add]
  ring

private theorem sineBranch_completeLabelSum {H : Type} [Fintype H]
    {w n : ℕ} (U : H → (Fin (w + (n + 1)) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (κ s : ℝ) :
    (∑' a : Fin (n + 1) → JetLeg, ∑' x : RGAnchoredPositionTuple n,
      (∑ h, ∑ α : Fin w → JetLeg, ‖U h (Fin.append α a) x‖ₑ) *
        ENNReal.ofReal ((1 / 2 : ℝ) ^ jetWordOrder a *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val)))) ≤
      ∑ h, ∑ α, wickSineCompleteRetainedMass κ s (U h α) := by
  let B (h : H)
      (α : Fin (w + (n + 1)) → JetLeg) := wickSineCompleteRetainedMass κ s
        (U h α)
  have hdrop (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :
      ENNReal.ofReal ((1 / 2 : ℝ) ^ jetWordOrder a *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) ≤
        ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) :=
    ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (Real.exp_nonneg _)
      (pow_le_one₀ (by norm_num) (by norm_num)))
  let P (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) (h : H)
      (α : Fin w → JetLeg) :=
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) *
      ‖U h (Fin.append α a) x‖ₑ
  calc
    _ ≤ ∑' a : Fin (n + 1) → JetLeg, ∑' x : RGAnchoredPositionTuple n,
        (∑ h : H, ∑ α : Fin w → JetLeg,
          ‖U h (Fin.append α a) x‖ₑ) *
        ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) :=
      ENNReal.tsum_le_tsum (fun a => ENNReal.tsum_le_tsum (fun x => mul_le_mul_right (hdrop a x) _))
    _ = ∑' a, ∑' x, ∑' h, ∑' α, P a x h α := by
      apply tsum_congr
      intro a
      apply tsum_congr
      intro x
      simp only [tsum_fintype, P, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro α _
      exact mul_comm _ _
    _ = ∑' a, ∑' h, ∑' x, ∑' α, P a x h α := by
      apply tsum_congr
      intro a
      exact ENNReal.tsum_comm
    _ = ∑' h, ∑' a, ∑' x, ∑' α, P a x h α := ENNReal.tsum_comm
    _ = ∑' h, ∑' a, ∑' α, ∑' x, P a x h α := by
      apply tsum_congr
      intro h
      apply tsum_congr
      intro a
      exact ENNReal.tsum_comm
    _ = ∑ h, ∑' a : Fin (n + 1) → JetLeg, ∑ α : Fin w → JetLeg, B h (Fin.append α a) := by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro h _
      apply tsum_congr
      intro a
      rw [tsum_fintype]
      rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      rw [tsum_fintype, Finset.sum_comm]
      let e : ((Fin w → JetLeg) × (Fin (n + 1) → JetLeg)) ≃ (Fin (w + (n + 1)) → JetLeg) :=
        { toFun := fun u => Fin.append u.1 u.2
          invFun := fun α => (α ∘ Fin.castAdd (n + 1), α ∘ Fin.natAdd w)
          left_inv := fun u => Prod.ext (funext fun _ => Fin.append_left _ _ _)
            (funext fun _ => Fin.append_right _ _ _)
          right_inv := fun α => funext fun i => Fin.addCases
            (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i }
      exact (Fintype.sum_prod_type' (fun α a => B h (Fin.append α a))).symm.trans
        (e.sum_comp (B h))

/-- The exterior average preserves the incoming joined spatial weight.
The actual output norm is bounded by the complete-label and history
sum, before degree and occurrence counting. -/
theorem sineBranch_pretrim_le_completeLabelSum_of_finite {p : Fin 2 → ℝ × ℝ}
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + ((n + 1) + 1)))
    {g : JetKernelOneStepPairingData p} {η κ b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g η s c₁ cΓ)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p)
    (hκ : 0 ≤ κ) (hb : 0 < b) (hK : ∀ i, (K i).FiniteAt κ b s)
    (hdeg : ∀ i, 2 ≤ (d.words i).length) (heven : ∀ i, Even (d.words i).length)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin ((n + 1) + 1)))
    (ζ : ℂ) :
    let N := (n + 1) + 1
    let C := ((JetKernel.oneStepMaskedContraction g d (by omega) heven mask K).smul
      ((r + 1).factorial : ℂ)⁻¹).normalize ζ
    let W := b ^ N * (s / 2) ^ ((N : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ (N / 2)‖ *
      ‖((r + 1).factorial : ℂ)⁻¹‖ * (‖jetKernelOneStepDatumNormalization d‖ / (N.factorial : ℝ))
    (wickJoinedReweight C κ s).pretrimNorm κ b s ≤
      ENNReal.ofReal W * ∑ h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex,
        ∑ α, wickSineCompleteRetainedMass κ s (wickSineCompleteCoefficient d h g s mask K α) := by
  intro N C W
  let J := JetKernel.oneStepMaskedContraction g d (by omega) heven mask K
  let G := J.rescaleJets s
  have hE := sineBranch_pretrim_mass_eq J (r + 1) κ b s ζ hb S.scale_pos (n := n) (by
    intro k hk a x
    simp only [J, JetKernel.oneStepMaskedContraction, JetKernel.oneStepSector, dite_eq_right hk])
  change (wickJoinedReweight C κ s).pretrimNorm κ b s = _ at hE
  have hmass := oneStepMaskedContraction_rescaled_joinedMass_le_sineCompleteCoefficients_of_finiteAt d
    S mask K hκ hb hK hdeg heven (by omega) root pivot hpin κ s (1 / 2)
  rw [hE]
  refine (mul_le_mul_right hmass _).trans ?_
  have hfactor :
      ENNReal.ofReal (b ^ N * (s / 2) ^ ((N : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ (N / 2)‖ *
        ‖((r + 1).factorial : ℂ)⁻¹‖ / (N.factorial : ℝ)) *
        ‖jetKernelOneStepDatumNormalization d‖ₑ = ENNReal.ofReal W := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul
      (show 0 ≤ b ^ N * (s / 2) ^ ((N : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ (N / 2)‖ *
        ‖((r + 1).factorial : ℂ)⁻¹‖ / (N.factorial : ℝ) by
          have hs := S.scale_pos
          positivity)]
    congr 1
    unfold W
    ring
  rw [← mul_assoc, hfactor]
  apply mul_le_mul_right
  exact sineBranch_completeLabelSum (wickSineCompleteCoefficient d · g s mask K) κ s

end TiltedIsing.Impl.RG.Packet3
