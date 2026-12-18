-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineCoefficientTrim
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedPretrim

import TiltedIsing.Impl.RG.JetKernelRelativeMass
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import Mathlib.Tactic

/-! # Exterior averaging in the joined pre-trim norm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

private theorem joinedLength_relativePermute {n : ℕ} (s : ℝ)
    (π : Equiv.Perm (Fin (n + 1))) (x : RGAnchoredPositionTuple n) :
    wickSpatialLength (wickSpatialSites s (jetRelativePermute π x).val) =
      wickSpatialLength (wickSpatialSites s x.val) := by
  have hx : (jetRelativePermute π x).val =
      fun i => (x.val ∘ π) i + (-x.val (π 0)) := by
    funext i
    simp [jetRelativePermute, sub_eq_add_neg]
  rw [hx, wickSpatialLength_sites_translate]
  congr 1
  ext y
  simp only [wickSpatialSites, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ => ⟨π i, hi⟩, fun ⟨i, hi⟩ => ⟨π.symm i, by simpa⟩⟩

/-- Complete coefficient mass with independent spatial and retained-jet scales. -/
@[expose] noncomputable def joinedRelativeMass
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (κ s t : ℝ) (n : ℕ) : ENNReal :=
  ∑' a, ∑' x, ‖f n a x‖ₑ *
    ENNReal.ofReal (t ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val)))

private theorem joinedMass_permute
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (κ s t : ℝ) (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) :
    (∑' a : Fin (n + 1) → JetLeg, ∑' z : RGAnchoredPositionTuple n,
      ‖f n (a ∘ π) (jetRelativePermute π z)‖ₑ *
        ENNReal.ofReal (t ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val)))) =
      joinedRelativeMass f κ s t n := by
  have hh (a : Fin (n + 1) → JetLeg) :
      (∑' z : RGAnchoredPositionTuple n,
        ‖f n (a ∘ π) (jetRelativePermute π z)‖ₑ *
          ENNReal.ofReal (t ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val)))) =
      ∑' z : RGAnchoredPositionTuple n, ‖f n (a ∘ π) z‖ₑ *
        ENNReal.ofReal (t ^ jetWordOrder (a ∘ π) * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))) := by
    calc
      _ = ∑' z : RGAnchoredPositionTuple n,
          ‖f n (a ∘ π) (jetRelativePermute π z)‖ₑ * ENNReal.ofReal
            (t ^ jetWordOrder (a ∘ π) *
              Real.exp (κ * wickSpatialLength (wickSpatialSites s (jetRelativePermute π z).val))) := by
        apply tsum_congr
        intro z
        rw [jetWordOrder_comp, joinedLength_relativePermute]
      _ = _ := (jetRelativePermute π).tsum_eq
        (fun z => ‖f n (a ∘ π) z‖ₑ * ENNReal.ofReal
          (t ^ jetWordOrder (a ∘ π) * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))))
  simp_rw [hh]
  exact (jetOccurrencePermute (A := JetLeg) π).tsum_eq
    (fun a => ∑' z : RGAnchoredPositionTuple n, ‖f n a z‖ₑ *
      ENNReal.ofReal (t ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))))

/-- The exterior average retains the full joined weight. Re-anchoring
permutes the complete tuple, so the averaging factorial costs one. -/
theorem ofRelative_joinedMass_le (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (κ s t : ℝ) (n : ℕ) :
    (∑' a : Fin (n + 1) → JetLeg, ∑' z : RGAnchoredPositionTuple n,
      ‖(JetKernel.ofRelative p f).value (n + 1) a z.val‖ₑ *
        ENNReal.ofReal (t ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val)))) ≤
      joinedRelativeMass f κ s t n := by
  let c : ENNReal := ((n + 1).factorial : ENNReal)⁻¹
  let F := fun (π : Equiv.Perm (Fin (n + 1)))
      (a : Fin (n + 1) → JetLeg) (z : RGAnchoredPositionTuple n) =>
    ‖f n (a ∘ π) (jetRelativePermute π z)‖ₑ *
      ENNReal.ofReal (t ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val)))
  calc
    _ ≤ ∑' a : Fin (n + 1) → JetLeg, ∑' z : RGAnchoredPositionTuple n,
        c * ∑ π : Equiv.Perm (Fin (n + 1)), F π a z := by
      apply ENNReal.tsum_le_tsum
      intro a
      apply ENNReal.tsum_le_tsum
      intro z
      have hh := mul_le_mul_left (JetKernel.ofRelative_enorm_le p f n a z)
        (ENNReal.ofReal (t ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))))
      simpa only [F, c, mul_assoc, Finset.sum_mul] using hh
    _ = c * ∑ π : Equiv.Perm (Fin (n + 1)),
        ∑' a : Fin (n + 1) → JetLeg, ∑' z : RGAnchoredPositionTuple n, F π a z := by
      simp_rw [ENNReal.tsum_mul_left]
      congr 1
      calc
        _ = ∑' a : Fin (n + 1) → JetLeg,
            ∑' π : Equiv.Perm (Fin (n + 1)), ∑' z, F π a z := by
          apply tsum_congr
          intro a
          simpa only [tsum_fintype] using
            (ENNReal.tsum_comm (f := fun z π => F π a z))
        _ = _ := by
          simpa only [tsum_fintype] using
            (ENNReal.tsum_comm (f := fun a π => ∑' z, F π a z))
    _ = c * ∑ _π : Equiv.Perm (Fin (n + 1)), joinedRelativeMass f κ s t n := by
      congr 1
      apply Finset.sum_congr rfl
      intro π _
      exact joinedMass_permute f κ s t n π
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc]
      rw [ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp), one_mul]

/-- Alternating reassembly bounded by the pre-trim mass with current
spatial and next-shell engineering weights. -/
theorem ofRelative_joinedPretrim_le (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (κ b s : ℝ) (_hs : 0 ≤ s) :
    (wickJoinedReweight (JetKernel.ofRelative p f) κ s).pretrimNorm κ b s ≤
      ∑' n : ℕ, ENNReal.ofReal (b ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2)) *
        (((n + 2).factorial : ENNReal)⁻¹ * joinedRelativeMass f κ s (s / 2) (n + 1)) := by
  unfold JetKernel.pretrimNorm JetKernel.pretrimDegreeNorm
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_right
  apply mul_le_mul_right
  refine le_trans (le_of_eq ?_) (ofRelative_joinedMass_le p f κ s (s / 2) (n + 1))
  apply tsum_congr
  intro a
  rw [RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass _ _ 0]
  unfold RenormalizedCovariantKernel.anchorMass
  apply tsum_congr
  intro x
  simp only [JetKernel.sector, add_zero]
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  rw [← mul_assoc, mul_comm ‖_‖ ((s / 2) ^ jetWordOrder a), mul_assoc,
    wickJoinedReweight_norm_mul, mul_left_comm]

/-- A coefficient at one complete label and one original mark, restored
as a covariant alternating kernel. The caller supplies the signed field
and sibling factors. The exterior average is part of the kernel. -/
@[expose] noncomputable def wickMarkedCoefficientKernel
    (p : Fin 2 → ℝ × ℝ) {n : ℕ} (J : Fin (n + 1) → JetLeg)
    (c : ℂ) (F : RGAnchoredPositionTuple n → ℂ) : JetKernel p :=
  JetKernel.ofRelative p fun m a x =>
    (if h : m = n then h.symm ▸ (fun a' x' => if a' = J then c * F x' else 0) else fun _ _ => 0) a x

/-- The incoming spatial mass bounds the normalized alternating output
of each complete label. The field factorial is independent of the
permutation average, which has unit cost. -/
theorem wickMarkedCoefficientKernel_joinedPretrim_le
    (p : Fin 2 → ℝ × ℝ) {n : ℕ} (hn : 1 ≤ n) (J : Fin (n + 1) → JetLeg)
    (c : ℂ) (F : RGAnchoredPositionTuple n → ℂ) (κ b s : ℝ) (hb : 0 ≤ b) (hs : 0 < s) :
    (wickJoinedReweight (wickMarkedCoefficientKernel p J c F) κ s).pretrimNorm κ b s ≤
      ENNReal.ofReal (b ^ (n + 1) * (s / 2) ^ ((n + 1 : ℝ) / 2 - 2) *
        ‖c‖ / ((n + 1).factorial : ℝ) * (s / 2) ^ jetWordOrder J) *
      wickSineCompleteRetainedMass κ s F := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let f (l : ℕ) : (Fin (l + 1) → JetLeg) → RGAnchoredPositionTuple l → ℂ :=
    if h : l = m + 1 then h.symm ▸ (fun a x => if a = J then c * F x else 0) else fun _ _ => 0
  have hK : wickMarkedCoefficientKernel p J c F = JetKernel.ofRelative p f := by
    unfold wickMarkedCoefficientKernel
    rfl
  rw [hK]
  apply (ofRelative_joinedPretrim_le p f κ b s hs.le).trans
  have hz (l : ℕ) (hl : l ≠ m) : joinedRelativeMass f κ s (s / 2) (l + 1) = 0 := by
    simp [joinedRelativeMass, f, hl]
  rw [tsum_eq_single m (fun l hl => by rw [hz l hl, mul_zero, mul_zero])]
  have hJ : joinedRelativeMass f κ s (s / 2) (m + 1) =
      (ENNReal.ofReal ‖c‖ * ENNReal.ofReal ((s / 2) ^ jetWordOrder J)) *
        wickSineCompleteRetainedMass κ s F := by
    unfold joinedRelativeMass
    rw [tsum_eq_single J]
    · unfold wickSineCompleteRetainedMass
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro x
      simp only [f, dite_eq_left rfl, ite_true, ← ofReal_norm, norm_mul]
      rw [ENNReal.ofReal_mul (pow_nonneg (by positivity) _),
        ENNReal.ofReal_mul (norm_nonneg c)]
      ac_rfl
    · intro a ha
      simp [f, ha]
  rw [hJ]
  have hfac : (((m + 2).factorial : ℕ) : ENNReal)⁻¹ =
      ENNReal.ofReal (((m + 2).factorial : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  rw [hfac]
  have hW : 0 ≤ b ^ (m + 2) * (s / 2) ^ ((m + 2 : ℝ) / 2 - 2) := by positivity
  have hf : 0 ≤ ((m + 2).factorial : ℝ)⁻¹ := by positivity
  have hc : 0 ≤ ‖c‖ := norm_nonneg _
  have hscalar :
      ENNReal.ofReal (b ^ (m + 2) * (s / 2) ^ ((m + 2 : ℝ) / 2 - 2)) *
          (ENNReal.ofReal (((m + 2).factorial : ℝ)⁻¹) *
            (ENNReal.ofReal ‖c‖ * ENNReal.ofReal ((s / 2) ^ jetWordOrder J))) =
        ENNReal.ofReal (b ^ (m + 1 + 1) * (s / 2) ^ ((m + 1 + 1 : ℝ) / 2 - 2) *
          ‖c‖ / ((m + 1 + 1).factorial : ℝ) * (s / 2) ^ jetWordOrder J) := by
    rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hf, ← ENNReal.ofReal_mul hW]
    congr 1
    rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]
    change _ = b ^ (m + 2) * (s / 2) ^ ((m + 2 : ℝ) / 2 - 2) *
      ‖c‖ / ((m + 2).factorial : ℝ) * (s / 2) ^ jetWordOrder J
    ring
  push_cast
  simpa only [← mul_assoc] using (mul_le_mul_left hscalar.le (wickSineCompleteRetainedMass κ s F))

end TiltedIsing.Impl.RG.Packet3
