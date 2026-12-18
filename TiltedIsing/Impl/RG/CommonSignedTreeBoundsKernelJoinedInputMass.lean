-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedPrimitive
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedEndpoint

import TiltedIsing.Impl.RG.JetKernelTruncation
public import TiltedIsing.Impl.RG.JetKernelOneStepColorUnitData
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import Mathlib.Tactic

/-! # Exact input-degree and color masses in the joined spatial weight -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators InnerProductSpace

/-- The ratio of spatial weights, used to transfer the existing disjoint
color partition to joined input masses. The ratio is symmetric in all
sites and invariant under their common translation. -/
@[expose] noncomputable def wickJoinedReweight {p} (K : JetKernel p) (κ s : ℝ) :
    JetKernel p where
  value n a x :=
    (↑(Real.exp (κ * wickSpatialLength (wickSpatialSites s x)) / jetPositionWeight κ s x) : ℂ) *
      K.value n a x
  antisymmetric n a x π := by
    have hx : wickSpatialSites s (x ∘ π) = wickSpatialSites s x := by
      ext y
      simp only [wickSpatialSites, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨π i, hi⟩, fun ⟨i, hi⟩ => ⟨π.symm i, by simpa⟩⟩
    rw [hx, show jetPositionWeight κ s (x ∘ π) = jetPositionWeight κ s x by
      simp only [jetPositionWeight, jetPositionDiameter_permute], K.antisymmetric]
    ac_rfl
  support n a hn x := by rw [K.support n a hn x, mul_zero]
  translate n a x t := by
    rw [wickSpatialLength_sites_translate, show
      jetPositionWeight κ s (fun i => x i + t) = jetPositionWeight κ s x by
        simp only [jetPositionWeight, jetPositionDiameter_translate], K.translate, mul_assoc]

/-- Multiplication by the original spatial weight exactly converts the
coefficient mass of the auxiliary kernel to the joined mass. -/
theorem wickJoinedReweight_norm_mul {p} (K : JetKernel p) (κ s : ℝ)
    {n : ℕ} (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    ‖(wickJoinedReweight K κ s).value n a x‖ * jetPositionWeight κ s x =
      ‖K.value n a x‖ * Real.exp (κ * wickSpatialLength (wickSpatialSites s x)) := by
  have hpos : 0 < jetPositionWeight κ s x := Real.exp_pos _
  simp only [wickJoinedReweight, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) hpos.le)]
  rw [mul_right_comm, div_mul_cancel₀ _ hpos.ne', mul_comm]

/-- The dimensionless norm of the auxiliary reweighting is the original
joined norm, degree by degree and with the unchanged field factorial. -/
theorem wickJoinedReweight_normAt {p} (K : JetKernel p) (κ b s : ℝ) (hs : 0 ≤ s) :
    (wickJoinedReweight K κ s).normAt κ b s = wickJoinedNormAt K κ b s := by
  unfold JetKernel.normAt JetKernel.degreeNorm wickJoinedNormAt
  apply tsum_congr
  intro n
  rw [← mul_assoc]
  congr 1
  apply tsum_congr
  intro a
  rw [(wickJoinedReweight K κ s).sectorNorm_eq_at κ s (n + 1) a 0]
  apply tsum_congr
  intro x
  simp only [add_zero, ← ofReal_norm]
  rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hs _) (Real.exp_nonneg _))]
  congr 1
  change ‖(wickJoinedReweight K κ s).value (n + 2) a x.val‖ *
    (s ^ jetWordOrder a * jetPositionWeight κ s x.val) = _
  rw [mul_left_comm, wickJoinedReweight_norm_mul]
  ring

private theorem wickJoinedInput_point {p} (K : JetKernel p) (κ s : ℝ) (c : ℂ)
    {n : ℕ} (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (mask : (Fin n → JetLeg) → Prop) :
    wickJoinedWeight κ s x * ‖if mask a then c * (K.rescaleJets s).value n a x else 0‖ =
      ((s ^ 2)⁻¹ * jetPositionWeight κ s x) *
        ‖if mask a then c * ((wickJoinedReweight K κ s).rescaleJets s).value n a x else 0‖ := by
  classical
  by_cases hm : mask a
  · simp only [if_pos hm, wickJoinedWeight, JetKernel.rescaleJets, norm_mul]
    have h := wickJoinedReweight_norm_mul K κ s a x
    rw [show ((s ^ 2)⁻¹ * jetPositionWeight κ s x) *
        (‖c‖ * (‖(s : ℂ) ^ jetWordOrder a‖ * ‖(wickJoinedReweight K κ s).value n a x‖)) =
        ((s ^ 2)⁻¹ * ‖c‖ * ‖(s : ℂ) ^ jetWordOrder a‖) *
          (‖(wickJoinedReweight K κ s).value n a x‖ * jetPositionWeight κ s x) by ring, h]
    ring
  · simp [hm]

/-- For each complete input word, canonical masked summability and its
exact color mass transfer to the joined weight at the original pivot.
The auxiliary kernel is used only to evaluate the positive input mass. -/
theorem wickJoinedInput_masked_joint_of_length {p} (K : JetKernel p)
    (κ b s : ℝ) (hb : 0 < b) (hs : 0 < s) (hK : wickJoinedNormAt K κ b s < ⊤)
    (n k : ℕ) (hlen : n = k + 2) (pivot : Fin n) (c : ℂ)
    (mask : (Fin n → JetLeg) → Prop) :
    let F (y : {y : Fin n → JetLeg × (ℤ × ℤ) // (y pivot).2 = 0}) :=
      wickJoinedWeight κ s (fun j => (y.val j).2) *
        ‖if mask (fun j => (y.val j).1) then
          c * (K.rescaleJets s).value n (fun j => (y.val j).1) (fun j => (y.val j).2) else 0‖
    Summable F ∧ (∑' y, F y) =
      (n.factorial : ℝ) *
        (((s ^ 2)⁻¹ * ‖c‖) *
          ((wickJoinedReweight K κ s).maskedDegreeNorm κ s k
            (fun α => mask (fun j => α (Fin.cast hlen j)))).toReal) := by
  classical
  intro F
  let L := wickJoinedReweight K κ s
  have hL : L.FiniteAt κ b s := by
    change (wickJoinedReweight K κ s).normAt κ b s < ⊤
    rwa [wickJoinedReweight_normAt K κ b s hs.le]
  have he (y : {y : Fin n → JetLeg × (ℤ × ℤ) // (y pivot).2 = 0}) :=
    wickJoinedInput_point K κ s c (fun j => (y.val j).1) (fun j => (y.val j).2) mask
  simp_rw [F, he]
  obtain ⟨hS, hM⟩ := hL.masked_joint_of_length hb hs n k hlen pivot c mask
  refine ⟨hS, ?_⟩
  rw [hM]
  ring

/-- Actual canonical shell data with its joined input mass, ready for
the same color partition and selected-tree assignment count. -/
@[expose] noncomputable def JetKernelOneStepColorDatum.joinedUnitData
    {p} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) {g : JetKernelOneStepPairingData p}
    {κ b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hb : 0 < b) (hκ : 0 ≤ κ)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, wickJoinedNormAt (K i) κ b s < ⊤)
    (c : Fin (r + 1) → ℂ) :
    letI shellNormedGroup := S.normedGroup
    letI shellInnerSpace := S.innerSpace
    JetKernelOneStepNormData JetLeg (ℤ × ℤ) S.gramSpace
      (fun i => d.degree i + 2) d.retained
      (d.inputMass (fun i => wickJoinedReweight (K i) κ s) κ s c) (c₁ / cΓ) := by
  letI shellNormedGroup := S.normedGroup
  letI shellInnerSpace := S.innerSpace
  let pin : Fin d.external := ⟨0, by have h := d.nonconstant; change 2 ≤ d.external at h; omega⟩
  let root := (d.retained_pivot_exists pin).choose
  let pivot := (d.retained_pivot_exists pin).choose_spec.choose
  have hpivot := (d.retained_pivot_exists pin).choose_spec.choose_spec
  have hgram := jetKernelOneStep_unit_gram s cΓ S.scale_pos S.gram_pos g.value
    S.left S.right S.gram S.left_bound S.right_bound
  have hline := jetKernelOneStep_unit_line g.value _ s c₁ cΓ S.scale_pos S.gram_pos
    S.line_summable S.line_bound
  have ht (t : ℤ × ℤ) (l m : JetLeg × (ℤ × ℤ)) :
      jetKernelOneStepUnitPairing s cΓ g.value (l.1, l.2 + t) (m.1, m.2 + t) =
        jetKernelOneStepUnitPairing s cΓ g.value l m := by
    simp only [jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, g.translate]
  refine wickJoinedPrimitiveData d.family (fun i => d.degree i + 2) d.retained
    (d.inputMass (fun i => wickJoinedReweight (K i) κ s) κ s c) d.length
    (fun i => (d.length i).symm ▸ d.even i) d.external_eq d.capacity _ ht _ _
    hgram.1 hgram.2.1 hgram.2.2 κ s (c₁ / cΓ) hκ S.scale_pos
    (fun l m => (hline l m).1) (fun l m => (hline l m).2) d.mask
    (fun i => ((K i).rescaleJets s).smul (c i)) pin root pivot hpivot ?_ ?_
  · intro i
    exact (wickJoinedInput_masked_joint_of_length (K i) κ b s hb S.scale_pos (hK i)
      _ _ (d.length i) (pivot i) (c i) (d.mask i)).1
  · intro i
    have hi := (wickJoinedInput_masked_joint_of_length (K i) κ b s hb S.scale_pos (hK i)
      _ _ (d.length i) (pivot i) (c i) (d.mask i)).2
    rw [← d.length]
    exact hi.le

end TiltedIsing.Impl.RG.Packet3
