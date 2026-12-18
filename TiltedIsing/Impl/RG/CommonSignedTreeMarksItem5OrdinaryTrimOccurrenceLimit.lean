-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTrimExhaustion
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ExhaustionEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProbeMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PreparedInputLimit

import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedPretrim
import TiltedIsing.Impl.RG.JetKernelTruncation

/-! # Ordinary trim exhaustion on the original recursive occurrences -/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The ordinary centered field on a common cutoff is the signed sum
of its actual unchanged occurrences, including the prepared carry. -/
private theorem centeredOrdinaryField_enorm_le_cutoffMass
    (B : Item5PrimitivePrefix D) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (j : ℕ) (F : Item5Cutoff) (r : Item5OrdinaryRow) :
    ‖r.read ((B.centeredPrefix F.1 j).ordinaryField (j := j)
      (fun i => B.history i.val) (B.source j) (F.1.lattice j) (B.paired j))‖ₑ ≤
      (B.addressField j r.slot (B.addressRemainder j)).cutoffMass F (fun _ _ _ => 1) := by
  let A := B.addressField j r.slot (B.addressRemainder j)
  let earlier (p : Item5RemainderSlot) := (B.addressRemainder j p).restrict F
  have hread (p : Item5RemainderSlot) : (earlier p).value = p.read (B.centeredPrefix F.1 j) := by
    unfold earlier
    rw [B.restrict_addressRemainder hValid, B.value_expandRemainder F.1 hValid]
  have h : (A.restrict F).value =
      r.read ((B.centeredPrefix F.1 j).ordinaryField (j := j)
        (fun i => B.history i.val) (B.source j) (F.1.lattice j) (B.paired j)) := by
    unfold A
    rw [B.restrict_addressField, B.value_expandField F.1 j r.slot earlier hread]
    rfl
  rw [← h]
  change ‖∑ i ∈ A.select F, A.coefficient i‖ₑ ≤ _
  exact (enorm_sum_le _ _).trans_eq (by simp only [A, Item5AddressFamily.cutoffMass, mul_one])

/-- A uniform bound on the original ordinary field occurrences gives a
summable coefficient envelope in the sampler's incoming chart. The
incoming spatial rate and outgoing engineering scale agree with the
joined pretrim mass used by the ordinary induction. -/
theorem exists_centeredOrdinaryField_coefficientMass_majorant_of_cutoffMass
    (B : Item5PrimitivePrefix D) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (j : ℕ) (κ b : ℝ) (hκ : 0 ≤ κ) {cap : ENNReal} (hcap : cap < ⊤)
    (hmass : ∀ F : Item5Cutoff,
      Item5OrdinaryRow.mass (fun r =>
        (B.addressField j r.slot (B.addressRemainder j)).cutoffMass F (fun _ _ _ => 1))
        κ b (infraredScale D.shell j) (infraredScale D.shell (j + 1)) ≤ cap) :
    let t := infraredScale D.shell (j + 1)
    let U (F : Item5Cutoff) := (B.centeredPrefix F.1 j).ordinaryField (j := j)
      (fun i => B.history i.val) (B.source j) (F.1.lattice j) (B.paired j)
    ∃ M : (Σ n : ℕ, (Fin (n + 2) → JetLeg) × RGAnchoredPositionTuple (n + 1)) → ENNReal,
      (∑' i, M i) < ⊤ ∧ ∀ F i, (U F).coefficientNormMass (Real.sqrt 2 * κ) b t i ≤ M i := by
  intro t U
  let s := infraredScale D.shell j
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have ht : t = s / 2 := infraredScale_succ D.shell j
  let A (r : Item5OrdinaryRow) := B.addressField j r.slot (B.addressRemainder j)
  let J := Σ n : ℕ, (Fin (n + 2) → JetLeg) × RGAnchoredPositionTuple (n + 1)
  let row (F : Item5Cutoff) (_ : Unit) (i : J) :=
    let r : Item5OrdinaryRow := ⟨i.1 + 1, i.2⟩
    r.weight κ b s t * (A r).cutoffMass F (fun _ _ _ => 1)
  have hrow (F : Item5Cutoff) : (∑' i, row F () i) ≤ cap := by
    have h := hmass F
    unfold Item5OrdinaryRow.mass at h
    rw [ENNReal.tsum_sigma', tsum_eq_zero_add' ENNReal.summable] at h
    simp only [ite_true, Nat.succ_ne_zero, ite_false, tsum_zero, zero_add] at h
    rw [ENNReal.tsum_sigma']
    exact h
  have hmono {F G : Item5Cutoff} (hFG : F.Included G) (u : Unit) (i : J) :
      row F u i ≤ row G u i := by
    let r : Item5OrdinaryRow := ⟨i.1 + 1, i.2⟩
    apply mul_le_mul_right
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (B.nested_addressField j r.slot (B.nested_addressRemainder j) F G hFG) (fun _ _ _ => bot_le)
  obtain ⟨M, hM, hMcap⟩ := Env.iSup_cutoff row hmono
    (fun F => ⟨row F (), fun _ _ => le_rfl, hrow F⟩)
  refine ⟨M, hMcap.trans_lt hcap, fun F i => ?_⟩
  refine le_trans ?_ ((le_iSup (fun G => row G () i) F).trans (hM () i))
  let r : Item5OrdinaryRow := ⟨i.1 + 1, i.2⟩
  have hspace :
      jetPositionWeight (Real.sqrt 2 * κ) t i.2.2.val =
        jetPositionWeight κ s i.2.2.val := by
    unfold jetPositionWeight
    congr 1
    rw [ht, mul_comm (Real.sqrt 2) κ, mul_assoc,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2
    ring
  have hp := (diameter_weight_le_joined κ s hκ hs i.2.2.val)
  have hweight :
      ENNReal.ofReal (t ^ jetWordOrder i.2.1 * jetPositionWeight (Real.sqrt 2 * κ) t i.2.2.val) ≤
        ENNReal.ofReal (t ^ jetWordOrder i.2.1 *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s i.2.2.val))) := by
    rw [hspace]
    apply ENNReal.ofReal_le_ofReal
    have ht₀ : 0 ≤ t := ht.symm ▸ div_nonneg hs (by norm_num)
    exact mul_le_mul_of_nonneg_left hp (pow_nonneg ht₀ _)
  have hval := B.centeredOrdinaryField_enorm_le_cutoffMass hValid j F r
  unfold JetKernel.coefficientNormMass
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  change _ ≤ r.weight κ b s t * (A r).cutoffMass F (fun _ _ _ => 1)
  unfold Item5OrdinaryRow.weight
  simp only [r, Nat.cast_add, Nat.cast_one]
  rw [show (i.1 : ℝ) + 1 + 1 = (i.1 : ℝ) + 2 by ring]
  rw [mul_comm ‖(U F).value _ _ _‖ₑ, ← mul_assoc]
  exact mul_le_mul' (mul_le_mul_right hweight _) hval

/-- On either chart, convergence to the canonical untrimmed shell output
implies convergence of the next ordinary recursive remainder on the
original common cutoffs. The only domination input is the pretrim mass
of the original ordinary occurrences. -/
theorem tendsto_centeredOrdinary_succ_of_fieldLimit_and_cutoffMass
    (D : KernelChart) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ κ, 0 < κ → κ ≤ rate →
      ∀ j b, 1 ≤ b → ∀ (B : Item5PrimitivePrefix D) (cap : ENNReal), cap < ⊤ →
      let H : Hist j := fun i => B.history i.val
      let U (F : Item5Cutoff) := (B.centeredPrefix F.1 j).ordinaryField (j := j)
        H (B.source j) (F.1.lattice j) (B.paired j)
      let K := (jetKernelCanonicalIntegration (fun _ => B.paired j)).integration j
        (D.input H (B.ordinaryPrefix j))
      (∀ n l x, Tendsto (fun F => (U F).value n l x) Item5Cutoff.exhaustion
        (𝓝 (K.value n l x))) →
      (∀ F : Item5Cutoff,
        Item5OrdinaryRow.mass (fun r =>
          (B.addressField j r.slot (B.addressRemainder j)).cutoffMass F (fun _ _ _ => 1))
          κ b (infraredScale D.shell j) (infraredScale D.shell (j + 1)) ≤ cap) →
      ∀ n l x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 (j + 1)).ordinary.value n l x)
        Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder (j + 1)).value n l x)) := by
  obtain ⟨rate, hrate, hTrim⟩ := D.tendsto_item5FiniteOrdinaryTrim_of_coefficientMass hValid
  refine ⟨rate, hrate, ?_⟩
  intro κ hκ hκrate j b hb B cap hcap H U K hfield hmass n l x
  exact hTrim κ hκ hκrate j b hb U K hfield
    (B.exists_centeredOrdinaryField_coefficientMass_majorant_of_cutoffMass
      hValid j κ b hκ.le hcap hmass) n l x

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
