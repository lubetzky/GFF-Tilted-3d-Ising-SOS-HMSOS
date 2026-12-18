-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ExteriorFieldLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTrimOccurrenceLimit

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFieldRecenter
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryAddressMass

/-! # The ordinary production step on the original common cutoffs -/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- At any retained ordinary coefficient, the original joined field mass
bounds its complete Wick occurrence sum uniformly over the cutoffs.
Recentering only moves the external origin. -/
private theorem exists_ordinaryFieldRows_cutoffMass_le_of_pretrimMass
    (B : Item5PrimitivePrefix D) (j n : ℕ) (a : Fin (n + 2) → JetLeg)
    (x : Fin (n + 2) → Pt) (κ b : ℝ) (hb : 0 < b)
    {cap : ENNReal} (hcap : cap < ⊤)
    (hmass : ∀ F : Item5Cutoff,
      Item5OrdinaryRow.mass (fun r =>
        (B.addressField j r.slot (B.addressRemainder j)).cutoffMass F (fun _ _ _ => 1))
        κ b (infraredScale D.shell j) (infraredScale D.shell (j + 1)) ≤ cap) :
    ∃ K : ENNReal, K < ⊤ ∧ ∀ F : Item5Cutoff,
      (B.addressFieldRows j ⟨[], n + 2, a, x⟩ (B.addressRemainder j)).cutoffMass F
        (fun _ _ _ => 1) ≤ K := by
  classical
  let y := fun i => x i - x 0
  let r : Item5OrdinaryRow := ⟨n + 1, a, ⟨y, sub_self _⟩⟩
  let s := infraredScale D.shell j
  let t := infraredScale D.shell (j + 1)
  let g := r.weight κ b s t
  let A := B.addressRemainder j
  let w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal := fun _ _ _ => 1
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hg : g ≠ 0 := by
    unfold g Item5OrdinaryRow.weight
    apply mul_ne_zero (mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ?_)
      (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hg' : g ≠ ⊤ := (r.weight_lt_top κ b s t).ne
  refine ⟨g⁻¹ * cap, ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hg)) hcap,
    fun F => ?_⟩
  have hq := (ENNReal.le_tsum (f := fun u : Item5OrdinaryRow =>
    if u.1 = 0 then 0 else u.weight κ b s t * (B.addressField j u.slot A).cutoffMass F w) r).trans
      (hmass F)
  have hr : r.1 ≠ 0 := Nat.succ_ne_zero _
  rw [ite_eq_right hr] at hq
  have hwick : (B.addressFieldRows j r.slot A).cutoffMass F w ≤
      (B.addressField j r.slot A).cutoffMass F w := by
    rw [addressField, Item5AddressFamily.cutoffMass_bind, Fintype.sum_bool]
    exact le_add_of_nonneg_right zero_le
  have hx : (fun i => y i + x 0) = x := funext fun i => sub_add_cancel (x i) (x 0)
  have he := B.addressFieldRows_ordinary_recenter j A F w a y (x 0)
  rw [hx] at he
  change (B.addressFieldRows j ⟨[], n + 2, a, x⟩ A).cutoffMass F w ≤ g⁻¹ * cap
  rw [he]
  have hp := mul_le_mul_right ((mul_le_mul_right hwick g).trans hq) g⁻¹
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hg hg', one_mul] at hp

/-- With the signed centered production read identified at every
ordinary coefficient, the same recursive shell advances the ordinary
exhaustion. Its mass hypothesis uses the whole original field family
and controls both the fixed-coordinate Wick sums and the moving trim. -/
theorem tendsto_centeredOrdinary_succ_of_centeredFieldLimit_eq
    (D : KernelChart) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ κ, 0 < κ → κ ≤ rate →
      ∀ j b, 1 ≤ b → ∀ (B : Item5PrimitivePrefix D) (cap : ENNReal), cap < ⊤ →
      let H : Hist j := fun i => B.history i.val
      let K := (jetKernelCanonicalIntegration (fun _ => B.paired j)).integration j
        (D.input H (B.ordinaryPrefix j))
      (∀ n l x, B.centeredFieldLimit j ⟨[], n + 2, l, x⟩ = K.value (n + 2) l x) →
      (∀ F : Item5Cutoff,
        Item5OrdinaryRow.mass (fun r =>
          (B.addressField j r.slot (B.addressRemainder j)).cutoffMass F (fun _ _ _ => 1))
          κ b (infraredScale D.shell j) (infraredScale D.shell (j + 1)) ≤ cap) →
      (∀ n l x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value n l x)
        Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value n l x))) →
      (∀ f n l x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f n l x)
        Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f n l x))) →
      ∀ n l x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 (j + 1)).ordinary.value n l x)
        Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder (j + 1)).value n l x)) := by
  obtain ⟨rate, hrate, hTrim⟩ := tendsto_centeredOrdinary_succ_of_fieldLimit_and_cutoffMass D hValid
  refine ⟨rate, hrate, ?_⟩
  intro κ hκ hκrate j b hb B cap hcap H K hident hmass ho hs
  refine hTrim κ hκ hκrate j b hb B cap hcap ?_ hmass
  intro n a x
  rcases n with _ | _ | n
  · have hz (A : JetKernel D.p) : A.value 0 a x = 0 := A.support 0 a (by omega) x
    simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ)))
  · have hz (A : JetKernel D.p) : A.value 1 a x = 0 := A.support 1 a (by omega) x
    simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ)))
  · obtain ⟨C, hC, hF⟩ := B.exists_ordinaryFieldRows_cutoffMass_le_of_pretrimMass
      j n a x κ b (zero_lt_one.trans_le hb) hcap hmass
    have h := B.tendsto_untrimmed_of_cutoffMass_and_predecessorLimits
      hValid j ⟨[], n + 2, a, x⟩ (by change n + 2 ≠ 0; omega) hC hF ho hs
    rw [hident n a x] at h
    exact h

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
