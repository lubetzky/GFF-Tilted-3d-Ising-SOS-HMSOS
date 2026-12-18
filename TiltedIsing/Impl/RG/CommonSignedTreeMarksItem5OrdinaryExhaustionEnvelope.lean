-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ExhaustionEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryChronologicalMemory
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PreparedInputLimit

import Mathlib.Tactic

/-! # Ordinary summable domination on the common exhaustion -/

public section

open Filter Topology
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- All supported ordinary remainder rows on every cutoff share one
summable positive bound. The bound is on the actual absolute occurrence
mass, so it also controls the signed moving coefficients. -/
theorem ordinaryRemainder_env_exhaustion_of_cutoffMass {D : KernelChart}
    (B : Item5PrimitivePrefix D) (j : ℕ) (κ b τ : ℝ) {cap : ENNReal}
    (hcap : ∀ F : Item5Cutoff,
      let s := infraredScale D.shell j
      Item5OrdinaryRow.mass (fun r =>
        (B.addressRemainder j r.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True))) κ b s s ≤ cap) :
    let s := infraredScale D.shell j
    let w := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    Env (fun (_ : Unit) (r : Item5OrdinaryRow) => ⨆ F : Item5Cutoff,
      if r.1 = 0 then 0 else r.weight κ b s s * (B.addressRemainder j r.slot).cutoffMass F w) cap := by
  intro s w
  let row (F : Item5Cutoff) (_ : Unit) (r : Item5OrdinaryRow) :=
    if r.1 = 0 then 0 else r.weight κ b s s * (B.addressRemainder j r.slot).cutoffMass F w
  refine Env.iSup_cutoff row (fun {F G} hFG _ r => ?_) (fun F => ⟨row F (), fun _ _ => le_rfl, hcap F⟩)
  unfold row
  split
  · exact le_rfl
  · apply mul_le_mul_right
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (B.nested_addressRemainder j r.slot F G hFG) fun _ _ _ => bot_le

/-- At every field degree of at least two, cutoff exhaustion gives an
absolutely summable ordinary address series. This is the preparatory
limit on the same cutoff filter used for the production identification. -/
theorem ordinaryRemainder_tendsto_addressSum_of_cutoffMass {D : KernelChart}
    (B : Item5PrimitivePrefix D) (j n : ℕ) (hn : n ≠ 0) (l : Fin (n + 1) → JetLeg)
    (x : Fin (n + 1) → Pt) (κ b τ : ℝ) (hb : 0 < b) (hτ : 0 ≤ τ)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) {cap : ENNReal} (hfin : cap < ⊤)
    (hcap : ∀ F : Item5Cutoff,
      let s := infraredScale D.shell j
      Item5OrdinaryRow.mass (fun r =>
        (B.addressRemainder j r.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True))) κ b s s ≤ cap) :
    let A := B.addressRemainder j ⟨[], n + 1, l, x⟩
    Summable (fun i : A.Supported => ‖A.coefficient i.val‖) ∧
    Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value (n + 1) l x)
      Item5Cutoff.exhaustion (𝓝 (∑' i : A.Supported, A.coefficient i.val)) := by
  intro A
  let r : Item5OrdinaryRow := ⟨n, l, ⟨fun i => x i - x 0, sub_self _⟩⟩
  let s := infraredScale D.shell j
  let w := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
  let g := r.weight κ b s s
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hg : g ≠ 0 := by
    unfold g Item5OrdinaryRow.weight
    apply mul_ne_zero (mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ?_)
      (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hgfin : g ≠ ⊤ := (r.weight_lt_top κ b s s).ne
  have hAll (F : Item5Cutoff) : g * A.cutoffMass F w ≤ cap := by
    have h := B.addressRemainder_ordinary_eq_pinned j F τ (fun _ => True) l x
    change A.cutoffMass F w = (B.addressRemainder j r.slot).cutoffMass F w at h
    rw [h]
    have hterm := ENNReal.le_tsum (f := fun u : Item5OrdinaryRow =>
      if u.1 = 0 then 0 else u.weight κ b s s * (B.addressRemainder j u.slot).cutoffMass F w) r
    have hr : r.1 ≠ 0 := hn
    rw [ite_eq_right hr] at hterm
    exact hterm.trans (hcap F)
  have hw tags lines edges : 1 ≤ w tags lines edges := by
    simp only [w, Item5AddressFamily.allSegmentsWeight, ite_eq_left trivial]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hτ
      (add_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
        (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))))
  have hbound (F : Item5Cutoff) : ∑ i ∈ A.select F, ‖A.coefficient i‖ ≤ (g⁻¹ * cap).toReal := by
    have hsum : ENNReal.ofReal (∑ i ∈ A.select F, ‖A.coefficient i‖) ≤ A.cutoffMass F w := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      exact Finset.sum_le_sum (fun i _ => by
        rw [ofReal_norm]
        exact le_mul_of_one_le_right' (hw _ _ _))
    have hdiv : A.cutoffMass F w ≤ g⁻¹ * cap := by
      have hh := mul_le_mul_right (hAll F) g⁻¹
      rwa [← mul_assoc, ENNReal.inv_mul_cancel hg hgfin, one_mul] at hh
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      ((hsum.trans hdiv).trans_eq
        (ENNReal.ofReal_toReal (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hg)) hfin).ne).symm)
  have hA := B.nested_addressRemainder j ⟨[], n + 1, l, x⟩
  have hsum := A.summable_of_bounded_cutoffs hA hbound
  refine ⟨hsum.norm, ?_⟩
  have hValue (F : Item5Cutoff) : (A.restrict F).value =
      (B.centeredPrefix F.1 j).ordinary.value (n + 1) l x := by
    unfold A
    rw [B.restrict_addressRemainder hValid, B.value_expandRemainder F.1 hValid]
    rfl
  simp_rw [← hValue, ← A.sum_supportedWindow]
  exact hsum.hasSum.comp (A.tendsto_supportedWindow hA)

/-- The empty-word production field is the ordinary canonical Gaussian
step with the prescribed pairing of this shell. The equality applies to
the independent pairing table and to every mixed chronological cursor. -/
theorem orderedField_nil_eq_ordinaryIntegration {D : KernelChart}
    (B : Item5PrimitivePrefix D) (j : ℕ) :
    orderedField (B.paired j) (B.sourcePrepared j) [] =
      ((jetKernelCanonicalIntegration (fun _ => B.paired j)).integration j
        (D.input (j := j) (fun i => B.history i.val) (B.ordinaryPrefix j))).value := by
  rw [orderedField_nil]
  funext n a x
  rfl

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
