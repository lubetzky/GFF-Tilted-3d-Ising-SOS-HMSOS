-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingBlock
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalIndex
import Mathlib.Tactic

/-! # Retained degrees of the physical bilinear field output -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- Retained occurrence counts in a positive even field sector with
enough pairs for the connected contraction. -/
@[expose] noncomputable def sourceRGBilinearOutgoingRetained {r : ℕ}
    (d : Fin (r + 1) → ℕ) : Finset (Fin (r + 1) → ℕ) :=
  (jetKernelOneStepRetainedBox d).filter fun e =>
    Even (∑ i, e i) ∧ 2 ≤ ∑ i, e i ∧
      r ≤ ((∑ i, (d i + 2)) - ∑ i, e i) / 2

/-- The retained counts satisfy the block degree identities when the
complete degrees are even (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGBilinearOutgoingRetained_spec {r : ℕ}
    {d e : Fin (r + 1) → ℕ} (hEven : ∀ i, Even (d i + 2))
    (he : e ∈ sourceRGBilinearOutgoingRetained d) :
    let k := (∑ i, e i) / 2 - 1
    let q := ((∑ i, (d i + 2)) - ∑ i, e i) / 2
    (∀ i, e i ≤ d i + 2) ∧ (∑ i, e i) = 2 * k + 2 ∧
      (∑ i, (d i + 2)) = 2 * q + (2 * k + 2) ∧ r ≤ q := by
  intro k q
  obtain ⟨hbox, hn, hmin, hq⟩ := Finset.mem_filter.mp he
  have hle (i : Fin (r + 1)) : e i ≤ d i + 2 :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hbox i))
  have hret : (∑ i, e i) ≤ ∑ i, (d i + 2) :=
    Finset.sum_le_sum fun i _ => hle i
  have htot := Nat.two_mul_div_two_of_even (n := ∑ i, (d i + 2))
    (even_iff_two_dvd.mpr (Finset.dvd_sum fun i _ => (hEven i).two_dvd))
  have hn' := Nat.two_mul_div_two_of_even hn
  refine ⟨hle, ?_, ?_, hq⟩
  · dsimp only [k]
    omega
  · dsimp only [k, q]
    omega

/-- A canonical datum of positive even external degree and spanning-tree
arity belongs to the retained box used by the outgoing block. -/
theorem JetKernelOneStepColorDatum.mem_bilinearOutgoingRetained
    {r : ℕ} (z : JetKernelOneStepColorDatum (r + 1))
    (hn : Even z.external) (hn₂ : 2 ≤ z.external) (hq : r ≤ z.pairs) :
    z.retained ∈ sourceRGBilinearOutgoingRetained z.degree := by
  apply Finset.mem_filter.mpr
  have ht := z.total_degree
  have he := z.external_eq
  refine ⟨z.retained_mem, he ▸ hn, he ▸ hn₂, ?_⟩
  omega

end TiltedIsing.Impl.RG
