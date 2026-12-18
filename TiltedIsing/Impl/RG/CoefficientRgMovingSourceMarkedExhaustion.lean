-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepSourceMarkedSupport
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Passing the moving first-step marked norm through exhaustion -/

public section

namespace TiltedIsing.Impl.RG

open Filter Topology
open scoped ENNReal

/-- A uniform bound on the marked norms of finite-window kernels passes to
their coefficientwise limit. This keeps the root and both the field-support
and source-multiplicity sums of eq. (5.10) [`eq:source-marked-norm`]
(Theorem 5.15 [`thm:torus-first-step`]). -/
theorem firstBulkSourceMarkedNorm_le_of_coefficientwise_tendsto
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {V : ι → Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ}
    {W : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ}
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (B : ℝ≥0∞)
    (hV : ∀ᶠ k in l, firstBulkSourceMarkedNorm (V k) a c ρ ≤ B)
    (hlim : ∀ S m, Tendsto (fun k => V k S m) l (𝓝 (W S m))) :
    firstBulkSourceMarkedNorm W a c ρ ≤ B := by
  unfold firstBulkSourceMarkedNorm at hV ⊢
  apply iSup_le
  intro x
  let term (f : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
      (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) : ℝ≥0∞ :=
    if x ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
      (‖f S m‖ * c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
        Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0
  change (∑' S, ∑' m, term W S m) ≤ B
  rw [← ENNReal.tsum_prod, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro pairs
  have ht (S m) : Tendsto (fun k => term (V k) S m) l (𝓝 (term W S m)) := by
    by_cases hx : x ∈ firstBulkSourceMarkedSupport S m
    · simpa only [term, ite_eq_left hx] using
        ENNReal.tendsto_ofReal ((((hlim S m).norm.mul_const _).mul_const _).mul_const _)
    · simpa only [term, ite_eq_right hx] using (tendsto_const_nhds (x := (0 : ℝ≥0∞)))
  apply le_of_tendsto (tendsto_finsetSum _ fun i _ => ht i.1 i.2)
  filter_upwards [hV] with k hk
  apply le_trans _ (le_trans (le_iSup _ x) hk)
  change (∑ i ∈ pairs, term (V k) i.1 i.2) ≤ ∑' S, ∑' m, term (V k) S m
  rw [← ENNReal.tsum_prod, ENNReal.tsum_eq_iSup_sum]
  exact le_iSup (fun s : Finset (Finset FieldOccurrence × FirstBulkSourceMultiIndex) =>    ∑ i ∈ s, term (V k) i.1 i.2) pairs

end TiltedIsing.Impl.RG
