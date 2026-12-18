-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressExhaustion

import Mathlib.Order.Filter.AtTopBot.Tendsto

/-! # Convergence along enlargement of the complete common cutoffs -/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG.Packet3

/-- The directed exhaustion can enlarge every row, position and
projection window simultaneously. -/
def Item5Cutoff.exhaustion : Filter Item5Cutoff :=
  ⨅ F : Item5Cutoff, 𝓟 {G | F.Included G}

private theorem item5_included_trans {F G H : Item5Cutoff}
    (hFG : F.Included G) (hGH : G.Included H) : F.Included H := by
  refine ⟨fun j => ?_, fun j n => (hFG.2.1 j n).trans (hGH.2.1 j n),
    fun j => (hFG.2.2.1 j).trans (hGH.2.2.1 j), hFG.2.2.2.trans hGH.2.2.2⟩
  obtain ⟨a, b, c, d⟩ := hFG.1 j
  obtain ⟨a', b', c', d'⟩ := hGH.1 j
  exact ⟨fun n => (a n).trans (a' n), fun n => (b n).trans (b' n), c.trans c',
    fun q => (d q).trans (d' q)⟩

theorem Item5Cutoff.exhaustion_neBot : Item5Cutoff.exhaustion.NeBot := by
  letI cutoffNonempty : Nonempty Item5Cutoff := ⟨Item5Cutoff.empty⟩
  unfold Item5Cutoff.exhaustion
  refine Filter.iInf_neBot_of_directed ?_ ?_
  · intro F G
    refine ⟨F.merge G, Filter.principal_mono.mpr ?_, Filter.principal_mono.mpr ?_⟩
    · exact fun _ h => item5_included_trans (Item5Cutoff.included_merge_left F G) h
    · exact fun _ h => item5_included_trans (Item5Cutoff.included_merge_right F G) h
  · intro F
    apply Filter.principal_neBot_iff.mpr
    exact ⟨F.merge F, Item5Cutoff.included_merge_left F F⟩

/-- Every finite set of supported addresses is eventually selected
along a common enlargement. -/
theorem Item5AddressFamily.tendsto_supportedWindow (A : Item5AddressFamily) (hA : A.Nested) :
    Tendsto A.supportedWindow Item5Cutoff.exhaustion atTop := by
  classical
  apply tendsto_atTop.mpr
  intro S
  obtain ⟨F, hF⟩ := A.exists_subset_supportedWindow hA S
  have hEv : ∀ᶠ G in Item5Cutoff.exhaustion, F.Included G :=
    (iInf_le (fun F : Item5Cutoff => 𝓟 {G | F.Included G}) F) (Filter.mem_principal_self _)
  filter_upwards [hEv] with G hFG
  refine hF.trans ?_
  intro i hi
  exact Finset.mem_subtype.mpr (hA F G hFG (Finset.mem_subtype.mp hi))

/-- The uniform finite absolute estimate implies convergence of the
signed chronological sums on complete common cutoffs. -/
theorem Item5Observation.tendsto_chronological_of_bounded_cutoffs {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (o : Item5Observation) {C : ℝ}
    (hC : ∀ F, let A := addressChronological X Y j o
      ∑ i ∈ A.select F, ‖A.coefficient i‖ ≤ C) :
    let A := addressChronological X Y j o
    Tendsto (fun F => (A.restrict F).value) Item5Cutoff.exhaustion
      (𝓝 (∑' i : A.Supported, A.coefficient i.val)) := by
  intro A
  have hA : A.Nested := nested_addressChronological X Y j o
  have hs := A.summable_of_bounded_cutoffs hA hC
  simp_rw [← A.sum_supportedWindow]
  exact hs.hasSum.comp (A.tendsto_supportedWindow hA)

/-- Identify the signed sum once the finite observable has its
production limit on the same exhausting cutoff filter. -/
theorem Item5Observation.hasSum_chronological_of_finiteLimit {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (j : ℕ) (o : Item5Observation) {C : ℝ}
    (hC : ∀ F, let A := addressChronological X Y j o
      ∑ i ∈ A.select F, ‖A.coefficient i‖ ≤ C)
    (hLimit : Tendsto (fun F : Item5Cutoff => finite Y F.1 F.2 j o - finite X F.1 F.2 j o)
      Item5Cutoff.exhaustion (𝓝 (production Y j o - production X j o))) :
    let A := addressChronological X Y j o
    HasSum (fun i : A.Supported => A.coefficient i.val) (production Y j o - production X j o) := by
  intro A
  letI exhaustionNeBot := Item5Cutoff.exhaustion_neBot
  have hs := A.summable_of_bounded_cutoffs (nested_addressChronological X Y j o) hC
  have hSigned := tendsto_chronological_of_bounded_cutoffs X Y j o hC
  have hValue (F : Item5Cutoff) :
      (A.restrict F).value = finite Y F.1 F.2 j o - finite X F.1 F.2 j o :=
    (A.sum_supportedWindow F).symm.trans (sum_addressChronological X Y hValid j o F)
  have hProductionLimit : Tendsto (fun F => (A.restrict F).value) Item5Cutoff.exhaustion
      (𝓝 (production Y j o - production X j o)) := by
    convert hLimit using 1
    exact funext hValue
  have hUnique : (∑' i : A.Supported, A.coefficient i.val) = production Y j o - production X j o :=
    tendsto_nhds_unique hSigned hProductionLimit
  simpa only [← hUnique] using hs.hasSum

end TiltedIsing.Impl.RG.Packet3
