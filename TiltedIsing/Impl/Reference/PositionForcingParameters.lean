-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Data.Finset.Image
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Nets of actual activities from bounded shell parameters -/

public section

open Set Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- A totally bounded range of shell parameters has a finite net whose
centers are parameters of actual activities in the range. -/
theorem exists_parameter_finiteNet_of_totallyBounded_range
    {G Z : Type*} [PseudoEMetricSpace Z] (K : Set G) (parameter : K → Z)
    (hRange : TotallyBounded (range parameter)) :
    ∀ δ > (0 : ℝ≥0∞), ∃ Q : Finset K, ∀ g : K, ∃ q ∈ Q, edist (parameter g) (parameter q) ≤ δ := by
  classical
  intro δ hδ
  obtain ⟨A, hA, hFin, hCover⟩ := EMetric.totallyBounded_iff'.mp hRange δ hδ
  have hEach (y : A) : ∃ q : K, parameter q = y.val := hA y.property
  choose q hq using hEach
  let lift (y : hFin.toFinset) : A := ⟨y.val, hFin.mem_toFinset.mp y.property⟩
  refine ⟨hFin.toFinset.attach.image (fun y => q (lift y)), fun g => ?_⟩
  obtain ⟨y, hy, hNear⟩ := Set.mem_iUnion₂.mp (hCover (mem_range_self g))
  let y' : hFin.toFinset := ⟨y, hFin.mem_toFinset.mpr hy⟩
  refine ⟨q (lift y'), Finset.mem_image.mpr ⟨y', Finset.mem_attach _ _, rfl⟩, ?_⟩
  rw [hq]
  exact (show edist (parameter g) y < δ from hNear).le

/-- A comparison along every pair of sequences with vanishing parameter
distance yields one common radius for the frozen input. -/
theorem exists_frozenComparisonRadius_of_sequential
    {G : Type*} (d : G → G → ℝ) (error : G → G → ℝ≥0∞)
    (hNonneg : ∀ a b, 0 ≤ d a b)
    (hSeq : ∀ a b : ℕ → G,
      Tendsto (fun n => d (a n) (b n)) atTop (𝓝 0) →
      Tendsto (fun n => error (a n) (b n)) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ δ > 0, ∀ a b, d a b ≤ δ → error a b ≤ ε := by
  intro ε hε
  by_contra! h
  let r (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hEach (n : ℕ) : ∃ a b, d a b ≤ r n ∧ ε < error a b := h (r n) (hr n)
  choose a b hab hbad using hEach
  have hR : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hD := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR
    (fun n => hNonneg (a n) (b n)) hab
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.mp (hSeq a b hD) ε hε).exists
  exact (not_lt_of_ge hn) (hbad n)

end TiltedIsing.Impl.Reference.Packet7R1
