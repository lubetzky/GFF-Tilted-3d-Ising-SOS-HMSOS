-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioInputCost
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Cutoff removal in the ordinary presentation cost -/

public section

open Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem presentationCost_le_of_tendsto (w : Window)
    (cost : PreparedCoords w → ℝ≥0∞) (hZero : cost 0 = 0)
    (hAdd : ∀ x y, cost (x + y) ≤ cost x + cost y)
    (hSMul : ∀ (z : ℂ) x, cost (z • x) ≤ ‖z‖ₑ * cost x)
    {ι : Type*} {F : Filter ι} [NeBot F] {a : ι → PreparedCoords w}
    {A : PreparedCoords w} {t : ℝ≥0∞} (ht : t < ⊤) (ha : Tendsto a F (𝓝 A))
    (hc : ∀ᶠ i in F, cost (a i) ≤ t) : cost A ≤ t := by
  classical
  let S : Submodule ℂ (PreparedCoords w) :=
    { carrier := {x | cost x < ⊤}
      zero_mem' := hZero.trans_lt (by simp)
      add_mem' := fun hx hy => (hAdd _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hx, hy⟩)
      smul_mem' := fun z x hx => (hSMul z x).trans_lt (ENNReal.mul_lt_top enorm_lt_top hx) }
  have hMem : ∀ᶠ i in F, a i ∈ S := hc.mono fun i hi => hi.trans_lt ht
  have hA : A ∈ S := S.closed_of_finiteDimensional.mem_of_tendsto ha hMem
  obtain ⟨Q, hQ⟩ := S.exists_isCompl
  let p := S.projectionOnto Q hQ
  let b := Module.Basis.ofVectorSpace ℂ S
  let c (n : Module.Basis.ofVectorSpaceIndex ℂ S) := (b.coord n).comp p
  let envelope (x : PreparedCoords w) := ∑ n, ‖c n x‖ₑ * cost (b n).val
  have hEnvelope {x : PreparedCoords w} (hx : x ∈ S) : cost x ≤ envelope x := by
    have hExpand : (∑ n, c n x • (b n).val) = x := by
      have h := congrArg Subtype.val (b.sum_repr (p x))
      have hp : (p x).val = x := congrArg Subtype.val
        (Submodule.projectionOnto_apply_of_mem_left hQ hx)
      rw [hp] at h
      simpa only [c, LinearMap.comp_apply, ← Module.Basis.coord_apply, Submodule.coe_sum,
        Submodule.coe_smul] using h
    have hSum (u : Finset (Module.Basis.ofVectorSpaceIndex ℂ S)) :
        cost (∑ n ∈ u, c n x • (b n).val) ≤
          ∑ n ∈ u, cost (c n x • (b n).val) := by
      induction u using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, hZero, le_rfl]
      | insert n u hn ih =>
        rw [Finset.sum_insert hn, Finset.sum_insert hn]
        exact (hAdd _ _).trans (add_le_add le_rfl ih)
    exact (congrArg cost hExpand.symm).le.trans ((hSum _).trans
      (Finset.sum_le_sum fun n _ => hSMul _ _))
  have hTend : Tendsto (fun i => t + envelope (A - a i)) F (𝓝 (t + 0)) := by
    apply tendsto_const_nhds.add
    suffices h : Tendsto (fun i =>
        ∑ n, ‖c n (A - a i)‖ₑ * cost (b n).val) F
          (𝓝 (∑ _ : Module.Basis.ofVectorSpaceIndex ℂ S, (0 : ℝ≥0∞))) by
      simpa only [envelope, Finset.sum_const_zero] using h
    refine tendsto_finsetSum _ fun n _ => ?_
    have hn : Tendsto (fun i => c n (A - a i)) F (𝓝 0) := by
      have h := (c n).continuous_of_finiteDimensional.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub ha : Tendsto (fun i => A - a i) F (𝓝 (A - A)))
      simpa only [Function.comp_def, sub_self, map_zero] using h
    have hbn : cost (b n).val ≠ ⊤ := (show cost (b n).val < ⊤ from (b n).property).ne
    have hen : Tendsto (fun i => ‖c n (A - a i)‖ₑ) F (𝓝 0) := by
      simpa only [ofReal_norm, norm_zero, ENNReal.ofReal_zero] using
        (ENNReal.tendsto_ofReal hn.norm)
    simpa only [zero_mul] using
      ENNReal.Tendsto.mul hen (Or.inr hbn) tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
  rw [add_zero] at hTend
  apply ge_of_tendsto hTend
  filter_upwards [hc, hMem] with i hi hMi
  calc
    cost A = cost (a i + (A - a i)) := congrArg cost (by abel)
    _ ≤ cost (a i) + cost (A - a i) := hAdd _ _
    _ ≤ t + envelope (A - a i) := add_le_add hi (hEnvelope (S.sub_mem hA hMi))

/-- At a fixed period the ordinary cap passes to a coordinatewise limit.
The finite-cost vectors form a closed subspace of the finite-dimensional
coordinate space. -/
theorem stagedOrdinaryNuExt_le_of_tendsto (w : Window) (H κ : ℝ) (j : ℕ)
    {ι : Type*} {F : Filter ι} [NeBot F] {a : ι → PreparedCoords w}
    {A : PreparedCoords w} {t : ℝ≥0∞} (ht : t < ⊤) (ha : Tendsto a F (𝓝 A))
    (hc : ∀ᶠ i in F, stagedOrdinaryNuExt w H κ j (a i) ≤ t) :
    stagedOrdinaryNuExt w H κ j A ≤ t := by
  apply presentationCost_le_of_tendsto w _ ?_ (stagedOrdinaryNuExt_add_le w H κ j) ?_ ht ha hc
  · exact le_antisymm
      (stagedOrdinaryNuExt_le w H κ j [] (by simp [stagedOrdinaryListValue])) zero_le
  · intro z x
    by_cases hz : z = 0
    · subst z
      simpa only [zero_smul, enorm_zero, zero_mul, List.map_nil, List.sum_nil] using
        stagedOrdinaryNuExt_le w H κ j [] (by simp [stagedOrdinaryListValue])
    · exact stagedOrdinaryNuExt_smul_le w H κ j z hz x

/-- Localized presentations obey the same cutoff passage. This applies
to the positive source jets before taking their real-valued seminorm. -/
theorem stagedNuExt_le_of_tendsto (w : Window) (H : ℝ) (j : ℕ)
    {ι : Type*} {F : Filter ι} [NeBot F] {a : ι → PreparedCoords w}
    {A : PreparedCoords w} {t : ℝ≥0∞} (ht : t < ⊤) (ha : Tendsto a F (𝓝 A))
    (hc : ∀ᶠ i in F, stagedNuExt w H j (a i) ≤ t) :
    stagedNuExt w H j A ≤ t := by
  exact presentationCost_le_of_tendsto w _ (stagedNuExt_zero w H j)
    (stagedNuExt_add_le w H j) (stagedNuExt_smul_le w H j) ht ha hc

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
