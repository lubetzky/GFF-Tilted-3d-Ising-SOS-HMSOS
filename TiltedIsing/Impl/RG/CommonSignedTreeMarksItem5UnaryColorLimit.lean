-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchColorLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingUnaryProduction

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingUnaryProduction
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RegularFieldColorLimit
import Mathlib.Tactic

/-! # Production convergence of the actual positive unary color -/

public section

open Classical Filter Topology
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- On either chart a unary color with a positive source word has one
regular child. A finite mass of the actual occurrences provides the
center majorant for that color through the full production prefix. -/
theorem tendsto_unaryColor_of_cutoffMass (B : Item5PrimitivePrefix D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : PosWord) {n : ℕ}
    (c₀ : {d : JetKernelOneStepCanonicalSelfIndex // d.datum.external = n + 1})
    (l : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → Pt) {K : ENNReal} (hK : K < ⊤)
    (hmass : ∀ F : Item5Cutoff,
      (B.addressFieldRows j ⟨e.1 :: e.2, n + 1, l, x⟩ (B.addressRemainder j)).cutoffMass F
        (fun _ _ _ => 1) ≤ K)
    (hordinary : ∀ k a y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value k a y)
      Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value k a y)))
    (hsource : ∀ f k a y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f k a y)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f k a y))) :
    let d : Item5FieldColor (n + 1) := .inl c₀
    let H : Hist j := fun i => B.history i.val
    let g := B.paired j
    let f := e.1 :: e.2
    Tendsto (fun F : Item5Cutoff => d.finiteCoefficient (B.centeredPrefix F.1 j) H
      (B.source j) (F.1.lattice j) g f l x) Item5Cutoff.exhaustion
      (𝓝 (d.productionCoefficient g (B.sourcePrepared j) f l x)) := by
  intro d H g f
  let c := c₀.val.datum
  let V := B.centeredProductionState j
  let VF (F : Item5Cutoff) := B.centeredPrefix F.1 j
  have hV : V.prepared H (B.source j) = B.sourcePrepared j := B.centeredProductionState_prepared j
  rw [← hV]
  apply d.tendsto_finiteCoefficient_of_centeredLimits VF V H (B.source j) g f l x
  intro π
  let lπ (i : Fin c.external) := l (π (Fin.cast c₀.property i))
  let xπ (i : Fin c.external) := x (π (Fin.cast c₀.property i))
  let Z (F : Item5Cutoff) := (F.1.lattice j).internalAt xπ c.pairs
  have hZ : Tendsto Z Item5Cutoff.exhaustion atTop :=
    Item5Cutoff.tendsto_centers_at j c.pairs xπ (Fin.cast c₀.property.symm 0)
  have hf : f ≠ [] := List.cons_ne_nil _ _
  let owner : Fin f.length → Fin 1 := fun _ => 0
  let selection (i : Fin 1) (_ : i ∈ Finset.univ) := Item5InputComponent.regular
  have hselection : selection ∈ Finset.univ.pi (fun i =>
      Item5CenteredState.selection D j (subword f owner i)) := by
    apply Finset.mem_pi.mpr
    intro i hi
    simp only [subword_fin_one, Item5CenteredState.selection, hf, and_false, ite_false, selection,
      Finset.mem_singleton]
  have hmajor (h : ChannelIx c.family) :=
    B.exists_componentCenterMajorant_of_cutoffMass hValid j e d l x hK hmass owner π h
      selection hselection
  choose M hM hM₀ hdom using hmajor
  let bound (z : Fin (c.pairs + c.pairs) → JetLeg × Pt) := ∑ h, M h z
  have hbound : Summable bound := summable_sum fun h _ => hM h
  have hbound₀ (z) : 0 ≤ bound z := Finset.sum_nonneg fun h _ => hM₀ h z
  have heven (i : Fin 1) : Even (c.family.words i).length := by
    rw [c.length]
    exact c.even i
  have hboundRow : ∀ᶠ F : Item5Cutoff in Item5Cutoff.exhaustion, ∀ z ∈ Z F,
      ‖jetKernelOneStepInputProduct c.family
          (sourceRGRawMaskedInput c.family c.mask (fun _ => (VF F).prepared H (B.source j) f))
          (jetKernelOneStepOccurrences z lπ xπ) *
        renormalizedVertexCumulant c.family (jetKernelOneStepCovariance g.value z)‖ ≤ bound z := by
    have hAll := Filter.eventually_all.mpr hdom
    filter_upwards [hAll] with F hF z hz
    let U := (VF F).prepared H (B.source j) f
    let row (h : ChannelIx c.family) :=
      item5CenteredRow c.family h c.mask g.value (fun _ => ⟨U, none⟩)
        (jetKernelOneStepOccurrences z lπ xπ)
    have hterm :
        jetKernelOneStepInputProduct c.family (sourceRGRawMaskedInput c.family c.mask (fun _ => U))
          (jetKernelOneStepOccurrences z lπ xπ) *
          renormalizedVertexCumulant c.family (jetKernelOneStepCovariance g.value z) =
        ∑ h, row h := by
      rw [item5_bbf_eq_sum_channels c.family heven, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      exact (item5_centeredRow_regular c.family h c.mask g.value (fun _ => U) z lπ xπ).symm
    rw [show _ = ∑ h, row h from hterm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
    have hd := hF h z hz
    change ‖item5CenteredRow c.family h c.mask g.value
      (fun i => (VF F).component H (B.source j) (subword f owner i)
        (selection i (Finset.mem_univ i))) (jetKernelOneStepOccurrences z lπ xπ)‖ ≤ M h z at hd
    simp only [selection, subword_fin_one, Item5CenteredState.component, hf, and_false, ite_false] at hd
    exact hd
  have hp k a y : Tendsto (fun F : Item5Cutoff => (VF F).prepared H (B.source j) f k a y)
      Item5Cutoff.exhaustion (𝓝 (V.prepared H (B.source j) f k a y)) := by
    rw [hV]
    exact B.tendsto_preparedInput_of_remainderLimits j hordinary hsource f k a y
  have hlim := Item5CenteredState.tendsto_centeredUnary_of_dominated VF V H (B.source j)
    c.family heven c.mask g.value f hf Z hZ lπ xπ hp bound hbound hbound₀ hboundRow
  simp only [d, Item5FieldColor.datum, Item5FieldColor.siblings, Nat.zero_add, Nat.factorial_one,
    Nat.cast_one, inv_one, one_mul, allocate_one]
  exact hlim

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
