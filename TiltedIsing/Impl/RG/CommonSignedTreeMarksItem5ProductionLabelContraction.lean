-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionLabelGrouping

import Mathlib.Tactic

/-! # Production contraction on the grouped complete field addresses -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredState

/-- Assemble the complete addresses once the rows at each ordered
allocation have been identified. The absolute mass of the same addresses
gives summability in every channel and component subfamily. -/
theorem tsum_centeredAddresses_eq_contraction_of_readback
    {D : KernelChart} {j r q n : ℕ}
    (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : SourceWord)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let S (owner : Fin e.length → Fin (r + 1)) :=
      Finset.univ.pi (fun i => selection D j (subword e owner i))
    let U (owner : Fin e.length → Fin (r + 1))
        (b : (i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent)
        (i : Fin (r + 1)) :=
      V.component H Γ (subword e owner i) (b i (Finset.mem_univ i))
    let f (i : Item5CenteredUnmarkedAddress d e) :=
      if i.2.2.2 ∈ S i.1 then
        i.coefficient mask g (fun w _ => V.component H Γ w) l x else 0
    (∀ owner,
      (∀ (h : ChannelIx d) b, b ∈ S owner →
        Summable (fun z : Fin (q + q) → JetLeg × Pt =>
          item5CenteredRow d h mask g (U owner b) (jetKernelOneStepOccurrences z l x))) →
      jetKernelOneStepContraction d g
        (sourceRGRawMaskedInput d mask (fun i => V.prepared H Γ (subword e owner i))) l x =
      ∑ h : ChannelIx d, ∑ b ∈ S owner, ∑' z : Fin (q + q) → JetLeg × Pt,
        item5CenteredRow d h mask g (U owner b) (jetKernelOneStepOccurrences z l x)) →
    Summable f →
      (∑' i, f i) = ((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d *
        allocate e (V.prepared H Γ) (fun K =>
          jetKernelOneStepContraction d g (sourceRGRawMaskedInput d mask K) l x) := by
  intro S U f hread hf
  let C (owner : Fin e.length → Fin (r + 1)) :=
    (e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization d *
      (∏ i, ((subword e owner i).length.factorial : ℂ))
  have hC (owner : Fin e.length → Fin (r + 1)) : C owner ≠ 0 := by
    unfold C jetKernelOneStepDatumNormalization
    have hfac (k : ℕ) : (k.factorial : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero k
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (inv_ne_zero (hfac _)) (inv_ne_zero (hfac _)))
        (div_ne_zero (hfac _) (Finset.prod_ne_zero_iff.mpr (fun _ _ => hfac _))))
      (Finset.prod_ne_zero_iff.mpr (fun _ _ => hfac _))
  have hcenter (owner : Fin e.length → Fin (r + 1)) (h : ChannelIx d)
      (b : (i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent) (hb : b ∈ S owner) :
      Summable (fun z : Fin (q + q) → JetLeg × Pt =>
        item5CenteredRow d h mask g (U owner b) (jetKernelOneStepOccurrences z l x)) := by
    let put (z : Fin (q + q) → JetLeg × Pt) : Item5CenteredUnmarkedAddress d e :=
      ⟨owner, h, z, b⟩
    have hi : Function.Injective put := by
      intro z z' h
      exact congrArg (fun a : Item5CenteredUnmarkedAddress d e => a.2.2.1) h
    refine ((hf.comp_injective hi).mul_left ((C owner)⁻¹)).congr fun z => ?_
    have hz : f (put z) = C owner *
        item5CenteredRow d h mask g (U owner b) (jetKernelOneStepOccurrences z l x) :=
      ite_eq_left hb
    change (C owner)⁻¹ * f (put z) = _
    rw [hz, ← mul_assoc, inv_mul_cancel₀ (hC owner), one_mul]
  rw [tsum_centeredAddresses_eq_sum_centers V H Γ e d mask g l x hf]
  conv_rhs => simp only [allocate, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro owner _
  rw [← hread owner (hcenter owner)]
  dsimp only
  ac_rfl

/-- On any branching color, the signed sum of the original complete
addresses is the production contraction with the same ordered allocation
and occurrence factorials. The center sums inherit absolute convergence
from the complete address family. -/
theorem tsum_centeredAddresses_eq_contraction_of_summable
    {D : KernelChart} {j r q n : ℕ} [Nontrivial (Fin (r + 1))]
    (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : SourceWord)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (d.words i).length)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let S (owner : Fin e.length → Fin (r + 1)) :=
      Finset.univ.pi (fun i => selection D j (subword e owner i))
    let U (owner : Fin e.length → Fin (r + 1))
        (b : (i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent)
        (i : Fin (r + 1)) :=
      V.component H Γ (subword e owner i) (b i (Finset.mem_univ i))
    let f (i : Item5CenteredUnmarkedAddress d e) :=
      if i.2.2.2 ∈ S i.1 then
        i.coefficient mask g (fun w _ => V.component H Γ w) l x else 0
    (∀ owner (h : ChannelIx d) (α : Fin (q + q + n) → JetLeg),
      (∀ i : Fin n, α (Fin.natAdd (q + q) i) = l i) → ∀ b ∈ S owner,
        Summable (item5RawWickLabelRow h mask (fun i => (U owner b i).displacedRaw D.p) g α x)) →
    Summable f →
      (∑' i, f i) = ((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d *
        allocate e (V.prepared H Γ) (fun K =>
          jetKernelOneStepContraction d g (sourceRGRawMaskedInput d mask K) l x) := by
  intro S U f hraw hf
  exact V.tsum_centeredAddresses_eq_contraction_of_readback H Γ e d mask g l x
    (fun owner hcenter => V.preparedContraction_eq_tsum_centerRows_of_componentSummability
      H Γ e owner d heven mask g root pivot l x
      (fun h α hα => hraw owner h α (Finset.mem_filter.mp hα).2) hcenter) hf

end TiltedIsing.Impl.RG.Packet3.Item5CenteredState
