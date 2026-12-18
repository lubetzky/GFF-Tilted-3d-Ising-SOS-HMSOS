-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredRootAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffCofinal

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Interchanging the actual field color and arity sums on exhaustion -/

@[expose] public section

open Classical Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5FieldColor

/-- The finite contribution of one retained color, with its own center
window at each exterior permutation. -/
noncomputable def finiteCoefficient {D : KernelChart} {j n : ℕ}
    (d : Item5FieldColor n) (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : LatticeWindow)
    (g : JetKernelOneStepPairingData D.p) (e : SourceWord)
    (l : Fin n → JetLeg) (x : Fin n → Pt) : ℂ :=
  jetKernelOneStepAlternating (fun a y =>
    let l' (i : Fin d.datum.external) := a (Fin.cast d.external_eq i)
    let x' (i : Fin d.datum.external) := y (Fin.cast d.external_eq i)
    item5CenteredContraction d.datum.family d.datum.mask (F.internalAt x' d.datum.pairs)
      e g.value (Item5CenteredState.selection D j) (fun f _ => V.component H Γ f) l' x') l x

/-- The corresponding production term. Unary colors use the sole
allocated word and branching colors use the original Taylor allocation. -/
noncomputable def productionCoefficient {p : Fin 2 → ℝ × ℝ} {n : ℕ}
    (d : Item5FieldColor n) (g : JetKernelOneStepPairingData p)
    (U : SourceWord → Raw) (e : SourceWord) (l : Fin n → JetLeg) (x : Fin n → Pt) : ℂ :=
  match d with
  | .inl d => sourceRGRawColorContraction g 1 d.val.datum (fun _ => U e) n l x
  | .inr ⟨k, d⟩ => ((k + 2).factorial : ℂ)⁻¹ *
      allocate e U (fun K => sourceRGRawColorContraction g (k + 2) d.val K n l x)

private theorem field_eq_sum_colors {D : KernelChart} {j n : ℕ}
    (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : LatticeWindow)
    (g : JetKernelOneStepPairingData D.p) (e : SourceWord)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    V.field H Γ F g e n l x = V.prepared H Γ e n l x +
      ∑ d ∈ (F.self n).disjSum (F.branch n), finiteCoefficient d V H Γ F g e l x := by
  simp only [Item5CenteredState.field, Item5CenteredState.unalternated, finiteCoefficient,
    Finset.sum_disjSum, jetKernelOneStepAlternating, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  apply congrArg (_ + ·)
  exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm

private theorem tsum_retained_of_zero {I : Type*} (P : I → Prop) (f : I → ℂ)
    (hf : ∀ i, ¬ P i → f i = 0) :
    (∑' i : {i // P i}, f i.val) = ∑' i, f i := by
  exact tsum_subtype_eq_of_support_subset (s := {i | P i})
    (fun i hi => Classical.byContradiction fun hn => hi (hf i hn))

private theorem production_eq_tsum_colors {p : Fin 2 → ℝ × ℝ} {n : ℕ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) (e : SourceWord)
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (hs : Summable (fun d : Item5FieldColor n => d.productionCoefficient g U e l x)) :
    orderedField g U e n l x =
      U e n l x + ∑' d : Item5FieldColor n, d.productionCoefficient g U e l x := by
  let f (d : Item5FieldColor n) := d.productionCoefficient g U e l x
  have hL := hs.comp_injective Sum.inl_injective
  have hR := hs.comp_injective Sum.inr_injective
  have hsplit := Summable.tsum_sum hL hR
  change (∑' d, f d) = (∑' d, f (.inl d)) + ∑' d, f (.inr d) at hsplit
  rw [hsplit]
  rw [show (∑' d, f (.inr d)) = ∑' k, ∑' d, f (.inr ⟨k, d⟩) from hR.tsum_sigma]
  have hzero (r : ℕ) (d : JetKernelOneStepColorDatum r) (K : Fin r → Raw)
      (h : d.external ≠ n) : sourceRGRawColorContraction g r d K n l x = 0 :=
    dite_eq_right (Ne.symm h)
  let unary (d : JetKernelOneStepCanonicalSelfIndex) :=
    sourceRGRawColorContraction g 1 d.datum (fun _ => U e) n l x
  let branch (k : ℕ) (d : JetKernelOneStepColorDatum (k + 2)) :=
    ((k + 2).factorial : ℂ)⁻¹ *
      allocate e U (fun K => sourceRGRawColorContraction g (k + 2) d K n l x)
  have hself : (∑' d, f (.inl d)) = ∑' d, unary d := by
    calc
      _ = ∑' d : {d : JetKernelOneStepCanonicalSelfIndex // d.datum.external = n}, unary d.val :=
        tsum_congr fun _ => rfl
      _ = _ := tsum_retained_of_zero (fun d => d.datum.external = n) unary
        (fun d hd => hzero 1 d.datum _ hd)
  have hbranch (k : ℕ) : (∑' d, f (.inr ⟨k, d⟩)) = ∑' d, branch k d := by
    calc
      _ = ∑' d : {d : JetKernelOneStepColorDatum (k + 2) // d.external = n}, branch k d.val :=
        tsum_congr fun _ => rfl
      _ = _ := tsum_retained_of_zero (fun d => d.external = n) (branch k) (fun d hn => by
        simp only [branch, allocate, hzero _ d _ hn, mul_zero, Finset.sum_const_zero])
  rw [hself]
  simp only [hbranch, orderedField, unary, branch, add_assoc]

/-- On the common field cutoff, moving colors can be summed before the
cutoffs are exhausted. The resulting signed limit and color HasSum use
the production arities, ordered allocation and the same exterior average. -/
theorem tendsto_field_and_hasSum_of_colorLimits {D : KernelChart} {j n : ℕ}
    (VF : Item5Cutoff → Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (g : JetKernelOneStepPairingData D.p)
    (U : SourceWord → Raw) (e : SourceWord) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (hinput : Tendsto (fun F => (VF F).prepared H Γ e n l x) Item5Cutoff.exhaustion (𝓝 (U e n l x)))
    (hcolor : ∀ d : Item5FieldColor n,
      Tendsto (fun F => finiteCoefficient d (VF F) H Γ (F.1.lattice j) g e l x)
        Item5Cutoff.exhaustion (𝓝 (d.productionCoefficient g U e l x)))
    (B : Item5FieldColor n → ℝ) (hB : Summable B) (hB₀ : ∀ d, 0 ≤ B d)
    (hdom : ∀ᶠ F : Item5Cutoff in Item5Cutoff.exhaustion,
      ∀ d ∈ ((F.1.lattice j).self n).disjSum ((F.1.lattice j).branch n),
        ‖finiteCoefficient d (VF F) H Γ (F.1.lattice j) g e l x‖ ≤ B d) :
    Tendsto (fun F => (VF F).field H Γ (F.1.lattice j) g e n l x)
        Item5Cutoff.exhaustion (𝓝 (orderedField g U e n l x)) ∧
      HasSum (fun d : Item5FieldColor n => d.productionCoefficient g U e l x)
        (orderedField g U e n l x - U e n l x) := by
  let neBot := Item5Cutoff.exhaustion_neBot
  let W (F : Item5Cutoff) := ((F.1.lattice j).self n).disjSum ((F.1.lattice j).branch n)
  let a (F : Item5Cutoff) (d : Item5FieldColor n) :=
    (↑(W F) : Set (Item5FieldColor n)).indicator
      (fun i => finiteCoefficient i (VF F) H Γ (F.1.lattice j) g e l x) d
  let c (d : Item5FieldColor n) := d.productionCoefficient g U e l x
  have hsel (d : Item5FieldColor n) : ∀ᶠ F in Item5Cutoff.exhaustion, d ∈ W F := by
    cases d with
    | inl l =>
      exact (tendsto_atTop.mp (Item5Cutoff.tendsto_self j n) {l}).mono fun _ h =>
        Finset.inl_mem_disjSum.mpr (h (Finset.mem_singleton_self l))
    | inr r =>
      exact (tendsto_atTop.mp (Item5Cutoff.tendsto_branch j n) {r}).mono fun _ h =>
        Finset.inr_mem_disjSum.mpr (h (Finset.mem_singleton_self r))
  have ha (d : Item5FieldColor n) : Tendsto (fun F => a F d) Item5Cutoff.exhaustion (𝓝 (c d)) :=
    (hcolor d).congr' ((hsel d).mono fun F hF =>
      (Set.indicator_of_mem (show d ∈ (↑(W F) : Set _) from hF) _).symm)
  have hb : ∀ᶠ F in Item5Cutoff.exhaustion, ∀ d, ‖a F d‖ ≤ B d := by
    filter_upwards [hdom] with F hF d
    by_cases hd : d ∈ W F
    · simpa only [a, Set.indicator_of_mem (show d ∈ (↑(W F) : Set _) from hd)] using hF d hd
    · simpa only [a, Set.indicator_of_notMem (show d ∉ (↑(W F) : Set _) from hd),
        norm_zero] using hB₀ d
  have hs : Summable c :=
    .of_norm_bounded hB fun d => le_of_tendsto (ha d).norm (hb.mono fun _ h => h d)
  have hprod := production_eq_tsum_colors g U e l x hs
  constructor
  · rw [hprod]
    refine (hinput.add (tendsto_tsum_of_dominated_convergence hB ha hb)).congr fun F => ?_
    rw [field_eq_sum_colors]
    congr 1
    exact (sum_eq_tsum_indicator (s := W F) (f := fun d =>
      finiteCoefficient d (VF F) H Γ (F.1.lattice j) g e l x)).symm
  · rw [hprod, add_sub_cancel_left]
    exact hs.hasSum

end Item5FieldColor

end TiltedIsing.Impl.RG.Packet3
