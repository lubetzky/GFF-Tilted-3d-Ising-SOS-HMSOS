-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickFibrePushforward
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickRetainedMass

import Mathlib.Tactic

/-! # Transport of actual sine Wick coefficients into the fixed-trim masses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The original coefficient at one complete label prior to the exterior
average, with the two internal position blocks summed in place. -/
@[expose] noncomputable def wickSineCompleteCoefficient
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g : JetKernelOneStepPairingData p) (s : ℝ)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (α : Fin (q + q + (n + 1)) → JetLeg)
    (x : RGAnchoredPositionTuple n) : ℂ :=
  ∑' u : Fin (q + q) → JetLeg × Pt,
    let z := jetKernelOneStepOccurrences u (α ∘ Fin.natAdd (q + q)) x.val
    if (fun i => (z i).1) = α then wickSineCompleteRow d h g s mask K z else 0

/-- Direct retained mass of a coefficient carrying one fixed complete
input label, excluding its already extracted powers of the scale. -/
@[expose] noncomputable def wickSineCompleteRetainedMass {n : ℕ}
    (κ t : ℝ) (C : RGAnchoredPositionTuple n → ℂ) : ENNReal :=
  ∑' x, ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites t x.val))) * ‖C x‖ₑ

/-- Sampled retained mass of that coefficient at the literal fixed
telescope sites, with the sampled derivative power included. -/
@[expose] noncomputable def wickSineCompleteSampleMass [JetSamplingKernel] {n : ℕ}
    (D : InfraredShellData) (k : ℕ) (κ : ℝ)
    (C : RGAnchoredPositionTuple n → ℂ) (j : Fin (n + 1)) (m : JetMultiIndex) : ENNReal :=
  let t := infraredScale D k
  ∑' v : RGAnchoredPositionTuple n,
    ENNReal.ofReal (t ^ m.order * Real.exp (κ * wickSpatialLength (wickSpatialSites t v.val))) *
      ‖∑' x : RGAnchoredPositionTuple n, ∑' y : Pt,
        if jetTaylorOutput x j y = v.val then
          C x * (jetTaylorMonomial (x.val j) m * (m.order.factorial : ℂ) *
            jetTaylorSampling D k m.order (x.val j) y)
        else 0‖ₑ

/-- For one complete label and compatible selected history, both the
directly retained coefficient and its fixed sampled branch are bounded
by the existing positive sine masses. The spatial sample acts on the
literal retained position tuple and changes only the prescribed
output sites. Absolute values are taken after the signed displacements. -/
theorem wickHistory_sineCoefficient_trimMass_le_of_summable [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (D : InfraredShellData) (k : ℕ) (κ s : ℝ)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g : JetKernelOneStepPairingData p)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (α : Fin (q + q + (n + 1)) → JetLeg)
    (hK : ∀ i leaf, L i = some leaf →
      K i = (sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient)
    (hα : ∀ i leaf, L i = some leaf →
      (fun k : Fin 2 => α ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))) =
        jetQuadraticWord leaf.flavor JetMultiIndex.zero) :
    let P := wickSinePivot L pivot
    let A := wickSineCompleteRow d h g s mask K
    let C := wickSineCompleteCoefficient d h g s mask K α
    let t := infraredScale D k
    Summable (fun z : {z : Fin (q + q + (n + 1)) → JetLeg × Pt //
        (z ((d.words root).get (P root))).2 = 0} => A z.val) →
    wickSineCompleteRetainedMass κ t C ≤ wickSineLabelledRetainedMass κ s t d h g mask K L root pivot hpin α ∧
    ∀ (j : Fin (n + 1)) (m : JetMultiIndex),
      wickSineCompleteSampleMass D k κ C j m ≤
        wickSineLabelledSampleMass D k κ s d h g mask K L root pivot hpin α j m := by
  intro P A C t hA
  let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root P
  let Y := (i : Fin (r + 1)) →
    {y : {y : Fin (d.words i).length → JetLeg × Pt // (y (P i)).2 = 0} //
      wickSineRelativeCenter (L i) y.val}
  let X := {y : Fin (r + 1) → Pt // y root = 0}
  let v (u : Y × X) := ((fun i => (u.1 i).val), u.2)
  let label (u : Y × X) := fun i => ((e.symm (v u)).val i).1
  let hpin' := wickSinePivot_get_of_retained d L pivot root 0 hpin
  let pos (u : Y × X) := wickCenteredExternal d root P hpin' (v u)
  let F (u : Y × X) := ∑ b : (i : Fin (r + 1)) → wickSineChoice (L i),
    A (((wickSineSpatialSupportEquiv L root pivot).symm (u.1, b, u.2)).val.val)
  let I := {u : Y × X // label u = α}
  have hC (x : RGAnchoredPositionTuple n) :
      C x = ∑' u : {u : I // pos u.val = x}, F u.val.val := by
    let S : Set (Y × X) := {u | label u = α ∧ pos u = x}
    let E : {u : I // pos u.val = x} ≃ S :=
      { toFun := fun u => ⟨u.val.val, u.val.property, u.property⟩
        invFun := fun u => ⟨⟨u.val, u.property.1⟩, u.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hc := wickHistory_sineCoefficient_eq_grouped_of_summable d h g s mask K L root pivot
      hpin α x hK hα hA
    change C x = ∑' u : Y × X, if label u = α ∧ pos u = x then F u else 0 at hc
    calc
      _ = ∑' u : Y × X, S.indicator F u := by
        rw [hc]
        apply tsum_congr
        intro u
        simp only [Set.indicator, S, Set.mem_ofPred_eq]
        split_ifs <;> rfl
      _ = ∑' u : S, F u.val := (tsum_subtype _ _).symm
      _ = _ := (E.tsum_eq (fun u => F u.val)).symm
  refine ⟨wickFibreRetainedMass_le_of_coefficients (fun u : I => pos u.val)
    (fun u => F u.val) C hC _, ?_⟩
  intro j m
  unfold wickSineCompleteSampleMass
  let W (v : Fin (n + 1) → Pt) := ENNReal.ofReal
    (t ^ m.order * Real.exp (κ * wickSpatialLength (wickSpatialSites t v)))
  let sample (x : RGAnchoredPositionTuple n) (y : Pt) :=
    jetTaylorMonomial (x.val j) m * (m.order.factorial : ℂ) *
      jetTaylorSampling D k m.order (x.val j) y
  refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
    (fun v => W v * ‖∑' x, ∑' y, if jetTaylorOutput x j y = v then C x * sample x y else 0‖ₑ)).trans ?_
  exact wickFibreSampleMass_le_of_coefficients (fun u : I => pos u.val)
    (fun u => F u.val) C hC (fun x y => jetTaylorOutput x j y) sample W

end TiltedIsing.Impl.RG.Packet3
