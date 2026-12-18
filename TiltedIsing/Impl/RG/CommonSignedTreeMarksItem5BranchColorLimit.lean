-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ComponentCenterMajorant
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingBranchColor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingColorProduction
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawPreparedSummability

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PreparedInputLimit
import TiltedIsing.Impl.RG.JetKernelOneStepColorGeometry
import Mathlib.Tactic

/-! # Exhaustion of a retained branching color on the production prefix -/

public section

open Classical Filter Topology
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The exact production state used to take limits of centered shells. -/
@[expose] noncomputable def centeredProductionState (B : Item5PrimitivePrefix D)
    (j : ℕ) : Item5CenteredState D :=
  ⟨B.ordinaryRemainder j, B.sourcePrefix j⟩

/-- Preparation uses the same old-unit local term and normalization in
the limiting centered state and in the production step. -/
theorem centeredProductionState_prepared (B : Item5PrimitivePrefix D) (j : ℕ) :
    (B.centeredProductionState j).prepared (fun i : Fin (j + 1) => B.history i.val) (B.source j) =
      B.sourcePrepared j := by
  have h : (B.centeredProductionState j).ordinaryInput
      (fun i : Fin (j + 1) => B.history i.val) = B.ordinaryPrefix j :=
    (B.ordinaryPrefix_eq_local_add_remainder j).symm
  unfold Item5CenteredState.prepared sourcePrepared
  rw [h]
  rfl

/-- The displaced components of a retained color must be summable
at each fixed complete production label. The exterior permutation
and ordered allocation are the original ones. -/
@[expose] def ColorComponentsSummable (B : Item5PrimitivePrefix D)
    (j : ℕ) (e : PosWord) {n : ℕ} (d : Item5FieldColor (n + 1))
    (l : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → Pt) : Prop :=
    let c := d.datum
    let f := e.1 :: e.2
    let H : Hist j := fun i => B.history i.val
    let V := B.centeredProductionState j
    let g := B.paired j
    let lπ (π : Equiv.Perm (Fin (n + 1))) (i : Fin c.external) := l (π (Fin.cast d.external_eq i))
    let xπ (π : Equiv.Perm (Fin (n + 1))) (i : Fin c.external) := x (π (Fin.cast d.external_eq i))
    let S (owner : Fin f.length → Fin (d.siblings + 1)) :=
      Finset.univ.pi (fun i => Item5CenteredState.selection D j (subword f owner i))
    let component (owner : Fin f.length → Fin (d.siblings + 1))
        (b : (i : Fin (d.siblings + 1)) → i ∈ Finset.univ → Item5InputComponent)
        (i : Fin (d.siblings + 1)) :=
      (V.component H (B.source j) (subword f owner i) (b i (Finset.mem_univ i))).displacedRaw D.p
    ∀ π owner (h : ChannelIx c.family) (α : Fin (c.pairs + c.pairs + c.external) → JetLeg),
      (∀ i, α (Fin.natAdd (c.pairs + c.pairs) i) = lπ π i) →
      ∀ b ∈ S owner, Summable (item5RawWickLabelRow h c.mask (component owner b) g.value α (xπ π))

/-- The original cutoff supplies the moving center majorants for every
selected component of a retained branching color. The summability
conditions concern the raw limiting contraction used to identify the
signed centered limit with production. -/
theorem tendsto_branchColor_of_cutoffMass_and_componentSummability
    (B : Item5PrimitivePrefix D) (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : PosWord) {n : ℕ} (d : Item5FieldColor (n + 1))
    [Nontrivial (Fin (d.siblings + 1))]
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
    let H : Hist j := fun i => B.history i.val
    let g := B.paired j
    let f := e.1 :: e.2
    B.ColorComponentsSummable j e d l x →
    Tendsto (fun F : Item5Cutoff => d.finiteCoefficient (B.centeredPrefix F.1 j) H
      (B.source j) (F.1.lattice j) g f l x)
      Item5Cutoff.exhaustion (𝓝 (d.productionCoefficient g (B.sourcePrepared j) f l x)) := by
  intro H g f hcomponent
  let c := d.datum
  let V := B.centeredProductionState j
  let lπ (π : Equiv.Perm (Fin (n + 1))) (i : Fin c.external) := l (π (Fin.cast d.external_eq i))
  let xπ (π : Equiv.Perm (Fin (n + 1))) (i : Fin c.external) := x (π (Fin.cast d.external_eq i))
  let S (owner : Fin f.length → Fin (d.siblings + 1)) :=
    Finset.univ.pi (fun i => Item5CenteredState.selection D j (subword f owner i))
  let cutoffNeBot := Item5Cutoff.exhaustion_neBot
  let VF (F : Item5Cutoff) := B.centeredPrefix F.1 j
  have hV : V.prepared H (B.source j) = B.sourcePrepared j := B.centeredProductionState_prepared j
  rw [← hV]
  apply d.tendsto_finiteCoefficient_of_centeredLimits VF V H (B.source j) g f l x
  intro π
  let Z (F : Item5Cutoff) := (F.1.lattice j).internalAt (xπ π) c.pairs
  have hZ : Tendsto Z Item5Cutoff.exhaustion atTop :=
    Item5Cutoff.tendsto_centers_at j c.pairs (xπ π) (Fin.cast d.external_eq.symm 0)
  have hp k a b y : Tendsto (fun F : Item5Cutoff => (VF F).prepared H (B.source j) k a b y)
      Item5Cutoff.exhaustion (𝓝 (V.prepared H (B.source j) k a b y)) := by
    rw [hV]
    exact B.tendsto_preparedInput_of_remainderLimits j hordinary hsource k a b y
  have heven (i : Fin (d.siblings + 1)) : Even (c.family.words i).length := by
    rw [c.length]
    exact c.even i
  apply Item5CenteredState.tendsto_centeredContraction_of_allocationLimits VF V H
    (B.source j) c.family c.mask g.value f Z (lπ π) (xπ π)
  intro owner
  have hm := B.exists_componentCenterMajorant_of_cutoffMass hValid j e d l x hK hmass owner π
  dsimp only at hm
  let M (h : ChannelIx c.family) (b : (i : Fin (d.siblings + 1)) → i ∈ Finset.univ → Item5InputComponent) :=
    if hb : b ∈ S owner then Classical.choose (hm h b hb) else fun _ => 0
  refine Item5CenteredState.tendsto_preparedContraction_of_dominated VF V H (B.source j)
    f owner c.family heven c.mask g.value 0 c.pivot Z hZ (lπ π) (xπ π) hp hordinary
    (fun h α hα => V.summable_rawPreparedLabel_of_components H (B.source j) f owner c.family h
      c.mask g.value α (xπ π) (hcomponent π owner h α (Finset.mem_filter.mp hα).2))
    (fun h α hα b hb => hcomponent π owner h α (Finset.mem_filter.mp hα).2 b hb) M ?_ ?_ ?_
  · intro h b hb
    change b ∈ S owner at hb
    have hM : M h b = Classical.choose (hm h b hb) := dite_eq_left hb
    change Summable (M h b)
    rw [hM]
    exact (Classical.choose_spec (hm h b hb)).1
  · intro h b z
    by_cases hb : b ∈ S owner
    · simp only [M, dite_eq_left hb]
      exact (Classical.choose_spec (hm h b hb)).2.1 z
    · simp only [M, dite_eq_right hb, le_refl]
  · intro h b hb
    change b ∈ S owner at hb
    have hM : M h b = Classical.choose (hm h b hb) := dite_eq_left hb
    filter_upwards [(Classical.choose_spec (hm h b hb)).2.2] with F hF z hz
    rw [hM]
    exact hF z hz

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
