-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchColorLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FixedSourceSummability
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawProductionSummable

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalSource
import TiltedIsing.Impl.RG.JetKernelOneStepColorGeometry
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Field-pinned prepared components of the production colors -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- At a fixed input degree and pivot, absolute child coefficients admit one
summable majorant in relative coordinates for all pivot positions. -/
@[expose] def Item5FieldSliceMajorized (K : Raw) (n : ℕ) (p : Fin n) : Prop :=
  ∃ A : {z : Fin n → JetLeg × Pt // (z p).2 = 0} → ℝ,
    Summable A ∧ (∀ z, 0 ≤ A z) ∧
      ∀ (t : Pt) (z : {z : Fin n → JetLeg × Pt // (z p).2 = 0}),
        ‖K n (Prod.fst ∘ z.val) (fun k => (z.val k).2 + t)‖ ≤ A z

/-- A coefficient absolutely summable at a fixed source word has a uniform
bound in coordinates pinned at any of its field occurrences. -/
theorem item5FieldSliceMajorized_of_summable (K : Raw) (n : ℕ) (p : Fin n)
    (h : Summable (fun z : Fin n → JetLeg × Pt =>
      ‖K n (Prod.fst ∘ z) (Prod.snd ∘ z)‖)) :
    Item5FieldSliceMajorized K n p :=
  item5_fieldRelativeMajorant_of_summable p _ h (fun _ => norm_nonneg _)

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The actual production color chooses its root from a retained field.
The relative majorants are then needed only at the original allocated
subwords and selected prepared components of that color. -/
theorem colorComponentsSummable_of_fieldSlices
    (B : Item5PrimitivePrefix D) (j : ℕ) (e : PosWord) {n : ℕ}
    (d : Item5FieldColor (n + 1)) (l : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → Pt)
    {κ s c₁ cΓ R : ℝ} (S : SineBranchShellControl (B.paired j) κ s c₁ cΓ R)
    (hκ : 0 ≤ κ) :
    let c := d.datum
    let H : Hist j := fun i => B.history i.val
    let V := B.centeredProductionState j
    (∀ (owner : Fin (e.1 :: e.2).length → Fin (d.siblings + 1))
      (i : Fin (d.siblings + 1)) (a : Item5InputComponent)
      (pivot : Fin (c.family.words i).length),
      a ∈ Item5CenteredState.selection D j (subword (e.1 :: e.2) owner i) →
        Item5FieldSliceMajorized
          ((V.component H (B.source j) (subword (e.1 :: e.2) owner i) a).displacedRaw D.p)
          (c.family.words i).length pivot) →
    B.ColorComponentsSummable j e d l x := by
  intro c H V hSlices
  unfold ColorComponentsSummable
  dsimp only
  intro π owner h α _ b hb
  let pin : Fin c.external := Fin.cast d.external_eq.symm 0
  obtain ⟨root, pivot, hp⟩ := c.retained_pivot_exists pin
  let K (i : Fin (d.siblings + 1)) :=
    (V.component H (B.source j) (subword (e.1 :: e.2) owner i)
      (b i (Finset.mem_univ i))).displacedRaw D.p
  have hs (i : Fin (d.siblings + 1)) :
      Item5FieldSliceMajorized (K i) (c.family.words i).length (pivot i) :=
    hSlices owner i _ (pivot i) (Finset.mem_pi.mp hb i (Finset.mem_univ i))
  let A (i : Fin (d.siblings + 1)) := Classical.choose (hs i)
  have hA (i : Fin (d.siblings + 1)) := Classical.choose_spec (hs i)
  exact item5_rawWickLabel_summable_of_uniformChildren S hκ c.family h c.mask K α
    (fun i => x (π (Fin.cast d.external_eq i))) pin root pivot hp A
    (fun i => (hA i).2.1) (fun i => (hA i).1) (fun i => (hA i).2.2)

end Item5PrimitivePrefix

private theorem item5_sourceLocal_summable (e : CoefficientRgEdge) (a : Fin 2 → Fin 2 → ℂ)
    (n : ℕ) :
    Summable (fun z : Fin n → JetLeg × Pt =>
      ‖sourceLocal e a n (Prod.fst ∘ z) (Prod.snd ∘ z)‖) := by
  by_cases hn : n = 2
  · subst n
    let Z (l : Fin 2 → JetLeg) (i : Fin 2) := (l i, anchor e)
    refine summable_of_ne_finset_zero (s := Finset.univ.image Z) fun z hz => ?_
    have hlocal : Prod.snd ∘ z ≠ fun _ => anchor e := by
      intro h
      apply hz
      refine Finset.mem_image.mpr ⟨Prod.fst ∘ z, Finset.mem_univ _, ?_⟩
      funext i
      exact Prod.ext rfl (congrFun h i).symm
    rw [item5_sourceLocal_eq_zero_of_unsupported e a _ _ (fun hp => hlocal hp.2), norm_zero]
  · have hzero (z : Fin n → JetLeg × Pt) :
        sourceLocal e a n (Prod.fst ∘ z) (Prod.snd ∘ z) = 0 := by
      simp only [sourceLocal, liftBilinear, sourceRGRawSector, hn, dite_false]
    simp only [hzero, norm_zero, summable_zero]

/-- A selected component on a positive allocated word is absolutely
summable at every fixed degree with at least two fields. The production
normalizer is a fixed scalar at this degree. The additional running local
entry has finite absolute support at the actual source edge. -/
theorem Item5CenteredState.summable_positiveComponent_of_envelope
    {D : KernelChart} {j m n : ℕ} (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : Fin (m + 1) → CoefficientRgEdge)
    (a : Item5InputComponent) (ha : a ∈ selection D j (List.ofFn e))
    (κ b s t : ℝ) (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t) {cap : ENNReal} (hcap : cap < ⊤)
    (hEnv : Env (fun u (r : Item5RelativeSourceSlot m) =>
      let p := r.atAnchor u
      r.weight κ b s t u * ‖Item5Expansion.positiveWords V.source p.word p.degree p.legs p.positions‖ₑ) cap) :
    Summable (fun z : Fin (n + 2) → JetLeg × Pt =>
      ‖((V.component H Γ (List.ofFn e) a).displacedRaw D.p) (n + 2)
        (Prod.fst ∘ z) (Prod.snd ∘ z)‖) := by
  let f := List.ofFn e
  have hf : f ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp [f] at hlen
  have hsplit : ¬ (D.loc = .sine ∧ j ≠ 0 ∧ f = []) := fun h => hf h.2.2
  have ha' : a = .regular := by
    simpa only [selection, show List.ofFn e = f from rfl, ite_eq_right hsplit,
      Finset.mem_singleton] using ha
  let p : PosWord := (f.head hf, f.tail)
  have hp : p.1 :: p.2 = f := List.cons_head_tail hf
  have he : Item5Expansion.positiveWords V.source f = V.source p := by
    rw [← hp]
    rfl
  have hsource := item5_fixedSource_summable_of_envelope
    (n := n) (Item5Expansion.positiveWords V.source) e κ b s t hκ hb ht hcap hEnv
  change Summable (fun z : Fin (n + 2) → JetLeg × Pt =>
    ‖Item5Expansion.positiveWords V.source f _ (Prod.fst ∘ z) (Prod.snd ∘ z)‖) at hsource
  rw [he] at hsource
  let ζ := 1 + KernelChart.z H
  let L : Raw := if j ≠ 0 ∧ p.2 = [] then sourceLocal p.1 (Γ p.1) else 0
  have hL : Summable (fun z : Fin (n + 2) → JetLeg × Pt =>
    ‖L _ (Prod.fst ∘ z) (Prod.snd ∘ z)‖) := by
    unfold L
    split
    · exact item5_sourceLocal_summable _ _ _
    · simpa only [Pi.zero_apply, norm_zero] using
        (summable_zero : Summable (fun _ : Fin (n + 2) → JetLeg × Pt => (0 : ℝ)))
  have heval : (V.component H Γ f a).displacedRaw D.p =
      sourceRGRawAdd (sourceRGRawNormalize ζ (V.source p)) L := by
    subst a
    simp only [component, ite_eq_right hsplit, Item5InputComponent.Value.displacedRaw]
    rw [← hp]
    rfl
  change Summable (fun z : Fin (n + 2) → JetLeg × Pt =>
    ‖((V.component H Γ f a).displacedRaw D.p) _ (Prod.fst ∘ z) (Prod.snd ∘ z)‖)
  rw [heval]
  apply ((hsource.mul_left ‖ζ⁻¹ ^ ((n + 2) / 2)‖).add hL).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro z
  change ‖ζ⁻¹ ^ ((n + 2) / 2) * V.source p _ (Prod.fst ∘ z) (Prod.snd ∘ z) +
    L _ (Prod.fst ∘ z) (Prod.snd ∘ z)‖ ≤ _
  rw [← norm_mul]
  apply norm_add_le

end TiltedIsing.Impl.RG.Packet3
