-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RemainderExhaustion
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ScalarExhaustion

/-! # Production observations on the common centered exhaustion -/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5Observation

variable {D : KernelChart}

/-- Exhaust the scalar observation on the actual centered prefix.
The color limits use the production prepared input at that same shell. -/
theorem tendsto_finiteScalar_of_colorLimits
    (B : Item5PrimitivePrefix D) (j : ℕ) (e : PosWord) :
    let VF (F : Item5Cutoff) := B.centeredPrefix F.1 j
    let H : Hist j := fun i => B.history i.val
    let cF (F : Item5Cutoff) (d : Item5VacuumColor) :=
      d.finiteCoefficient (VF F) H (B.source j) (F.1.lattice j) (B.paired j) e
    (∀ d, Tendsto (fun F => cF F d) Item5Cutoff.exhaustion
      (𝓝 (d.productionCoefficient (B.paired j) (B.sourcePrepared j) e))) →
    ∀ M : Item5VacuumColor → ℝ, Summable M → (∀ d, 0 ≤ M d) →
      (∀ᶠ F : Item5Cutoff in Item5Cutoff.exhaustion,
        ∀ d ∈ (F.1.lattice j).vacuum, ‖cF F d‖ ≤ M d) →
      Tendsto (fun F : Item5Cutoff => finite B F.1 F.2 j (.scalar e))
        Item5Cutoff.exhaustion (𝓝 (production B j (.scalar e))) := by
  intro VF H cF hcolor M hM hM₀ hdom
  exact (Item5VacuumColor.tendsto_scalar_and_hasSum_of_colorLimits VF H (B.source j)
    (B.paired j) (B.sourcePrepared j) e hcolor M hM hM₀ hdom).1

/-- Source orders above one pass the untrimmed field limit directly
to the outgoing remainder observation. -/
theorem tendsto_finiteRemainder_of_fieldLimit
    (B : Item5PrimitivePrefix D) (j : ℕ) (e : PosWord) (he : e.2 ≠ [])
    (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (hfield : Tendsto (fun F : Item5Cutoff =>
      (B.centeredPrefix F.1 j).field (j := j) (fun i => B.history i.val) (B.source j)
        (F.1.lattice j) (B.paired j) (e.1 :: e.2) n l x)
      Item5Cutoff.exhaustion
      (𝓝 (orderedField (B.paired j) (B.sourcePrepared j) (e.1 :: e.2) n l x))) :
    Tendsto (fun F : Item5Cutoff => finite B F.1 F.2 j (.remainder e n l x))
      Item5Cutoff.exhaustion (𝓝 (production B j (.remainder e n l x))) := by
  simpa only [finite, production, Item5PrimitivePrefix.centeredPrefix, Item5CenteredState.next,
    Item5PrimitivePrefix.sourcePrefix, Item5PrimitivePrefix.sourcePrepared, he, ite_false] using hfield

/-- On a singleton word the limits use the same sampler on the finite
and production sides. The weighted first moments supply the common
bound for the sampler rows. -/
theorem tendsto_finiteSingletonRemainder_of_dominated
    (B : Item5PrimitivePrefix D) (j : ℕ) (hvalid : D.sampler.Valid D.shell (j + 1))
    (e : CoefficientRgEdge) (A : SourceBilinearKernel) (s : ℝ)
    (hs : 0 < s) (hts : infraredScale D.shell (j + 1) ≤ s) :
    let KF (F : Item5Cutoff) := (B.centeredPrefix F.1 j).field (j := j)
      (fun i => B.history i.val) (B.source j) (F.1.lattice j) (B.paired j) [e]
    let K := orderedField (B.paired j) (B.sourcePrepared j) [e]
    (∀ a, (∑' u : (Fin 2 → JetMultiIndex) × (Fin 2 → Pt), ENNReal.ofReal
      (‖Packet3.bilinear e K a u.1 u.2‖ * s ^ (∑ i, (u.1 i).order) *
        (1 + s * ∑ i, momentumNorm (rgIntegerDisplacement (u.2 i))))) < ⊤) →
    (∀ a, (∑' u : (Fin 2 → JetMultiIndex) × (Fin 2 → Pt), ENNReal.ofReal
      (‖A a u.1 u.2‖ * s ^ (∑ i, (u.1 i).order) *
        (1 + s * ∑ i, momentumNorm (rgIntegerDisplacement (u.2 i))))) < ⊤) →
    (∀ n l x, Tendsto (fun F => KF F n l x) Item5Cutoff.exhaustion (𝓝 (K n l x))) →
    (∀ a, ∀ᶠ F in Item5Cutoff.exhaustion, ∀ x,
      ‖Packet3.bilinear e (KF F) a (fun _ => JetMultiIndex.zero) x -
        Packet3.bilinear e K a (fun _ => JetMultiIndex.zero) x‖ ≤ ‖A a (fun _ => JetMultiIndex.zero) x‖) →
    ∀ n l x, Tendsto (fun F : Item5Cutoff => finite B F.1 F.2 j (.remainder (e, []) n l x))
      Item5Cutoff.exhaustion (𝓝 (production B j (.remainder (e, []) n l x))) := by
  intro KF K hK hA hconv hdom n l x
  have h := D.tendsto_item5FiniteSourceTrim_of_dominated j hvalid e KF K A s hs hts
    hK hA hconv hdom n l x
  simpa only [finite, production, KF, K, Item5PrimitivePrefix.centeredPrefix,
    Item5CenteredState.next, Item5PrimitivePrefix.sourcePrefix, Item5PrimitivePrefix.sourcePrepared,
    ↓reduceIte] using h

private theorem orderedField_eq_prepared_of_degree_lt_two
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (e : SourceWord) {n : ℕ} (hn : n < 2) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    orderedField g U e n l x = U e n l x := by
  have hzero {r : ℕ} (d : JetKernelOneStepColorDatum r) (K : Fin r → Raw) :
      sourceRGRawColorContraction g r d K n l x = 0 := by
    have hd : n ≠ d.external := ne_of_lt (hn.trans_le d.nonconstant)
    exact dite_eq_right hd
  simp only [orderedField, hzero, allocate, mul_zero, Finset.sum_const_zero, tsum_zero, add_zero]

private theorem centeredField_eq_prepared_of_degree_lt_two (V : Item5CenteredState D)
    {j : ℕ} (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : LatticeWindow)
    (g : JetKernelOneStepPairingData D.p) (e : SourceWord)
    {n : ℕ} (hn : n < 2) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    V.field H Γ F g e n l x = V.prepared H Γ e n l x := by
  have hself : F.self n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun d _ =>
    (not_le_of_gt hn) (d.property ▸ d.val.datum.nonconstant)
  have hbranch : F.branch n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun d _ =>
    (not_le_of_gt hn) (d.2.property ▸ d.2.val.nonconstant)
  simp only [Item5CenteredState.field, Item5CenteredState.unalternated, hself, hbranch,
    Finset.sum_empty, add_zero, jetKernelOneStepAlternating, mul_zero, Finset.sum_const_zero]

private theorem centeredSource_eq_sourcePrefix_of_degree_lt_two
    (B : Item5PrimitivePrefix D) (F : Item5JointWindow) (j : ℕ) (e : PosWord)
    {n : ℕ} (hn : n < 2) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    (B.centeredPrefix F j).source e n l x = B.sourcePrefix j e n l x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let V := B.centeredPrefix F j
    let H : Hist j := fun i => B.history i.val
    let U := D.sourceInput (B.state j) (B.sourcePrefix j) (B.source j)
    have htrim (K : Raw) : D.sourceR (j + 1) e.1 K n l x = K n l x := by
      simp only [KernelChart.sourceR, sourceRGRawAdd, sourceRGRawSub, liftBilinear,
        sourceRGRawSector, dite_eq_right (ne_of_lt hn), sub_self, add_zero]
    have hprod : orderedField (B.paired j) U (e.1 :: e.2) n l x = U (e.1 :: e.2) n l x :=
      orderedField_eq_prepared_of_degree_lt_two _ _ _ hn l x
    have hfield := centeredField_eq_prepared_of_degree_lt_two V H (B.source j)
      (F.lattice j) (B.paired j) (e.1 :: e.2) hn l x
    have hp : V.prepared H (B.source j) (e.1 :: e.2) n l x = U (e.1 :: e.2) n l x := by
      simp only [V, H, U, Item5CenteredState.prepared, KernelChart.sourceInput, sourceRGRawAdd,
        sourceRGRawNormalize, ih] <;> rfl
    change (if e.2 = [] then D.item5FiniteSourceTrim (j + 1) (F.sourceTrim j) e.1
      (V.field H (B.source j) (F.lattice j) (B.paired j) (e.1 :: e.2))
      else V.field H (B.source j) (F.lattice j) (B.paired j) (e.1 :: e.2)) n l x =
      (if e.2 = [] then D.sourceR (j + 1) e.1 (orderedField (B.paired j) U (e.1 :: e.2))
        else orderedField (B.paired j) U (e.1 :: e.2)) n l x
    split_ifs <;>
      simp only [D.item5FiniteSourceTrim_eq_of_degree_ne_two _ _ _ _ _ _ _ (ne_of_lt hn),
        htrim, hprod, hfield, hp]

/-- Below degree two the field colors are empty. The literal finite
and production remainder coefficients agree on every successive shell. -/
theorem finiteRemainder_eq_production_of_degree_lt_two
    (B : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ) (e : PosWord)
    {n : ℕ} (hn : n < 2) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    finite B F.1 F.2 j (.remainder e n l x) = production B j (.remainder e n l x) :=
  centeredSource_eq_sourcePrefix_of_degree_lt_two B F.1 (j + 1) e hn l x

/-- Once both one-sided production limits and the absolute chronological
mass bound are available, the actual signed address series has the
production difference as its sum. -/
theorem hasSum_chronological_of_sideLimits
    (X Y : Item5PrimitivePrefix D) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (j : ℕ) (o : Item5Observation) {C : ℝ}
    (hC : ∀ F, let A := addressChronological X Y j o
      ∑ i ∈ A.select F, ‖A.coefficient i‖ ≤ C)
    (hX : Tendsto (fun F : Item5Cutoff => finite X F.1 F.2 j o)
      Item5Cutoff.exhaustion (𝓝 (production X j o)))
    (hY : Tendsto (fun F : Item5Cutoff => finite Y F.1 F.2 j o)
      Item5Cutoff.exhaustion (𝓝 (production Y j o))) :
    let A := addressChronological X Y j o
    HasSum (fun i : A.Supported => A.coefficient i.val) (production Y j o - production X j o) :=
  hasSum_chronological_of_finiteLimit X Y hValid j o hC (hY.sub hX)

end TiltedIsing.Impl.RG.Packet3.Item5Observation
