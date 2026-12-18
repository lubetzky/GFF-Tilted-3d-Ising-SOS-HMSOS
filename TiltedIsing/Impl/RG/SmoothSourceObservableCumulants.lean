-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SmoothSourceJointCumulants
public import TiltedIsing.Impl.RG.AllOrderReferenceSchwartzLattice
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Partition.Finpartition
import TiltedIsing.Impl.RG.TruncatedExpectationMobiusIdentity
import Mathlib.Tactic

/-! # Observable cumulants of summable smooth sources

The law-side joint cumulants in the proof of Proposition 5.56 [`prop:smooth-source-cumulants`] are moment-partition
cumulants of the actual weighted edge observables. Finite-support
approximation converges in the supremum norm.
-/

public section

open Classical Filter MeasureTheory Set
open scoped BigOperators Topology BoundedContinuousFunction

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer

private theorem smoothSource_partition_update {m : ℕ} [DecidableEq (Fin m)]
    {V : Type*} [CommRing V] [Algebra ℂ V] (W : V →ₗ[ℂ] ℂ)
    {π : Finset (Finset (Fin m))} (hπ : IsCoefficientRgSetPartition π)
    {B : Finset (Fin m)} (hB : B ∈ π) {i : Fin m} (hi : i ∈ B)
    (X : Fin m → V) (x : V) :
    (∏ C ∈ π, W (∏ j ∈ C, Function.update X i x j)) =
      (∏ C ∈ π.erase B, W (∏ j ∈ C, X j)) *
        W ((∏ j ∈ B.erase i, X j) * x) := by
  classical
  conv_lhs => rw [← Finset.prod_erase_mul _ _ hB]
  congr 1
  · apply Finset.prod_congr rfl
    intro C hC
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hd := hπ.2.2 B hB C (Finset.mem_of_mem_erase hC) (Finset.ne_of_mem_erase hC).symm
    have hji : j ≠ i := fun he => Finset.disjoint_left.mp hd hi (he ▸ hj)
    rw [Function.update_of_ne hji]
  · congr 1
    rw [← Finset.prod_erase_mul _ _ hi, Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _

private theorem smoothSource_partition_has_block {m : ℕ}
    {π : Finset (Finset (Fin m))} (hπ : IsCoefficientRgSetPartition π) (i : Fin m) :
    ∃ B ∈ π, i ∈ B := by
  apply Finset.mem_biUnion.mp
  rw [hπ.2.1]
  exact Finset.mem_univ _

private noncomputable def smoothSource_partitionMultilinear {m : ℕ}
    {V : Type*} [CommRing V] [Algebra ℂ V] (W : V →ₗ[ℂ] ℂ)
    {π : Finset (Finset (Fin m))} (hπ : IsCoefficientRgSetPartition π) :
    MultilinearMap ℂ (fun _ : Fin m => V) ℂ where
  toFun X := ∏ B ∈ π, W (∏ i ∈ B, X i)
  map_update_add' X i x y := by
    obtain ⟨B, hB, hi⟩ := smoothSource_partition_has_block hπ i
    simp only [smoothSource_partition_update W hπ hB hi, mul_add, map_add]
  map_update_smul' X i c x := by
    obtain ⟨B, hB, hi⟩ := smoothSource_partition_has_block hπ i
    simp only [smoothSource_partition_update W hπ hB hi, mul_smul_comm, map_smul]

private noncomputable def smoothSource_expectation (ν : StationaryErgodicLozengeLaw) :
    (PlaneHoneycombMatching →ᵇ ℂ) →L[ℂ] ℂ := by
  letI := ν.probability
  have hInt (f : PlaneHoneycombMatching →ᵇ ℂ) : Integrable f ν.measure := by
    exact (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
      (ae_of_all _ f.norm_coe_le_norm)
  let W : (PlaneHoneycombMatching →ᵇ ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ M, f M ∂ν.measure
      map_add' := fun f g => integral_add (hInt f) (hInt g)
      map_smul' := fun c f => integral_smul c (fun M => f M) }
  exact W.mkContinuous 1 (fun f => by
    simpa [W] using norm_integral_le_of_norm_le_const (μ := ν.measure)
      (ae_of_all _ f.norm_coe_le_norm))

private theorem smoothSource_expectation_apply (ν : StationaryErgodicLozengeLaw)
    (f : PlaneHoneycombMatching →ᵇ ℂ) :
    smoothSource_expectation ν f = ∫ M, f M ∂ν.measure := rfl

/-- Joint observable cumulant in the moment-partition convention of the
bulk source functional. Each independently marked profile is one slot. -/
noncomputable def smoothSource_observableCumulant
    (ν : StationaryErgodicLozengeLaw) (m : ℕ) :
    MultilinearMap ℂ (fun _ : Fin m => PlaneHoneycombMatching →ᵇ ℂ) ℂ := by
  classical
  exact ∑ π : Finset (Finset (Fin m)),
    if h : IsCoefficientRgSetPartition π then
      (((-1 : ℂ) ^ (π.card - 1)) * (Nat.factorial (π.card - 1) : ℂ)) •
        smoothSource_partitionMultilinear (smoothSource_expectation ν).toLinearMap h
    else 0

/-- The moment-partition law cumulant of bounded continuous observables
is continuous in the supremum norms. -/
theorem smoothSource_observableCumulant_continuous
    (ν : StationaryErgodicLozengeLaw) (m : ℕ) :
    Continuous (smoothSource_observableCumulant ν m) := by
  classical
  change Continuous (fun X => smoothSource_observableCumulant ν m X)
  unfold smoothSource_observableCumulant
  simp only [sum_apply]
  apply continuous_finset_sum
  intro π _
  split_ifs with h
  · change Continuous (fun X : Fin m → PlaneHoneycombMatching →ᵇ ℂ =>
      (((-1 : ℂ) ^ (π.card - 1)) * (Nat.factorial (π.card - 1) : ℂ)) *
        (∏ B ∈ π, smoothSource_expectation ν (∏ i ∈ B, X i)))
    apply continuous_const.mul
    change Continuous (fun X : Fin m → PlaneHoneycombMatching →ᵇ ℂ =>
      ∏ B ∈ π, smoothSource_expectation ν (∏ i ∈ B, X i))
    exact continuous_finset_prod _ fun B _ =>
      (smoothSource_expectation ν).continuous.comp (continuous_finset_prod _ fun i _ => continuous_apply i)
  · exact continuous_const

/-- The physical edge indicator as a bounded continuous complex observable. -/
@[expose] noncomputable def smoothSource_edgeIndicator (e : CoefficientRgEdge) :
    PlaneHoneycombMatching →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun M => (coefficientRgEdgeIndicator M e : ℂ))
    (by
      let f : Fin 3 → ℂ := fun i => if i = e.2 then 1 else 0
      have h : Continuous (fun M : PlaneHoneycombMatching => M.val (blackVertex e.1)) :=
        (continuous_apply (blackVertex e.1)).comp continuous_subtype_val
      have hf : (fun M : PlaneHoneycombMatching => (coefficientRgEdgeIndicator M e : ℂ)) =
          f ∘ (fun M : PlaneHoneycombMatching => M.val (blackVertex e.1)) := by
        funext M
        simp only [coefficientRgEdgeIndicator, f, Function.comp_apply]
        split_ifs <;> norm_num
      rw [hf]
      exact (continuous_of_discreteTopology : Continuous f).comp h)
    1 (fun M => by simp only [coefficientRgEdgeIndicator]; split_ifs <;> norm_num)

private theorem smoothSource_edgeIndicator_norm_le (e : CoefficientRgEdge) :
    ‖smoothSource_edgeIndicator e‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).2 fun M => by
    simp only [smoothSource_edgeIndicator, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      coefficientRgEdgeIndicator]
    split_ifs <;> norm_num

/-- The full uncentered weighted observable is the absolutely
convergent sum of oriented edge indicators. -/
@[expose] noncomputable def smoothSource_observable (A : CoefficientRgEdge → ℂ) :
    PlaneHoneycombMatching →ᵇ ℂ := ∑' e, A e • smoothSource_edgeIndicator e

private theorem smoothSource_observable_tendsto (A : CoefficientRgEdge → ℂ)
    (hA : Summable (fun e => ‖A e‖)) :
    Tendsto (fun F : Finset CoefficientRgEdge => ∑ e ∈ F, A e • smoothSource_edgeIndicator e)
      atTop (𝓝 (smoothSource_observable A)) := by
  have hMajor : Summable (fun e => ‖A e • smoothSource_edgeIndicator e‖) := by
    refine hA.of_nonneg_of_le (fun _ => norm_nonneg _) fun e => ?_
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (smoothSource_edgeIndicator_norm_le e)
  exact hMajor.of_norm.hasSum

private theorem smoothSource_observableCumulant_edges
    (ν : StationaryErgodicLozengeLaw) {m : ℕ} (hm : 1 ≤ m)
    (e : Fin m → CoefficientRgEdge) :
    smoothSource_observableCumulant ν m (fun i => smoothSource_edgeIndicator (e i)) =
      (coefficientRgEdgeCumulant ν m e : ℂ) := by
  classical
  rw [smoothSource_observableCumulant, coefficientRgEdgeCumulant, dite_eq_right (by omega : m ≠ 0)]
  simp only [sum_apply, Complex.ofReal_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hπ : IsCoefficientRgSetPartition π
  · simp only [hπ, dite_true, ite_true, smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_natCast, Complex.ofReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun B _ => ?_
    change smoothSource_expectation ν _ = (coefficientRgEdgeBlockMoment ν e B : ℂ)
    rw [smoothSource_expectation_apply, coefficientRgEdgeBlockMoment, ← integral_complex_ofReal]
    congr 1
    funext M
    rw [BoundedContinuousFunction.prod_apply, Complex.ofReal_prod]
    rfl
  · simp [hπ]

/-- Finite physical source derivatives are joint cumulants of the
finite weighted observables, including all contact terms. -/
theorem smoothSource_jointDerivative_eq_observableCumulant
    (ν : StationaryErgodicLozengeLaw) (B : CoefficientRgBulkSourceResponseData ν)
    {m : ℕ} (hm : 1 ≤ m) (F : Finset CoefficientRgEdge)
    (A : Fin m → CoefficientRgEdge → ℂ) :
    iteratedFDeriv ℂ m (B.sourceFunctional F).limit 0 (fun i e => A i e.val) =
      smoothSource_observableCumulant ν m
        (fun i => ∑ e ∈ F, A i e • smoothSource_edgeIndicator e) := by
  classical
  rw [smoothSource_jointDerivative_eq_weightedEdgeCumulants B hm F]
  have h := (smoothSource_observableCumulant ν m).map_sum fun i (e : {e // e ∈ F}) =>
    A i e.val • smoothSource_edgeIndicator e.val
  have hInner (i : Fin m) :
      (∑ e : {e // e ∈ F}, A i e.val • smoothSource_edgeIndicator e.val) =
        ∑ e ∈ F, A i e • smoothSource_edgeIndicator e :=
    F.sum_coe_sort (fun e => A i e • smoothSource_edgeIndicator e)
  simp_rw [hInner] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro e _
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, smoothSource_observableCumulant_edges ν hm]

/-- The contact-inclusive joint coefficient is the actual cumulant
of the full weighted observables, by finite-support approximation. -/
theorem smoothSource_weightedEdgeCumulant_eq_observableCumulant
    (ν : StationaryErgodicLozengeLaw) (B : CoefficientRgBulkSourceResponseData ν)
    {m : ℕ} (hm : 2 ≤ m) (A : Fin m → CoefficientRgEdge → ℂ)
    (hA : ∀ i, Summable (fun e => ‖A i e‖)) :
    (∑' e : Fin m → CoefficientRgEdge,
        (∏ i, A i (e i)) * (coefficientRgEdgeCumulant ν m e : ℂ)) =
      smoothSource_observableCumulant ν m (fun i => smoothSource_observable (A i)) := by
  have hObs := (smoothSource_observableCumulant_continuous ν m).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun i => smoothSource_observable_tendsto (A i) (hA i))
  exact tendsto_nhds_unique (smoothSource_jointDerivative_tendsto_weightedEdgeCumulant B hm A hA)
    (hObs.congr fun F => (smoothSource_jointDerivative_eq_observableCumulant ν B (by omega) F A).symm)

private noncomputable def smoothSource_partitionBlocks {I : Type*} [Fintype I] [DecidableEq I]
    (P : Setoid I) : Finpartition (Finset.univ : Finset I) := by
  classical
  exact Finpartition.ofSetoid P

private theorem smoothSource_partitionBlocks_part {I : Type*} [Fintype I] [DecidableEq I]
    (P : Setoid I) (a b : I) :
    b ∈ (smoothSource_partitionBlocks P).part a ↔ P a b :=
  Finpartition.mem_part_ofSetoid_iff_rel

private theorem smoothSource_blocks_toSetoid {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finpartition (Finset.univ : Finset I)) :
    (smoothSource_partitionBlocks (Setoid.ker A.part)).parts = A.parts := by
  ext B
  constructor
  · intro hB
    obtain ⟨a, ha⟩ := (smoothSource_partitionBlocks (Setoid.ker A.part)).nonempty_of_mem_parts hB
    have he : (smoothSource_partitionBlocks (Setoid.ker A.part)).part a = A.part a := by
      ext b
      rw [smoothSource_partitionBlocks_part, A.mem_part_iff_part_eq_part (by simp) (by simp)]
      exact eq_comm
    rw [← (smoothSource_partitionBlocks (Setoid.ker A.part)).part_eq_of_mem hB ha, he]
    simp
  · intro hB
    obtain ⟨a, ha⟩ := A.nonempty_of_mem_parts hB
    have he : (smoothSource_partitionBlocks (Setoid.ker A.part)).part a = B := by
      ext b
      rw [smoothSource_partitionBlocks_part]
      change A.part a = A.part b ↔ b ∈ B
      rw [A.part_eq_of_mem hB ha, eq_comm, A.part_eq_iff_mem hB]
    rw [← he]
    simp

private noncomputable def smoothSource_setoidPartitions (m : ℕ) :
    Setoid (Fin m) ≃ {π // IsCoefficientRgSetPartition (m := m) π} := by
  classical
  let hPart (π : Finset (Finset (Fin m))) (h : IsCoefficientRgSetPartition π) :
      Finpartition (Finset.univ : Finset (Fin m)) :=
    { parts := π
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr
        (fun _ hB _ hC hne => h.2.2 _ hB _ hC hne)
      sup_parts := by
        rw [Finset.sup_eq_biUnion]
        exact h.2.1
      bot_notMem := fun he => Finset.not_nonempty_empty (h.1 ∅ he) }
  have hValid (P : Setoid (Fin m)) :
      IsCoefficientRgSetPartition (smoothSource_partitionBlocks P).parts := by
    let A := smoothSource_partitionBlocks P
    exact ⟨fun _ hB => A.nonempty_of_mem_parts hB, by
      change A.parts.biUnion id = _
      rw [← Finset.sup_eq_biUnion]
      exact A.sup_parts, fun _ hB _ hC hne => A.disjoint hB hC hne⟩
  refine
    { toFun := fun P => ⟨(smoothSource_partitionBlocks P).parts, hValid P⟩
      invFun := fun π => Setoid.ker (hPart π.val π.property).part
      left_inv := ?_
      right_inv := ?_ }
  · intro P
    let A := smoothSource_partitionBlocks P
    have hA (h : IsCoefficientRgSetPartition A.parts) : hPart A.parts h = A := by
      ext1
      rfl
    change Setoid.ker (hPart A.parts (hValid P)).part = P
    rw [hA (hValid P)]
    apply Setoid.ext
    intro a b
    change A.part a = A.part b ↔ P a b
    rw [← smoothSource_partitionBlocks_part]
    exact ((A.mem_part_iff_part_eq_part (by simp) (by simp)).trans eq_comm).symm
  · intro π
    apply Subtype.ext
    change (smoothSource_partitionBlocks (Setoid.ker (hPart π.val π.property).part)).parts = π.val
    exact smoothSource_blocks_toSetoid (hPart π.val π.property)

private theorem smoothSource_partitionBlocks_card {I : Type*} [Fintype I] [DecidableEq I]
    (P : Setoid I) :
    (smoothSource_partitionBlocks P).parts.card = Fintype.card (Quotient P) := by
  classical
  let A := smoothSource_partitionBlocks P
  let q : Quotient P → {B // B ∈ A.parts} := Quotient.lift
    (fun a => ⟨A.part a, by simp⟩) (fun a b hab => Subtype.ext
      ((A.mem_part_iff_part_eq_part (by simp) (by simp)).mp
        ((smoothSource_partitionBlocks_part P b a).mpr (P.symm' hab))))
  have hq : Function.Bijective q := by
    constructor
    · intro a b h
      induction a using Quotient.inductionOn with
      | h a =>
        induction b using Quotient.inductionOn with
        | h b =>
          apply Quotient.sound
          have he : A.part a = A.part b := congrArg Subtype.val h
          exact (smoothSource_partitionBlocks_part P a b).1
            ((A.mem_part_iff_part_eq_part (by simp) (by simp)).2 he.symm)
    · rintro ⟨B, hB⟩
      obtain ⟨a, ha⟩ := A.nonempty_of_mem_parts hB
      exact ⟨Quotient.mk P a, Subtype.ext (A.part_eq_of_mem hB ha)⟩
  simpa using (Fintype.card_congr (Equiv.ofBijective q hq)).symm

private theorem smoothSource_mobius_sum_inf_eq_zero {I : Type*} [Fintype I] [LinearOrder I]
    [Nonempty I] (R : Setoid I) (hR : R ≠ ⊤) (f : Setoid I → ℂ) :
    (∑ P : Setoid I, gaussianOrderedPartitionCoefficient P * f (P ⊓ R)) = 0 := by
  classical
  let w (Q : Setoid I) := ∑ P : Setoid I,
    if P ⊓ R = Q then gaussianOrderedPartitionCoefficient P else 0
  have hCoarse (Q : Setoid I) : (∑ T : Setoid I, if Q ≤ T then w T else 0) = 0 := by
    calc
      _ = ∑ T : Setoid I, ∑ P : Setoid I,
          if Q ≤ T ∧ P ⊓ R = T then gaussianOrderedPartitionCoefficient P else 0 := by
        apply Finset.sum_congr rfl
        intro T _
        by_cases h : Q ≤ T <;> simp [w, h]
      _ = ∑ P : Setoid I, if Q ≤ (P ⊓ R) then gaussianOrderedPartitionCoefficient P else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro P _
        rw [Finset.sum_eq_single (P ⊓ R)]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · simp
      _ = 0 := by
        simp only [le_inf_iff]
        by_cases h : Q ≤ R
        · have hQ : Q ≠ ⊤ := fun he => hR (top_le_iff.mp (he ▸ h))
          simp only [h, and_true, gaussianOrderedPartitionCoefficient_coarsening, ite_eq_right hQ]
        · simp [h]
  have hZero (Q : Setoid I) : w Q = 0 := by
    have h := IncidenceAlgebra.moebius_inversion_top w (fun _ => (0 : ℂ))
      (fun Q => by rw [← hCoarse Q, ← Finset.sum_filter, Finset.filter_le_eq_Ici]) Q
    simpa using h
  calc
    _ = ∑ P : Setoid I, ∑ Q : Setoid I,
        if P ⊓ R = Q then gaussianOrderedPartitionCoefficient P * f Q else 0 := by
      apply Finset.sum_congr rfl
      intro P _
      symm
      rw [Finset.sum_eq_single (P ⊓ R)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    _ = ∑ Q : Setoid I, w Q * f Q := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro Q _
      dsimp only [w]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun P _ => by split_ifs <;> simp_all
    _ = 0 := by simp [hZero]

private theorem smoothSource_partitionMoment_inf {I V : Type*} [Fintype I] [DecidableEq I]
    [CommMonoid V]
    (E : V → ℂ) (hE : E 1 = 1) (X : I → V) (i : I) (hXi : X i = 1)
    (P : Setoid I) :
    let R := Setoid.ker (fun a : I => a = i)
    let M (Q : Setoid I) := ∏ B ∈ (smoothSource_partitionBlocks Q).parts, E (∏ a ∈ B, X a)
    M P = M (P ⊓ R) := by
  classical
  intro R M
  let A := smoothSource_partitionBlocks P
  let B := smoothSource_partitionBlocks (P ⊓ R)
  let F (s : Finset I) := E (∏ a ∈ s, X a)
  have hEmpty : F ∅ = 1 := by simp [F, hE]
  have hSingle : F {i} = 1 := by simp [F, hXi, hE]
  have hi : B.part i = {i} := by
    ext a
    change a ∈ (smoothSource_partitionBlocks (P ⊓ R)).part i ↔ a ∈ ({i} : Finset I)
    rw [smoothSource_partitionBlocks_part]
    change P i a ∧ (i = i) = (a = i) ↔ a ∈ ({i} : Finset I)
    simp only [Finset.mem_singleton]
    constructor
    · intro h
      exact Eq.mp h.2 True.intro
    · rintro rfl
      exact ⟨P.refl _, propext ⟨fun _ => rfl, fun _ => trivial⟩⟩
  have hPart (a : I) (ha : a ≠ i) : B.part a = (A.part a).erase i := by
    ext b
    change b ∈ (smoothSource_partitionBlocks (P ⊓ R)).part a ↔
      b ∈ ((smoothSource_partitionBlocks P).part a).erase i
    rw [Finset.mem_erase, smoothSource_partitionBlocks_part, smoothSource_partitionBlocks_part]
    change P a b ∧ (a = i) = (b = i) ↔ b ≠ i ∧ P a b
    simp [ha, and_comm]
  have hImage : (A.parts.image (fun C => C.erase i)).erase ∅ = B.parts.erase {i} := by
    ext C
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, D, hD, rfl⟩
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hai := (Finset.mem_erase.mp ha).1
      have hDa := A.part_eq_of_mem hD (Finset.mem_of_mem_erase ha)
      have he := (hPart a hai).trans (congrArg (fun U : Finset I => U.erase i) hDa)
      refine ⟨fun eq => hai (Finset.mem_singleton.mp (eq ▸ ha)), ?_⟩
      rw [← he]
      simp
    · rintro ⟨hne, hC⟩
      obtain ⟨a, ha⟩ := B.nonempty_of_mem_parts hC
      have hCa := B.part_eq_of_mem hC ha
      have hai : a ≠ i := by
        intro eq
        exact hne (hCa.symm.trans (eq ▸ hi))
      refine ⟨B.ne_empty hC, A.part a, by simp, ?_⟩
      exact (hPart a hai).symm.trans hCa
  have hErase (C : Finset I) : F (C.erase i) = F C := by
    by_cases h : i ∈ C
    · unfold F
      rw [← Finset.prod_erase_mul _ _ h, hXi, mul_one]
    · rw [Finset.erase_eq_of_notMem h]
  have hImgProd : (∏ C ∈ A.parts.image (fun C => C.erase i), F C) = ∏ C ∈ A.parts, F C := by
    rw [Finset.prod_image_of_pairwise_eq_one (g := F)]
    · exact Finset.prod_congr rfl fun C _ => hErase C
    · intro C hC D hD hCD hEq
      have he : C.erase i = ∅ := by
        by_contra h
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr h
        have ha' := hEq ▸ ha
        exact Finset.disjoint_left.mp (A.disjoint hC hD hCD)
          (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase ha')
      rw [he, hEmpty]
  have hEraseOne (V : Finset (Finset I)) (C : Finset I) (h : F C = 1) :
      (∏ D ∈ V.erase C, F D) = ∏ D ∈ V, F D := by
    by_cases hm : C ∈ V
    · rw [← Finset.prod_erase_mul _ _ hm, h, mul_one]
    · rw [Finset.erase_eq_of_notMem hm]
  change (∏ C ∈ A.parts, F C) = ∏ C ∈ B.parts, F C
  rw [← hImgProd, ← hEraseOne _ ∅ hEmpty, hImage, hEraseOne _ {i} hSingle]

private theorem smoothSource_observableCumulant_eq_zero_of_one_slot
    (ν : StationaryErgodicLozengeLaw) {m : ℕ} (hm : 2 ≤ m)
    (X : Fin m → PlaneHoneycombMatching →ᵇ ℂ) (i : Fin m) (hi : X i = 1) :
    smoothSource_observableCumulant ν m X = 0 := by
  classical
  letI : Nonempty (Fin m) := ⟨i⟩
  let E := smoothSource_expectation ν
  have hE : E 1 = 1 := by
    letI := ν.probability
    simp [E, smoothSource_expectation_apply]
  let R := Setoid.ker (fun a : Fin m => a = i)
  have hR : R ≠ ⊤ := by
    intro he
    let a : Fin m := ⟨0, by omega⟩
    let b : Fin m := ⟨1, by omega⟩
    have hab : a ≠ b := fun eq => by
      have := congrArg Fin.val eq
      simp [a, b] at this
    have hq (j : Fin m) : (i = i) = (j = i) := show R i j from he.symm ▸ trivial
    exact hab ((Eq.mp (hq a) rfl).trans (Eq.mp (hq b) rfl).symm)
  let M (P : Setoid (Fin m)) :=
    ∏ B ∈ (smoothSource_partitionBlocks P).parts, E (∏ a ∈ B, X a)
  let C (π : Finset (Finset (Fin m))) :=
    (((-1 : ℂ) ^ (π.card - 1)) * (Nat.factorial (π.card - 1) : ℂ)) *
      ∏ B ∈ π, E (∏ a ∈ B, X a)
  have hSum : smoothSource_observableCumulant ν m X =
      ∑ P : Setoid (Fin m), gaussianOrderedPartitionCoefficient P * M P := by
    unfold smoothSource_observableCumulant
    simp only [MultilinearMap.sum_apply]
    trans ∑ π : {π // IsCoefficientRgSetPartition (m := m) π}, C π.val
    · rw [← Finset.sum_subtype ((Finset.univ : Finset (Finset (Finset (Fin m)))).filter
        IsCoefficientRgSetPartition) (fun π => by simp) C, Finset.sum_filter]
      refine Finset.sum_congr rfl fun π _ => ?_
      by_cases hp : IsCoefficientRgSetPartition π <;>
        simp [hp, C, E, smoothSource_partitionMultilinear]
    · symm
      apply Fintype.sum_equiv (smoothSource_setoidPartitions m)
      intro Q
      rw [gaussianOrderedPartitionCoefficient_eq, ← smoothSource_partitionBlocks_card]
      simp [smoothSource_setoidPartitions, C, M]
  rw [hSum]
  refine Eq.trans (Finset.sum_congr rfl fun P _ => ?_)
    (smoothSource_mobius_sum_inf_eq_zero R hR M)
  rw [show M P = M (P ⊓ R) from smoothSource_partitionMoment_inf E hE X i hi P]

/-- The centered observable in eq. (5.78) [`eq:smooth-edge-source`]. The subtracted
constant is the expectation of the absolutely summable weighted field. -/
@[expose] noncomputable def smoothSource_centeredObservable (ν : StationaryErgodicLozengeLaw)
    (A : CoefficientRgEdge → ℂ) : PlaneHoneycombMatching →ᵇ ℂ :=
  smoothSource_observable A - (∫ M, smoothSource_observable A M ∂ν.measure) • 1

/-- The centered observable is also the edgewise sum of the indicators
minus their expectations. For a stationary law the edge expectation
depends only on the orientation, giving the subtraction in eq. (5.78) [`eq:smooth-edge-source`]. -/
theorem smoothSource_centeredObservable_eq_edgewise
    (ν : StationaryErgodicLozengeLaw) (A : CoefficientRgEdge → ℂ)
    (hA : Summable (fun e => ‖A e‖)) :
    smoothSource_centeredObservable ν A =
      ∑' e, A e • (smoothSource_edgeIndicator e -
        (∫ M, smoothSource_edgeIndicator e M ∂ν.measure) • 1) := by
  let W := smoothSource_expectation ν
  let C := (ContinuousLinearMap.id ℂ (PlaneHoneycombMatching →ᵇ ℂ)) -
    W.smulRight (1 : PlaneHoneycombMatching →ᵇ ℂ)
  have hMajor : Summable (fun e => ‖A e • smoothSource_edgeIndicator e‖) := by
    refine hA.of_nonneg_of_le (fun _ => norm_nonneg _) fun e => ?_
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (smoothSource_edgeIndicator_norm_le e)
  have hTerm := hMajor.of_norm
  change C (∑' e, A e • smoothSource_edgeIndicator e) = _
  rw [C.map_tsum hTerm]
  apply tsum_congr
  intro e
  rw [map_smul]
  rfl

/-- Replacing each marked observable by its centered version does
not change a joint cumulant of order at least two. A constant in
any marked slot cancels in the partition sum. -/
theorem smoothSource_centeredCumulant_eq
    (ν : StationaryErgodicLozengeLaw) {m : ℕ} (hm : 2 ≤ m)
    (A : Fin m → CoefficientRgEdge → ℂ) :
    smoothSource_observableCumulant ν m (fun i => smoothSource_centeredObservable ν (A i)) =
      smoothSource_observableCumulant ν m (fun i => smoothSource_observable (A i)) := by
  classical
  let U (i : Fin m) := smoothSource_observable (A i)
  let c (i : Fin m) := -∫ M, U i M ∂ν.measure
  let V (i : Fin m) : PlaneHoneycombMatching →ᵇ ℂ := c i • 1
  let W := smoothSource_observableCumulant ν m
  change W (fun i => U i - (∫ M, U i M ∂ν.measure) • 1) = W U
  have h : (fun i => U i - (∫ M, U i M ∂ν.measure) • 1) = U + V := by
    funext i
    simp [V, c, sub_eq_add_neg]
  rw [h, W.map_add_univ, Finset.sum_eq_single Finset.univ]
  · simp
  · intro B _ hB
    obtain ⟨i, hi⟩ : ∃ i : Fin m, i ∉ B := by
      by_contra! hAll
      exact hB (Finset.eq_univ_of_forall hAll)
    let X := B.piecewise U V
    have hXi : X i = c i • 1 := Finset.piecewise_eq_of_notMem _ _ _ hi
    change W X = 0
    calc
      _ = W (Function.update (Function.update X i 1) i (c i • 1)) := by
        congr 1
        rw [Function.update_idem, ← hXi, Function.update_eq_self]
      _ = c i • W (Function.update X i 1) := by
        rw [Function.update_idem]
        exact W.map_update_smul X i (c i) 1
      _ = 0 := by rw [smoothSource_observableCumulant_eq_zero_of_one_slot ν hm _ i
        (Function.update_self ..), smul_zero]
  · simp

/-- The physical derivative of the finite-support functional tends
to the joint cumulant of the centered full weighted edge observables. -/
theorem smoothSource_jointDerivative_tendsto_centeredCumulant
    (ν : StationaryErgodicLozengeLaw) (B : CoefficientRgBulkSourceResponseData ν)
    {m : ℕ} (hm : 2 ≤ m) (A : Fin m → CoefficientRgEdge → ℂ)
    (hA : ∀ i, Summable (fun e => ‖A i e‖)) :
    Tendsto (fun F => iteratedFDeriv ℂ m (B.sourceFunctional F).limit 0 (fun i e => A i e.val))
      atTop (𝓝 (smoothSource_observableCumulant ν m (fun i => smoothSource_centeredObservable ν (A i)))) := by
  rw [smoothSource_centeredCumulant_eq ν hm A,
    ← smoothSource_weightedEdgeCumulant_eq_observableCumulant ν B hm A hA]
  exact smoothSource_jointDerivative_tendsto_weightedEdgeCumulant B hm A hA

/-- The sampled source `A_k(x,r) = k⁻¹ a_r(x/k)` of eq. (5.78) [`eq:smooth-edge-source`]. -/
@[expose] noncomputable def smoothSource_latticeProfile
    (k : ℝ) (a : Fin 3 → SchwartzMap ReferenceSamplingPlane ℂ)
    (e : CoefficientRgEdge) : ℂ :=
  (k⁻¹ : ℝ) • a e.2 (k⁻¹ • referenceLatticePoint ((finTwoArrowEquiv ℤ).symm e.1))

/-- Schwartz sampling in (eq. (5.78) [`eq:smooth-edge-source`]) is absolutely summable for each
scale, so it defines the full lattice observable in the law. -/
theorem smoothSource_latticeProfile_summable_norm
    {k : ℝ} (hk : 0 < k) (a : Fin 3 → SchwartzMap ReferenceSamplingPlane ℂ) :
    Summable (fun e => ‖smoothSource_latticeProfile k a e‖) := by
  let e : ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 k⁻¹ (inv_ne_zero hk.ne'))
  let b (r : Fin 3) : SchwartzMap ReferenceSamplingPlane ℂ :=
    (k⁻¹ : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (a r)
  let f (p : Fin 3 × (ℤ × ℤ)) := ‖smoothSource_latticeProfile k a (p.2, p.1)‖
  have hDir (r : Fin 3) : Summable (fun z : ℤ × ℤ => f (r,z)) := by
    refine ((finTwoArrowEquiv ℤ).symm.summable_iff.mpr
      (referenceSchwartz_lattice_norm_summable (b r))).congr fun z => ?_
    simp [f, b, e, smoothSource_latticeProfile, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      Complex.real_smul]
  have hSum := (summable_prod_of_nonneg (f := f) (fun _ => norm_nonneg _)).2
    ⟨hDir, (hasSum_fintype _).summable⟩
  exact (Equiv.prodComm (ℤ × ℤ) (Fin 3)).summable_iff.mpr hSum

/-- A cutoff comparison on the actual finite-source derivatives
gives the smooth joint cumulant bound once the fixed-volume reference
pairings vanish. The finite-support threshold may depend on the
reference cutoff. -/
theorem smoothSource_observableCumulant_norm_le_of_cutoffComparison
    (ν : StationaryErgodicLozengeLaw) (B : CoefficientRgBulkSourceResponseData ν)
    {m : ℕ} (hm : 3 ≤ m) (A : Fin m → CoefficientRgEdge → ℂ)
    (hA : ∀ i, Summable (fun e => ‖A i e‖))
    (reference : ℕ → ℂ) (hReference : Tendsto reference atTop (𝓝 0))
    (k C : ℝ)
    (hComp : ∀ᶠ N : ℕ in atTop, ∀ᶠ F : Finset CoefficientRgEdge in atTop,
      ‖iteratedFDeriv ℂ m (B.sourceFunctional F).limit 0 (fun i e => A i e.val) -
        reference N‖ ≤ C * k ^ (-(1 / 128 : ℝ))) :
    ‖smoothSource_observableCumulant ν m (fun i => smoothSource_observable (A i))‖ ≤
      C * k ^ (-(1 / 128 : ℝ)) := by
  let S := smoothSource_observableCumulant ν m (fun i => smoothSource_observable (A i))
  have hL : Tendsto (fun N => S - reference N) atTop (𝓝 S) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => S) atTop (𝓝 S)).sub hReference
  apply le_of_tendsto hL.norm
  filter_upwards [hComp] with N hN
  dsimp only [S]
  rw [← smoothSource_weightedEdgeCumulant_eq_observableCumulant ν B (by omega) A hA]
  exact smoothSource_jointEdgeCumulant_norm_sub_le_of_finiteSources B
    (by omega) A hA (reference N) _ hN

end TiltedIsing.Impl.RG
