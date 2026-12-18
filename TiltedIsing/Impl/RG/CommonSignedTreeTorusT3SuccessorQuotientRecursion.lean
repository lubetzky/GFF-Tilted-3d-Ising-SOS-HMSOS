-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SitePreparation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientAddresses

/-! # Finite preparation and nested torus production addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The contribution at an exact receiving word before exterior collection.
Both the lower quotient contraction and the target have raw kernel
units, so their common degree factorial cancels in this transfer. The
production datum already excludes the degree-zero sector. -/
@[expose] noncomputable def QuotientProductionCutoff.receivingWeight {T : RGTorusShape}
    (F : QuotientProductionCutoff T)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (u : Fin F.degree → JetLeg × Q[T])
    (y : Fin F.degree → Q[T]) (v : QuotientWord T) : ℂ :=
  if ⟨F.degree, physicalT3PreparedReceivingWord u y⟩ = v then
    ∏ j, physicalT3PreparedSiteSlot G A k z (u j) (y j)
  else 0

/-- An inherited output reads its primitive owner and slot before applying
the receiving Fourier matrix. The output permutation only changes the
address of that slot in the Wick word. -/
theorem QuotientProductionCutoff.receivingSlot_ownerSlot {T : RGTorusShape}
    (F : QuotientProductionCutoff T)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (w : SourceWord) (u : Fin F.degree → JetLeg × Q[T])
    (p : PhysicalT3ProductionVertex F.family w (physicalT3QuotientWindow Γ[T] F.internal))
    (i : Fin F.degree) :
    let p' := physicalT3QuotientProductionEquiv Γ[T] F.family w F.internal p
    let t := Fin.natAdd (F.pairs + F.pairs) (p'.2.1.symm i)
    let l := (F.childWord w u p (F.family.owner t)).2 (F.family.wordSlot t)
    physicalT3PreparationFieldMap G k z
        (G.projection (physicalNativeShellChart A) k (physicalT3SiteGenerator G A l)) =
      ∑ y : Q[T], physicalT3PreparedSiteSlot G A k z (u i) y •
        physicalT3SiteGenerator G A (((u i).1.1, JetMultiIndex.zero), y) := by
  intro p' t l
  have hl : l = u i := by
    have hs := F.childWord_ownerSlot w u p t
    change l = jetKernelOneStepOccurrences p'.2.2.1.val (Prod.fst ∘ u ∘ p'.2.1)
      (Prod.snd ∘ u ∘ p'.2.1) t at hs
    refine hs.trans ?_
    let a (j : Fin F.degree) := u (p'.2.1 j)
    change Fin.append p'.2.2.1.val a (Fin.natAdd (F.pairs + F.pairs) (p'.2.1.symm i)) = u i
    exact (Fin.append_right p'.2.2.1.val a (p'.2.1.symm i)).trans
      (congrArg u (p'.2.1.apply_symm_apply i))
  rw [hl]
  exact physicalT3PreparedSiteSlot_sum G A k z (u i)

/-- The independently truncated vertex followed by the affine
preparation's inherited part. The separate signed kinetic insertion
is handled at the shell level. -/
@[expose] noncomputable def QuotientProductionCutoff.preparedCoefficient {T : RGTorusShape}
    (F : QuotientProductionCutoff T)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (K : SourceWord → QuotientWord T → ℂ) (w : SourceWord) (v : QuotientWord T) : ℂ :=
  ∑ u ∈ F.outgoing, ∑ y ∈ F.receiving,
    F.receivingWeight G A k z u y v * F.coefficient g K w u

/-- A prepared atom records the outgoing and receiving site assignments,
the native production vertex, and one lower atom for every labelled
child. In particular the one-child no-pair case retains its original
identity carry. -/
@[expose] def QuotientProductionCutoff.PreparedOccurrence {T : RGTorusShape}
    (F : QuotientProductionCutoff T) (w : SourceWord) (v : QuotientWord T)
    (Lower : SourceWord → QuotientWord T → Type) :=
  Σ u : ↥F.outgoing,
    {_y : ↥F.receiving // ⟨F.degree, physicalT3PreparedReceivingWord u.val _y.val⟩ = v} ×
    (Σ p : PhysicalT3ProductionVertex F.family w (physicalT3QuotientWindow Γ[T] F.internal),
      (i : Fin (F.order + 1)) → F.ChildFibre w u.val p i Lower)

noncomputable instance QuotientProductionCutoff.preparedOccurrenceFintype {T : RGTorusShape}
    (F : QuotientProductionCutoff T) (w : SourceWord) (v : QuotientWord T)
    (Lower : SourceWord → QuotientWord T → Type) [∀ w v, Fintype (Lower w v)] :
    Fintype (F.PreparedOccurrence w v Lower) := by
  classical
  unfold QuotientProductionCutoff.PreparedOccurrence
  letI (u : ↥F.outgoing) : Fintype
      {y : ↥F.receiving // (⟨F.degree, physicalT3PreparedReceivingWord u.val y.val⟩ :
        QuotientWord T) = v} := Subtype.fintype _
  infer_instance

/-- One prepared occurrence weight is the original quotient vertex
weight times the child multipliers and the receiving Fourier factors. -/
@[expose] noncomputable def QuotientProductionCutoff.preparedOccurrenceWeight {T : RGTorusShape}
    (F : QuotientProductionCutoff T)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (w : SourceWord) (v : QuotientWord T) {Lower : SourceWord → QuotientWord T → Type}
    (amp : ∀ w v, Lower w v → ℂ) (h : F.PreparedOccurrence w v Lower) : ℂ :=
  F.receivingWeight G A k z h.1.val h.2.1.val.val v *
    (F.vertexWeight g w h.2.2.1 *
      ∏ i, amp (subword w h.2.2.1.1 i) (F.childWord w h.1.val h.2.2.1 i) (h.2.2.2 i).val)

/-- Forward binding at one finite contraction and preparation. A lower
binding at every exact ordered source and site word lifts through the
native quotient production and the receiving assignment simultaneously.
No exterior polynomial is used to identify a child multiplier. -/
theorem QuotientProductionCutoff.preparedCoefficient_eq_occurrenceSum_of_childSum
    {T : RGTorusShape} (F : QuotientProductionCutoff T)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (K : SourceWord → QuotientWord T → ℂ)
    (Lower : SourceWord → QuotientWord T → Type) [∀ w v, Fintype (Lower w v)]
    (amp : ∀ w v, Lower w v → ℂ) (hK : ∀ w v, K w v = ∑ a, amp w v a)
    (w : SourceWord) (v : QuotientWord T) :
    F.preparedCoefficient G A k z g K w v =
      ∑ h : F.PreparedOccurrence w v Lower, F.preparedOccurrenceWeight G A k z g w v amp h := by
  classical
  let H (u : ↥F.outgoing) :=
    Σ p : PhysicalT3ProductionVertex F.family w (physicalT3QuotientWindow Γ[T] F.internal),
      (i : Fin (F.order + 1)) → F.ChildFibre w u.val p i Lower
  let B (u : ↥F.outgoing) :=
    {_y : ↥F.receiving //
      (⟨F.degree, physicalT3PreparedReceivingWord u.val _y.val⟩ : QuotientWord T) = v}
  letI (u : ↥F.outgoing) : Fintype (B u) := by
    unfold B
    exact Subtype.fintype _
  letI (u : ↥F.outgoing) : Fintype (H u) := by
    unfold H
    infer_instance
  let row (u : ↥F.outgoing) (h : H u) :=
    F.vertexWeight g w h.1 *
      ∏ i, amp (subword w h.1.1 i) (F.childWord w u.val h.1 i) (h.2 i).val
  have hc (u : ↥F.outgoing) : F.coefficient g K w u.val = ∑ h : H u, row u h := by
    rw [Fintype.sum_sigma]
    exact F.coefficient_eq_occurrenceSum_of_childSum g K Lower amp hK w u.val
  unfold QuotientProductionCutoff.preparedCoefficient
  change _ = ∑ h : Σ u : ↥F.outgoing, B u × H u,
    F.receivingWeight G A k z h.1.val h.2.1.val.val v * row h.1 h.2.2
  rw [← Finset.sum_coe_sort F.outgoing, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro u _
  change (∑ y ∈ F.receiving, F.receivingWeight G A k z u.val y v * F.coefficient g K w u.val) =
    ∑ t : B u × H u, F.receivingWeight G A k z u.val t.1.val.val v * row u t.2
  rw [hc, Fintype.sum_prod_type, ← Finset.sum_coe_sort F.receiving]
  simp only [← Finset.mul_sum]
  let valid (y : ↥F.receiving) :=
    (⟨F.degree, physicalT3PreparedReceivingWord u.val y.val⟩ : QuotientWord T) = v
  rw [show (∑ y : ↥F.receiving, F.receivingWeight G A k z u.val y.val v * ∑ h : H u, row u h) =
      ∑ y ∈ Finset.univ.filter valid,
        F.receivingWeight G A k z u.val y.val v * ∑ h : H u, row u h from by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : valid y
    · rw [if_pos hy]
    · rw [if_neg hy, QuotientProductionCutoff.receivingWeight, if_neg hy, zero_mul]]
  exact Finset.sum_subtype _ (fun _ => by simp [valid]) _

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

