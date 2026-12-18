-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityChartSupports

/-! # Simultaneous candidate-family lifting

See the proof of Lemma 4.10 [`lem:periodic-locality`]: one common chart, rather than unrelated choices of
representatives, identifies the support families in the two coefficient
formulas. This file establishes the finite-set bijection before the
geometric summand predicates are imposed.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance chartFamilySiteEq (Q : FiniteTransverseQuotient) :
    DecidableEq (TransverseQuotientSites Q) := Classical.decEq _
local instance chartFamilySupportEq (Q : FiniteTransverseQuotient) :
    DecidableEq (Finset (TransverseQuotientSites Q)) := Classical.decEq _

/-- Projection is injective on all supports in a common chart. -/
theorem chartSupport_image_injective (Q : FiniteTransverseQuotient) (U : Finset Square)
    (hU : Set.InjOn (QuotientAddGroup.mk (s := Q.periods)) (U : Set Square))
    {S T : Finset Square} (hS : S ⊆ U) (hT : T ⊆ U)
    (he : S.image (QuotientAddGroup.mk (s := Q.periods)) =
      T.image (QuotientAddGroup.mk (s := Q.periods))) : S = T := by
  have h := congrArg (chartSupportLift Q U) he
  rw [chartSupportLift_image_inverse Q U hU S hS,
    chartSupportLift_image_inverse Q U hU T hT] at h
  exact h

/-- Project an entire family using the original quotient map. -/
def chartFamilyProject (Q : FiniteTransverseQuotient)
    (F : Finset (Finset Square)) : Finset (Finset (TransverseQuotientSites Q)) :=
  F.image fun S => S.image (QuotientAddGroup.mk (s := Q.periods))

/-- Membership in the projected family, retaining the actual support map. -/
theorem mem_chartFamilyProject (Q : FiniteTransverseQuotient)
    (F : Finset (Finset Square)) (D : Finset (TransverseQuotientSites Q)) :
    D ∈ chartFamilyProject Q F ↔
      ∃ S ∈ F, S.image (QuotientAddGroup.mk (s := Q.periods)) = D := by
  simp only [chartFamilyProject, Finset.mem_image]

/-- Lift every member through the same finite chart. -/
def chartFamilyLift (Q : FiniteTransverseQuotient) (U : Finset Square)
    (F : Finset (Finset (TransverseQuotientSites Q))) : Finset (Finset Square) :=
  F.image (chartSupportLift Q U)

/-- Families supported in the chart are recovered exactly, including their
number of members and the identities of every support. -/
theorem chartFamilyLift_project (Q : FiniteTransverseQuotient) (U : Finset Square)
    (hU : Set.InjOn (QuotientAddGroup.mk (s := Q.periods)) (U : Set Square))
    (F : Finset (Finset Square)) (hF : ∀ S ∈ F, S ⊆ U) :
    chartFamilyLift Q U (chartFamilyProject Q F) = F := by
  classical
  unfold chartFamilyLift chartFamilyProject
  rw [Finset.image_image]
  calc
    _ = F.image id := Finset.image_congr (fun S hS =>
      chartSupportLift_image_inverse Q U hU S (hF S hS))
    _ = F := Finset.image_id

/-- Every family in the projected chart is obtained from its unique lift. -/
theorem chartFamilyProject_lift (Q : FiniteTransverseQuotient) (U : Finset Square)
    (F : Finset (Finset (TransverseQuotientSites Q)))
    (hF : ∀ D ∈ F, D ⊆ U.image (QuotientAddGroup.mk (s := Q.periods))) :
    chartFamilyProject Q (chartFamilyLift Q U F) = F := by
  classical
  unfold chartFamilyLift chartFamilyProject
  rw [Finset.image_image]
  calc
    _ = F.image id := Finset.image_congr (fun D hD =>
      chartSupportLift_image Q U D (hF D hD))
    _ = F := Finset.image_id

/-- A genuine bijection of ordinary finite support families in the two
charts. Restricting this bijection to the coefficient summands requires
transport of their enlargement, compatibility and overlap tests. -/
def chartFamilyEquiv (Q : FiniteTransverseQuotient) (U : Finset Square)
    (hU : Set.InjOn (QuotientAddGroup.mk (s := Q.periods)) (U : Set Square)) :
    {F : Finset (Finset Square) // ∀ S ∈ F, S ⊆ U} ≃
      {F : Finset (Finset (TransverseQuotientSites Q)) //
        ∀ D ∈ F, D ⊆ U.image (QuotientAddGroup.mk (s := Q.periods))} where
  toFun F := ⟨chartFamilyProject Q F.val, by
    intro D hD
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hD
    exact Finset.image_subset_image (F.property S hS)⟩
  invFun F := ⟨chartFamilyLift Q U F.val, by
    intro S hS
    obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hS
    exact chartSupportLift_subset Q U D⟩
  left_inv F := Subtype.ext (chartFamilyLift_project Q U hU F.val F.property)
  right_inv F := Subtype.ext (chartFamilyProject_lift Q U F.val F.property)

/-- Reindex family products using the support bijection. The local-weight
identity is needed only for actual members of the family. -/
theorem chartFamilyProject_prod (Q : FiniteTransverseQuotient) (U : Finset Square)
    (hU : Set.InjOn (QuotientAddGroup.mk (s := Q.periods)) (U : Set Square))
    (F : Finset (Finset Square)) (hF : ∀ S ∈ F, S ⊆ U)
    (wp : Finset Square → ENNReal) (wq : Finset (TransverseQuotientSites Q) → ENNReal)
    (hw : ∀ S ∈ F, wq (S.image (QuotientAddGroup.mk (s := Q.periods))) = wp S) :
    (∏ D ∈ chartFamilyProject Q F, wq D) = ∏ S ∈ F, wp S := by
  classical
  unfold chartFamilyProject
  rw [Finset.prod_image]
  · exact Finset.prod_congr rfl hw
  · intro S hS T hT he
    exact chartSupport_image_injective Q U hU (hF S hS) (hF T hT) he

end
end TiltedIsing.Impl.RG

