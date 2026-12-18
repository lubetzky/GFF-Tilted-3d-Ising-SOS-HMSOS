-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityFamilyInverse
public import TiltedIsing.Impl.Sos.PositiveBudgetLayerSums
public import TiltedIsing.Impl.Sos.TwoStepHistoryAdmissibility

/-! # The inverse construction on actual two-step histories

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Both families are lifted, including the dependent inner
reference. Copying the resulting planar history recovers the original
actual history, rather than merely its pair of sorting equations.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- The actual outer family with its actual intermediate as patched state. -/
def sosSmallLocality_actualOuterPatch
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    SosAxisFamilyPatch n Θ₁ Θ₂ 0 φ.1 h.intermediate :=
  ⟨h.outerDefects, h.outerSeparated, h.outerSupportsNonempty, h.intermediateIsPatch.symm⟩

/-- The actual inner family with its actual intermediate as reference. -/
def sosSmallLocality_actualInnerPatch
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    SosAxisFamilyPatch n Θ₁ Θ₂ 1 h.intermediate h.finalSurface :=
  ⟨h.innerDefects, h.innerSeparated, h.innerSupportsNonempty, h.finalIsPatch.symm⟩

/-- Localization of the combined surfaces localizes every actual outer and
inner defect. The orders are consequences of actual history admissibility. -/
theorem sosSmallLocality_actualPatches_localized
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1} {S : Set Cube}
    (h : SosEmbeddedHistory φ hφ S) :
    (sosSmallLocality_actualOuterPatch h.1).Localized φ S ∧
      (sosSmallLocality_actualInnerPatch h.1).Localized φ S := by
  have ha := twoStepHistory_perDefectAdmissible h.1
  constructor
  · intro d hd
    refine ⟨sosBudget_graph_antitone _ (ha.1 d hd).1, ?_⟩
    apply sosSmallLocality_axisFamily_member_localized φ.1 S h.1.outerDefects h.1.outerSeparated
      (fun _ _ => rfl) _ d hd
    intro c hc
    rw [← h.1.intermediateIsPatch]
    exact (h.2 c hc).1
  · intro d hd
    refine ⟨ha.2 d hd, ?_⟩
    apply sosSmallLocality_axisFamily_member_localized φ.1 S h.1.innerDefects h.1.innerSeparated
      (fun c hc => (h.2 c hc).1) _ d hd
    intro c hc
    rw [← h.1.finalIsPatch]
    exact (h.2 c hc).2

/-- The intermediate of the lifted history copies to the actual intermediate. -/
theorem sosSmallLocality_liftStates_copy_intermediate
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1} {S : Set Cube}
    (hS : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) S)
    (h : SosEmbeddedHistory φ hφ S) :
    (fun c => (LocalCopy.copy _ _ S (sosSmallLocality_historyLiftStates h).1).1
      (QuotientAddGroup.mk c)) = h.1.intermediate := by
  funext c
  exact congrFun (congrArg Subtype.val
    (congrArg Prod.fst (sosSmallLocality_historyLiftStates_copy hS h))) (QuotientAddGroup.mk c)

/-- The final state of the lifted history copies to the actual final state. -/
theorem sosSmallLocality_liftStates_copy_final
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1} {S : Set Cube}
    (hS : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) S)
    (h : SosEmbeddedHistory φ hφ S) :
    (fun c => (LocalCopy.copy _ _ S (sosSmallLocality_historyLiftStates h).2).1
      (QuotientAddGroup.mk c)) = h.1.finalSurface := by
  funext c
  exact congrFun (congrArg Subtype.val
    (congrArg Prod.snd (sosSmallLocality_historyLiftStates_copy hS h))) (QuotientAddGroup.mk c)

section Geometry
variable (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (V : Fin 2 → Set Square)
    (hSV : ∀ j : Fin 2, S ⊆ axisPlanePoint (j.castAdd 1) ⁻¹' V j)
    (hstar : ∀ j : Fin 2, ∀ x ∈ axisPlanePoint (j.castAdd 1) '' S,
      ∀ y, SqStarAdj x y → y ∈ V j)
    (hV : ∀ j : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (j.castAdd 1)) (V j))

/-- Lift an actual periodic history to actual finite planar defect families.
The inner family's reference is transported along the intermediate equation
before applying the inverse family equivalence. -/
def sosSmallLocality_liftHistory (h : SosEmbeddedHistory φ hφ S) :
    SosLocalPlanarHistory φ S := by
  let p := sosSmallLocality_historyLiftStates h
  have hH := sosSmallLocality_liftStates_copy_intermediate (hT.mono hST) h
  have hF := sosSmallLocality_liftStates_copy_final (hT.mono hST) h
  let O := ((sosSmallLocality_actualOuterPatch h.1).rebase
    (sosSmallLocality_copy_baseState φ S).symm).retarget hH.symm
  let I := ((sosSmallLocality_actualInnerPatch h.1).rebase hH.symm).retarget hF.symm
  have hloc := sosSmallLocality_actualPatches_localized h
  have hO : O.Localized φ S :=
    SosAxisFamilyPatch.localized_retarget φ S hH.symm _
      (SosAxisFamilyPatch.localized_rebase φ S (sosSmallLocality_copy_baseState φ S).symm _ hloc.1)
  have hI : I.Localized φ S :=
    SosAxisFamilyPatch.localized_retarget φ S hF.symm _
      (SosAxisFamilyPatch.localized_rebase φ S hH.symm _ hloc.2)
  let A := sosSmallLocality_liftFamilyPatch 0 φ hφ S T hS hST hT (hnb 2)
    (V 0) (hSV 0) (hstar 0) (hV 0) (sosSmallLocality_baseState φ S) p.1 O hO
  let B := sosSmallLocality_liftFamilyPatch 1 φ hφ S T hS hST hT (hnb 2)
    (V 1) (hSV 1) (hstar 1) (hV 1) p.1 p.2 I hI
  exact ⟨p.1, p.2,
    sosSmallLocality_historyLiftStates_spinConstraints S T hS hST hT V hSV hV hnb h,
    A.defects, A.separated, A.patch, B.defects, B.separated, B.patch⟩

/-- Copying the lifted planar history recovers the entire actual source
history, including the reference-dependent inner family. -/
theorem sosSmallLocality_copy_liftHistory (h : SosEmbeddedHistory φ hφ S) :
    sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV
      (sosSmallLocality_liftHistory φ hφ S T hS hST hT hnb V hSV hstar hV h) = h := by
  apply Subtype.ext
  apply sosSmallLocality_history_eq_of_surfaces_eq
  · funext c
    have he := sosSmallLocality_historyLiftStates_copy (hT.mono hST) h
    exact congrFun (congrArg Subtype.val (congrArg Prod.fst he)) (QuotientAddGroup.mk c)
  · funext c
    have he := sosSmallLocality_historyLiftStates_copy (hT.mono hST) h
    exact congrFun (congrArg Subtype.val (congrArg Prod.snd he)) (QuotientAddGroup.mk c)

/-- Every actual localized periodic history is the copy of an actual planar
history, with both its unordered defect families and both patch identities. -/
theorem sosSmallLocality_copyHistory_surjective :
    Function.Surjective (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV) := by
  intro h
  exact ⟨sosSmallLocality_liftHistory φ hφ S T hS hST hT hnb V hSV hstar hV h,
    sosSmallLocality_copy_liftHistory φ hφ S T hS hST hT hnb V hSV hstar hV h⟩

end Geometry

end
end TiltedIsing.Impl.Sos
end
