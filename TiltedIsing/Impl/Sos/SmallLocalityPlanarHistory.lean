-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityFamilyPatch

/-! # Actual finite planar history families and their periodic copies

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The planar carrier retains both unordered families and
both patch identities. The inner family is based on the planar intermediate.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- The unchanged planar reference, as a state on the chosen sheet. -/
def sosSmallLocality_baseState (φ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube) :
    LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S := ⟨φ.1, fun _ _ => rfl⟩

/-- Copying the unchanged reference gives that reference on the whole cover. -/
theorem sosSmallLocality_copy_baseState
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube) :
    (fun c => (LocalCopy.copy _ _ S (sosSmallLocality_baseState φ S)).1
      (QuotientAddGroup.mk c)) = φ.1 := by
  funext c
  change (if h : ∃ x ∈ S,
    (QuotientAddGroup.mk x : Cube ⧸ physicalLattice n Θ₁ Θ₂) = QuotientAddGroup.mk c
    then φ.1 (Classical.choose h) else φ.1 c) = φ.1 c
  split_ifs with h
  · exact congrArg (sosSmallLocality_surfaceSpin φ) (Classical.choose_spec h).2
  · rfl

/-- A finite planar history on one physical sheet. The states are the actual
spin fields on the plane and both defect families are unordered. The source
sorting equations and retained orders, and the two actual patch equations,
are all imposed on their whole carriers (the proof of Lemma 4.13 [`lem:sos-small-locality`]). -/
structure SosLocalPlanarHistory (φ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube) where
  intermediate : LocalCopy.LiftedState
    (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
    (sosSmallLocality_surfaceSpin φ) S
  finalState : LocalCopy.LiftedState
    (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
    (sosSmallLocality_surfaceSpin φ) S
  spinConstraints : SosLocalHistorySpinConstraints φ.1 intermediate.1 finalState.1
  outerDefects : Finset (SosLocalPlanarDefect 0 φ S (sosSmallLocality_baseState φ S))
  outerSeparated : SosLocalPlanarFamilySeparated outerDefects
  outerPatch : SosLocalPlanarFamilyRealizes outerDefects intermediate
  innerDefects : Finset (SosLocalPlanarDefect 1 φ S intermediate)
  innerSeparated : SosLocalPlanarFamilySeparated innerDefects
  innerPatch : SosLocalPlanarFamilyRealizes innerDefects finalState

/-- One actual periodic patch family, packaged with its exact resulting spin
field. This package permits transport of the reference without losing its
reference-dependent defect type or its patch identity. -/
structure SosAxisFamilyPatch (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) (τ σ : Cube → Bool) where
  defects : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ)
  separated : AxisDefectFamilySeparated defects
  nonempty : ∀ d ∈ defects, d.support.Nonempty
  patch : combineAxisDefectFamily n Θ₁ Θ₂ i τ defects separated = σ

/-- Identify equal references in an actual family patch. -/
def SosAxisFamilyPatch.rebase {i : Fin 3} {τ ρ σ : Cube → Bool}
    (h : τ = ρ) (F : SosAxisFamilyPatch n Θ₁ Θ₂ i τ σ) :
    SosAxisFamilyPatch n Θ₁ Θ₂ i ρ σ := h ▸ F

/-- A compatible planar family with its patch equation copies to an actual
periodic family with the same patch equation. -/
def sosSmallLocality_copyFamilyPatch
    (i : Fin 3) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ c ∈ S, c + TiltedIsing.unitVec 2 ∈ T ∧ c - TiltedIsing.unitVec 2 ∈ T)
    (V : Set Square) (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hstar : ∀ x ∈ axisPlanePoint i '' S, ∀ y, SqStarAdj x y → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (τ σ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)
    (F : Finset (SosLocalPlanarDefect i φ S τ))
    (hF : SosLocalPlanarFamilySeparated F) (hp : SosLocalPlanarFamilyRealizes F σ) :
    SosAxisFamilyPatch n Θ₁ Θ₂ i
      (fun c => (LocalCopy.copy _ _ S τ).1 (QuotientAddGroup.mk c))
      (fun c => (LocalCopy.copy _ _ S σ).1 (QuotientAddGroup.mk c)) where
  defects := sosSmallLocality_copiedFamily i φ hφ S T hS hST hT hnb V hSV hstar hV τ F
  separated := sosSmallLocality_copiedFamily_separated i φ hφ S T hS hST hT hnb V hSV hstar hV τ F hF
  nonempty := sosSmallLocality_forgetLocalFamily_nonempty i φ S τ _
  patch := sosSmallLocality_copy_family_patch i φ hφ S T hS hST hT hnb V hSV hstar hV τ F hF σ hp

/-- Retained vertical and second-coordinate orders give exactly an HMSOS
surface once the already-proved fiber ends are available. -/
theorem sosSmallLocality_hmsos_of_orders (σ : Cube → Bool)
    (hends : HasFiberEnds 2 σ) (h₁ : AntitoneIn 1 σ) (h₂ : AntitoneIn 2 σ) :
    IsHMSOSSurface σ := by
  refine ⟨?_, columnHeight_antitone_x2 σ hends h₁⟩
  have he := tetris_eq_self_of_antitone 2 σ hends h₂
  simpa only [he] using tetris_vertical_graph σ hends

/-- Copy an actual finite planar history, with both its defect families, to
the actual source `twoStepHistory` carrier. The inner reference is the copied
intermediate; all finite-slab and no-bubble facts are derived. -/
def sosSmallLocality_copyHistory
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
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
    (h : SosLocalPlanarHistory φ S) : SosEmbeddedHistory φ hφ S := by
  let f := sosSmallLocality_surfaceSpin φ
  let π : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂ := QuotientAddGroup.mk
  let H := fun c => (LocalCopy.copy π f S h.intermediate).1 (π c)
  let F := fun c => (LocalCopy.copy π f S h.finalState).1 (π c)
  let O := (sosSmallLocality_copyFamilyPatch 0 φ hφ S T hS hST hT (hnb 2)
    (V 0) (hSV 0) (hstar 0) (hV 0) (sosSmallLocality_baseState φ S) h.intermediate
    h.outerDefects h.outerSeparated h.outerPatch).rebase (sosSmallLocality_copy_baseState φ S)
  let I := sosSmallLocality_copyFamilyPatch 1 φ hφ S T hS hST hT (hnb 2)
    (V 1) (hSV 1) (hstar 1) (hV 1) h.intermediate h.finalState
    h.innerDefects h.innerSeparated h.innerPatch
  have hHp := sosSmallLocality_quotientState_periodic φ S hS (LocalCopy.copy π f S h.intermediate)
  have hFp := sosSmallLocality_quotientState_periodic φ S hS (LocalCopy.copy π f S h.finalState)
  have hends : ∀ j : Fin 3, HasFiberEnds j φ.1 :=
    fun j => hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ φ.1 (Classical.choose_spec φ.2) j
  have hmono (j : Fin 3) : AntitoneIn j φ.1 := by
    fin_cases j
    · exact hφ.1
    · exact hφ.2.1
    · exact hφ.2.2
  have hc : SosLocalHistorySpinConstraints φ.1 H F :=
    (sosSmallLocality_copy_historySpinConstraints_iff n Θ₁ Θ₂ f S T hS hST hT V hSV hV hnb
      (fun j => (sosSmallLocality_pullback_antitone_iff n Θ₁ Θ₂ f j).mp (hmono j)) hends
      (fun j => tetris_eq_self_of_antitone j φ.1 (hends j) (hmono j))
      h.intermediate h.finalState).mpr h.spinConstraints
  let hist : twoStepHistory n Θ₁ Θ₂ φ hφ := {
    outerDefects := O.defects
    outerSupportsNonempty := O.nonempty
    outerSeparated := O.separated
    intermediate := H
    intermediatePeriodic := hHp
    intermediateHmsos := sosSmallLocality_hmsos_of_orders H
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ H (Classical.choose_spec hHp) 2) hc.2.2.1 hc.2.2.2.1
    intermediateIsPatch := O.patch.symm
    outerTetris := hc.1
    innerDefects := I.defects
    innerSupportsNonempty := I.nonempty
    innerSeparated := I.separated
    finalSurface := F
    finalPeriodic := hFp
    finalSos := hc.2.2.2.2
    finalIsPatch := I.patch.symm
    innerTetris := hc.2.1 }
  refine ⟨hist, ?_⟩
  intro c hc
  exact ⟨(LocalCopy.copy π f S h.intermediate).2 _ hc,
    (LocalCopy.copy π f S h.finalState).2 _ hc⟩

end
end TiltedIsing.Impl.Sos
end
