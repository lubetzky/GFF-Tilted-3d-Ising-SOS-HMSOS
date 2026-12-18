-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityDefectCopy

public import TiltedIsing.Impl.Tetris.SortingIteration

/-! # Inverse copying on actual defect states

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. This equivalence retains the complete configurations,
nonempty connected supports and retained vertical order. Its target is the
actual `AxisTorusDefect` carrier, including its no-bubble and slab fields.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- Localized actual periodic defects over the copied intermediate reference.
The nonempty support excludes a spurious empty family member. -/
def SosLocalPeriodicDefect (i : Fin 3)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S) :=
  {d : AxisTorusDefect n Θ₁ Θ₂ i
    (fun c => (LocalCopy.copy _ _ S τ).1 (QuotientAddGroup.mk c)) //
    d.support.Nonempty ∧ AntitoneIn 2 d.configuration ∧
      ∀ c : Cube,
        (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
          (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' S →
        d.configuration c = φ.1 c}

/-- The selected-sheet lift of an actual localized periodic defect. -/
def sosSmallLocality_liftDefectState
    (i : Fin 3) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)
    (d : SosLocalPeriodicDefect i φ S τ) :=
  LocalCopy.lift _ _ S (sosSmallLocality_localizedSurfaceState φ
    (sosSmallLocality_axisDefectSurface d.1) S d.2.2.2)

/-- Copying this selected-sheet lift recovers the whole periodic configuration. -/
theorem sosSmallLocality_liftDefectState_copy
    (i : Fin 3) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube)
    (hS : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) S)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)
    (d : SosLocalPeriodicDefect i φ S τ) :
    (fun c => (LocalCopy.copy _ _ S (sosSmallLocality_liftDefectState i φ S τ d)).1
      (QuotientAddGroup.mk c)) = d.1.configuration := by
  have he := (LocalCopy.equiv _ _ S hS).apply_symm_apply
    (sosSmallLocality_localizedSurfaceState φ
      (sosSmallLocality_axisDefectSurface d.1) S d.2.2.2)
  funext c
  exact congrFun (congrArg Subtype.val he) (QuotientAddGroup.mk c)

/-- The lifted support projects to precisely the periodic defect's support. -/
theorem sosSmallLocality_liftDefectState_support_image
    (i : Fin 3) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube)
    (hS : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) S)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)
    (d : SosLocalPeriodicDefect i φ S τ) :
    (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) ''
      axisDefectSupport i (sosSmallLocality_liftDefectState i φ S τ d).1 τ.1 =
        d.1.support := by
  have he := sosSmallLocality_copy_axisDefectSupport_pair n Θ₁ Θ₂ i
    (sosSmallLocality_surfaceSpin φ) S hS
    (sosSmallLocality_liftDefectState i φ S τ d) τ
  rw [sosSmallLocality_liftDefectState_copy i φ S hS τ d, d.1.supportLiftEq] at he
  have himage : (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) ''
      axisSupportLift i d.1.support = d.1.support := by
    ext q
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hq
      obtain ⟨v, rfl⟩ := Quotient.exists_rep q
      exact ⟨v, hq, rfl⟩
  exact he.symm.trans himage

/-- Pairwise lifted support lies over the physical modification sheet. -/
theorem sosSmallLocality_lifted_pair_support_subset
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube) (i : Fin 3)
    (σ τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S) :
    axisDefectSupport i σ.1 τ.1 ⊆ axisPlanePoint i '' S := by
  rw [axisDefectSupport_eq_changedCube_image]
  rintro v ⟨c, hc, rfl⟩
  refine ⟨c, ?_, rfl⟩
  by_contra hn
  exact hc ((σ.2 c hn).trans (τ.2 c hn).symm)

section Geometry
variable (i : Fin 3) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ c ∈ S, c + TiltedIsing.unitVec 2 ∈ T ∧ c - TiltedIsing.unitVec 2 ∈ T)
    (V : Set Square) (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hstar : ∀ x ∈ axisPlanePoint i '' S, ∀ y, SqStarAdj x y → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)

/-- The inverse candidate satisfies the planar sorting, retained-order and
connectedness constraints, with the actual lifted intermediate as reference. -/
def sosSmallLocality_liftDefect (d : SosLocalPeriodicDefect i φ S τ) :
    SosLocalPlanarDefect i φ S τ := by
  let σ := sosSmallLocality_liftDefectState i φ S τ d
  have hcopy := sosSmallLocality_liftDefectState_copy i φ S (hT.mono hST) τ d
  have hends : HasFiberEnds i φ.1 :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ φ.1 (Classical.choose_spec φ.2) i
  have hφi : AntitoneIn i φ.1 := by
    fin_cases i
    · exact hφ.1
    · exact hφ.2.1
    · exact hφ.2.2
  have hsort : tetris i σ.1 = τ.1 := by
    apply (sosSmallLocality_copy_sorting_pair_iff n Θ₁ Θ₂ i
      (sosSmallLocality_surfaceSpin φ) S V hSV hV σ τ hends
      (sosSmallLocality_finiteChange_hasFiberEnds _ _ S hS σ.2 i hends)
      (tetris_eq_self_of_antitone i φ.1 hends hφi)).mp
    rw [hcopy]
    exact d.1.tetrisImage
  have hmono : AntitoneIn 2 σ.1 := by
    apply (sosSmallLocality_copy_antitone_iff n Θ₁ Θ₂ 2
      (sosSmallLocality_surfaceSpin φ) S T hST hT hnb
      ((sosSmallLocality_pullback_antitone_iff n Θ₁ Θ₂ _ 2).mp hφ.2.2) σ).mp
    rw [hcopy]
    exact d.2.2.1
  have himage := sosSmallLocality_liftDefectState_support_image i φ S (hT.mono hST) τ d
  have hsub := sosSmallLocality_lifted_pair_support_subset φ S i σ τ
  have hDV : axisDefectSupport i σ.1 τ.1 ⊆ V := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := hsub hx
    exact hSV hc
  refine ⟨σ, hsort, hmono, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := d.2.1
    rw [← himage] at hq
    obtain ⟨v, hv, _⟩ := hq
    exact ⟨v, hv⟩
  · apply (sosSmallLocality_support_connected_iff n Θ₁ Θ₂ i _ V hDV
      (fun x hx => hstar x (hsub hx)) hV).mpr
    rw [himage]
    exact d.1.connected

/-- Copying takes a planar candidate to the localized, nonempty periodic
carrier, including its retained vertical order. -/
def sosSmallLocality_copyLocalDefect (d : SosLocalPlanarDefect i φ S τ) :
    SosLocalPeriodicDefect i φ S τ := by
  let c := sosSmallLocality_copyDefect i φ hφ S T hS hST hT hnb V hSV hV τ d
  refine ⟨c, ?_, ?_, ?_⟩
  · exact d.2.2.2.1.image _
  · exact (sosSmallLocality_copy_antitone_iff n Θ₁ Θ₂ 2
      (sosSmallLocality_surfaceSpin φ) S T hST hT hnb
      ((sosSmallLocality_pullback_antitone_iff n Θ₁ Θ₂ _ 2).mp hφ.2.2) d.1).mpr d.2.2.1
  · intro x hx
    exact (LocalCopy.copy _ _ S d.1).2 _ hx

/-- Explicit inverse operations on actual localized one-step defect states.
This is a state equivalence, not a cardinality-only assertion. -/
def sosSmallLocality_defectEquiv :
    SosLocalPlanarDefect i φ S τ ≃ SosLocalPeriodicDefect i φ S τ where
  toFun := sosSmallLocality_copyLocalDefect i φ hφ S T hS hST hT hnb V hSV hV τ
  invFun := sosSmallLocality_liftDefect i φ hφ S T hS hST hT hnb V hSV hstar hV τ
  left_inv d := by
    apply Subtype.ext
    apply (LocalCopy.equiv _ _ S (hT.mono hST)).injective
    apply Subtype.ext
    funext q
    obtain ⟨c, rfl⟩ := Quotient.exists_rep q
    exact congrFun (sosSmallLocality_liftDefectState_copy i φ S (hT.mono hST) τ
      (sosSmallLocality_copyLocalDefect i φ hφ S T hS hST hT hnb V hSV hV τ d)) c
  right_inv d := by
    apply Subtype.ext
    apply sosSmallLocality_axisDefect_eq_of_configuration_eq
    exact sosSmallLocality_liftDefectState_copy i φ S (hT.mono hST) τ d

end Geometry

end
end TiltedIsing.Impl.Sos
end
