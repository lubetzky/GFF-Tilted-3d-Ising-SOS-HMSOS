-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityHistoryLift
public import TiltedIsing.Impl.Sos.SmallLocalityPairSupport
public import TiltedIsing.Impl.Sos.SmallLocalityConnectedSupports
import TiltedIsing.Impl.Tetris.SortingIteration

/-! # Lifting each actual defect in a history family

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Every family member is localized by its patched surface.
Inner members and their intermediate reference are lifted relative to the
same original reference. Their exact supports and connectedness survive.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}

/-- The support of an actual axis defect is determined by its configuration;
there is no independent choice of a larger support. -/
theorem sosSmallLocality_axisDefect_eq_of_configuration_eq
    {φ : Cube → Bool} (d e : AxisTorusDefect n Θ₁ Θ₂ i φ)
    (hc : d.configuration = e.configuration) : d = e := by
  have hs : d.support = e.support := by
    ext q
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    change v ∈ axisSupportLift i d.support ↔ v ∈ axisSupportLift i e.support
    rw [← d.supportLiftEq, ← e.supportLiftEq, hc]
  cases d
  cases e
  dsimp only at hc hs
  cases hc
  cases hs
  rfl

/-- An actual periodic surface localized in the projected patch is an actual
quotient modification of the original reference. -/
def sosSmallLocality_localizedSurfaceState
    (φ τ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube)
    (hτ : ∀ c : Cube,
      (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' S →
      τ.1 c = φ.1 c) :
    LocalCopy.QuotientState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S :=
  ⟨sosSmallLocality_surfaceSpin τ, by
    intro q hq
    induction q using Quotient.inductionOn with
    | h c => exact hτ c hq⟩

/-- Localizing the patched surface localizes each individual family member.
The inner reference may itself differ from the original reference. -/
theorem sosSmallLocality_axisFamily_member_localized
    (φ : Cube → Bool) {τ : Cube → Bool} (S : Set Cube)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ)) (hF : AxisDefectFamilySeparated F)
    (hτ : ∀ c : Cube,
      (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' S → τ c = φ c)
    (hpatch : ∀ c : Cube,
      (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' S →
      combineAxisDefectFamily n Θ₁ Θ₂ i τ F hF c = φ c)
    (d : AxisTorusDefect n Θ₁ Θ₂ i τ) (hd : d ∈ F) :
    ∀ c : Cube,
      (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' S →
      d.configuration c = φ c := by
  intro c hc
  have he : d.configuration c = τ c := by
    by_contra hn
    have hm := d.supportLiftEq ▸ axisDefectSupport_of_spin_ne i d.configuration τ c hn
    have hp := combineAxisDefectFamily_eq_on_support F hF d hd c hm
    exact hn (hp.symm.trans ((hpatch c hc).trans (hτ c hc).symm))
  exact he.trans (hτ c hc)

/-- Regard an actual defect as a periodic surface, retaining its own cutoff. -/
def sosSmallLocality_axisDefectSurface {τ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i τ) : PeriodicTorusSurface n Θ₁ Θ₂ :=
  ⟨d.configuration, by
    obtain ⟨M, hM, _⟩ := d.periodicBubbleFree
    exact ⟨M, hM⟩⟩

variable (φ τ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ.1)) (hF : AxisDefectFamilySeparated F)
    (hτ : ∀ c : Cube,
      (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' S → τ.1 c = φ.1 c)
    (hpatch : ∀ c : Cube,
      (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' S →
      combineAxisDefectFamily n Θ₁ Θ₂ i τ.1 F hF c = φ.1 c)

/-- The actual lifted configuration of one member of a localized family. -/
def sosSmallLocality_axisFamilyLiftMember (d : {d // d ∈ F}) :
    LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S :=
  LocalCopy.lift _ _ _ (sosSmallLocality_localizedSurfaceState φ
    (sosSmallLocality_axisDefectSurface d.1) S
    (sosSmallLocality_axisFamily_member_localized φ.1 S F hF hτ hpatch d.1 d.2))

/-- Lifting never identifies two actual defects. Both the configurations
and their canonical supports can be recovered by copying. -/
theorem sosSmallLocality_axisFamilyLiftMember_injective
    (hS : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) S) :
    Function.Injective (sosSmallLocality_axisFamilyLiftMember φ τ S F hF hτ hpatch) := by
  intro d e hde
  have hs := (LocalCopy.equiv
    (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
    (sosSmallLocality_surfaceSpin φ) S hS).symm.injective hde
  apply Subtype.ext
  apply sosSmallLocality_axisDefect_eq_of_configuration_eq
  funext c
  exact congrFun (congrArg Subtype.val hs) (QuotientAddGroup.mk c)

/-- The exact support of a lifted member projects to its original support,
measured relative to the lifted intermediate rather than to the original base. -/
theorem sosSmallLocality_axisFamilyLiftMember_support_image
    (hS : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) S)
    (d : {d // d ∈ F}) :
    (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) ''
      axisDefectSupport i (sosSmallLocality_axisFamilyLiftMember φ τ S F hF hτ hpatch d).1
        (LocalCopy.lift _ _ S (sosSmallLocality_localizedSurfaceState φ τ S hτ)).1 =
      d.1.support := by
  let sd := sosSmallLocality_localizedSurfaceState φ
    (sosSmallLocality_axisDefectSurface d.1) S
    (sosSmallLocality_axisFamily_member_localized φ.1 S F hF hτ hpatch d.1 d.2)
  let st := sosSmallLocality_localizedSurfaceState φ τ S hτ
  let E := LocalCopy.equiv
    (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
    (sosSmallLocality_surfaceSpin φ) S hS
  have he := sosSmallLocality_copy_axisDefectSupport_pair n Θ₁ Θ₂ i
    (sosSmallLocality_surfaceSpin φ) S hS (E.symm sd) (E.symm st)
  have hsd := E.apply_symm_apply sd
  have hst := E.apply_symm_apply st
  change LocalCopy.copy _ _ S (E.symm sd) = sd at hsd
  change LocalCopy.copy _ _ S (E.symm st) = st at hst
  rw [hsd, hst] at he
  have hleft : (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) ''
      axisDefectSupport i d.1.configuration τ.1 = d.1.support := by
    rw [d.1.supportLiftEq]
    ext q
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hq
      obtain ⟨v, rfl⟩ := Quotient.exists_rep q
      exact ⟨v, hq, rfl⟩
  exact he.symm.trans hleft

/-- Every lifted changed fiber meets the chosen physical sheet. This holds
for inner states relative to their lifted intermediate as well. -/
theorem sosSmallLocality_axisFamilyLiftMember_support_subset
    (d : {d // d ∈ F}) :
    axisDefectSupport i (sosSmallLocality_axisFamilyLiftMember φ τ S F hF hτ hpatch d).1
        (LocalCopy.lift _ _ S (sosSmallLocality_localizedSurfaceState φ τ S hτ)).1 ⊆
      axisPlanePoint i '' S := by
  rw [axisDefectSupport_eq_changedCube_image]
  rintro v ⟨c, hc, rfl⟩
  refine ⟨c, ?_, rfl⟩
  by_contra hn
  exact hc (((sosSmallLocality_axisFamilyLiftMember φ τ S F hF hτ hpatch d).2 c hn).trans
    ((LocalCopy.lift _ _ S (sosSmallLocality_localizedSurfaceState φ τ S hτ)).2 c hn).symm)

/-- A localized member has a finite planar support on a finite physical
sheet. No sorting-height cutoff has been imposed. -/
theorem sosSmallLocality_axisFamilyLiftMember_support_finite (hS : S.Finite)
    (d : {d // d ∈ F}) :
    (axisDefectSupport i (sosSmallLocality_axisFamilyLiftMember φ τ S F hF hτ hpatch d).1
      (LocalCopy.lift _ _ S (sosSmallLocality_localizedSurfaceState φ τ S hτ)).1).Finite :=
  (hS.image (axisPlanePoint i)).subset
    (sosSmallLocality_axisFamilyLiftMember_support_subset φ τ S F hF hτ hpatch d)

/-- Each lifted member is a connected planar defect. The quotient path is
lifted step by step inside the exact changed-fiber support. -/
theorem sosSmallLocality_axisFamilyLiftMember_support_connected
    (V : Set Square) (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hnb : ∀ x ∈ axisPlanePoint i '' S, ∀ y, SqStarAdj x y → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (d : {d // d ∈ F}) :
    SqStarConnected (axisDefectSupport i
      (sosSmallLocality_axisFamilyLiftMember φ τ S F hF hτ hpatch d).1
      (LocalCopy.lift _ _ S (sosSmallLocality_localizedSurfaceState φ τ S hτ)).1) := by
  let D := axisDefectSupport i
    (sosSmallLocality_axisFamilyLiftMember φ τ S F hF hτ hpatch d).1
    (LocalCopy.lift _ _ S (sosSmallLocality_localizedSurfaceState φ τ S hτ)).1
  have hD : D ⊆ axisPlanePoint i '' S :=
    sosSmallLocality_axisFamilyLiftMember_support_subset φ τ S F hF hτ hpatch d
  have hDV : D ⊆ V := by
    intro v hv
    obtain ⟨c, hc, rfl⟩ := hD hv
    exact hSV hc
  apply (sosSmallLocality_support_connected_iff n Θ₁ Θ₂ i D V hDV
    (fun x hx => hnb x (hD hx)) hV).mpr
  rw [sosSmallLocality_axisFamilyLiftMember_support_image φ τ S F hF hτ hpatch
    ((sosSmallLocality_cylinderEmbedding n Θ₁ Θ₂ i V hV).mono hSV) d]
  exact d.1.connected

/-- Copying and lifting preserve each actual member's full sorting equation,
whose target may be the changed intermediate reference. -/
theorem sosSmallLocality_axisFamilyLiftMember_tetris
    (hφ : IsMonotoneSurface φ.1) (hS : S.Finite)
    (V : Set Square) (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (d : {d // d ∈ F}) :
    tetris i (sosSmallLocality_axisFamilyLiftMember φ τ S F hF hτ hpatch d).1 =
      (LocalCopy.lift _ _ S (sosSmallLocality_localizedSurfaceState φ τ S hτ)).1 := by
  let sd := sosSmallLocality_localizedSurfaceState φ
    (sosSmallLocality_axisDefectSurface d.1) S
    (sosSmallLocality_axisFamily_member_localized φ.1 S F hF hτ hpatch d.1 d.2)
  let st := sosSmallLocality_localizedSurfaceState φ τ S hτ
  have hmono : AntitoneIn i φ.1 := by
    fin_cases i
    · exact hφ.1
    · exact hφ.2.1
    · exact hφ.2.2
  have hends : HasFiberEnds i φ.1 :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ φ.1 (Classical.choose_spec φ.2) i
  have hinj := (sosSmallLocality_cylinderEmbedding n Θ₁ Θ₂ i V hV).mono hSV
  let E := LocalCopy.equiv
    (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
    (sosSmallLocality_surfaceSpin φ) S hinj
  apply (sosSmallLocality_copy_sorting_pair_iff n Θ₁ Θ₂ i
    (sosSmallLocality_surfaceSpin φ) S V hSV hV (E.symm sd) (E.symm st)
    hends (sosSmallLocality_finiteChange_hasFiberEnds _ _ S hS (E.symm sd).2 i hends)
    (tetris_eq_self_of_antitone i φ.1 hends hmono)).mp
  have hsd := E.apply_symm_apply sd
  have hst := E.apply_symm_apply st
  change LocalCopy.copy _ _ S (E.symm sd) = sd at hsd
  change LocalCopy.copy _ _ S (E.symm st) = st at hst
  rw [hsd, hst]
  exact d.1.tetrisImage

/-- The entire planar family of lifted states is unordered, and no member
is lost or duplicated. Its explicit label equivalence retains actual states. -/
def sosSmallLocality_axisFamilyLiftEquiv
    (hS : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) S) :
    {d // d ∈ F} ≃
      Set.range (sosSmallLocality_axisFamilyLiftMember φ τ S F hF hτ hpatch) :=
  Equiv.ofInjective _ (sosSmallLocality_axisFamilyLiftMember_injective φ τ S F hF hτ hpatch hS)

end
end TiltedIsing.Impl.Sos
end
