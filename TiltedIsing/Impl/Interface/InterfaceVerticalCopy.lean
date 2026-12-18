-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceCopyBubbleFree
public import TiltedIsing.Impl.Sos.SmallLocalityFamilyPatch
public import TiltedIsing.Impl.Sos.SmallLocalityDefectCopy

/-! # Copying a planar vertical defect, and a planar vertical family, to the cylinder

`lem:interface-perturbed-anchored-lifting` parts 2--3, the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]: the third-stage
(vertical, axis `2`) defects of a planar history copy to the periodic defect structure `AxisTorusDefect`; the
no-bubble test is the transfer `interfaceCopy_isBubbleFree` (the vertical defects are not monotone in the
vertical direction, so the SOS defect copy `sosSmallLocality_copyDefect`, which uses the monotonicity, does not
apply).  The copied family keeps the separation and the patch equation.

PROVEN here: `interfaceCopyVerticalDefect` with its support (`interfaceCopyVerticalDefect_support`) and
injectivity; the copied family, its separation and its patch equation.  Every other field of
`AxisTorusDefect` (the sorting equation, the support, the connectedness) comes from the SOS general-axis lemmas.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- A finite planar vertical defect over the reference `τ` on a sheet: the third-stage data of
`InterfaceFinitePlanarVerticalDefect` with the sheet-lifted carrier of `sosSmallLocality`. -/
abbrev InterfaceLocalVerticalDefect (φ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube)
    (τ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S) :=
  {σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S //
    tetris 2 σ.1 = τ.1 ∧ AdmissibleOneStep σ.1 ∧ (axisDefectSupport 2 σ.1 τ.1).Nonempty ∧
      SqStarConnected (axisDefectSupport 2 σ.1 τ.1)}

section Copy

variable (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (V : Set Square) (hSV : S ⊆ axisPlanePoint 2 ⁻¹' V)
    (hstar : ∀ x ∈ axisPlanePoint 2 '' S, ∀ y, SqStarAdj x y → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 2) V)
    (τ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)
    (hτ : AntitoneIn 2 τ.1)

/-- **Copy a planar vertical defect into the actual periodic defect structure** (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).  The
sorting equation, the support and the connectedness are those of the SOS defect copy for the axis `2`; the
no-bubble field is `interfaceCopy_isBubbleFree`, which needs the vertical monotonicity of the stage reference `τ`
and of `φ` but not that of the defect. -/
def interfaceCopyVerticalDefect (d : InterfaceLocalVerticalDefect φ S τ) :
    AxisTorusDefect n Θ₁ Θ₂ 2 (fun c => (LocalCopy.copy _ _ S τ).1 (QuotientAddGroup.mk c)) := by
  let π : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂ := QuotientAddGroup.mk
  let f := sosSmallLocality_surfaceSpin φ
  let σ := LocalCopy.copy π f S d.1
  let ρ := LocalCopy.copy π f S τ
  let D := axisDefectSupport 2 d.1.1 τ.1
  let M := Classical.choose (sosSmallLocality_quotientState_periodic φ S hS σ)
  have hM := Classical.choose_spec (sosSmallLocality_quotientState_periodic φ S hS σ)
  have hends : HasFiberEnds 2 φ.1 :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ φ.1 (Classical.choose_spec φ.2) 2
  have htetris : tetris 2 (fun c => σ.1 (π c)) = (fun c => ρ.1 (π c)) :=
    (sosSmallLocality_copy_sorting_pair_iff n Θ₁ Θ₂ 2 f S V hSV hV d.1 τ
      hends (sosSmallLocality_finiteChange_hasFiberEnds _ _ S hS d.1.2 2 hends)
      (tetris_eq_self_of_antitone 2 φ.1 hends hφ.2.2)).mpr d.2.1
  have hsupp : axisDefectSupport 2 (fun c => σ.1 (π c)) (fun c => ρ.1 (π c)) =
      axisSupportLift 2 ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 2) '' D) := by
    rw [sosSmallLocality_quotient_pair_support_saturated]
    rw [sosSmallLocality_copy_axisDefectSupport_pair n Θ₁ Θ₂ 2 f S (hT.mono hST) d.1 τ]
  exact ⟨fun c => σ.1 (π c),
    (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 2) '' D,
    ⟨M, hM, interfaceCopy_isBubbleFree M φ hφ.2.2 S (hT.mono hST) V hV hSV hstar d.1 τ
      ((admissibleOneStep_iff_planeNoBubble _).mp d.2.2.1).1 hτ⟩,
    htetris, hsupp, sosSmallLocality_connected_image n Θ₁ Θ₂ 2 D d.2.2.2.2⟩

/-- Copying records the projected changed-fiber support. -/
theorem interfaceCopyVerticalDefect_support (d : InterfaceLocalVerticalDefect φ S τ) :
    (interfaceCopyVerticalDefect φ hφ S T hS hST hT V hSV hstar hV τ hτ d).support =
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 2) '' axisDefectSupport 2 d.1.1 τ.1 :=
  rfl

/-- The configuration of the copy is the copy of the planar defect state. -/
theorem interfaceCopyVerticalDefect_configuration (d : InterfaceLocalVerticalDefect φ S τ) :
    (interfaceCopyVerticalDefect φ hφ S T hS hST hT V hSV hstar hV τ hτ d).configuration =
      fun c => (LocalCopy.copy _ _ S d.1).1 (QuotientAddGroup.mk c) := rfl

/-- No two different planar defect states acquire the same periodic encoding. -/
theorem interfaceCopyVerticalDefect_injective :
    Function.Injective (interfaceCopyVerticalDefect φ hφ S T hS hST hT V hSV hstar hV τ hτ) := by
  intro d e he
  apply Subtype.ext
  apply (LocalCopy.equiv _ _ S (hT.mono hST)).injective
  apply Subtype.ext
  funext q
  obtain ⟨c, rfl⟩ := Quotient.exists_rep q
  exact congrFun (congrArg AxisTorusDefect.configuration he) c

/-- The copied family of planar vertical defects. -/
def interfaceCopiedVerticalFamily (F : Finset (InterfaceLocalVerticalDefect φ S τ)) :
    Finset (AxisTorusDefect n Θ₁ Θ₂ 2
      (fun c => (LocalCopy.copy _ _ S τ).1 (QuotientAddGroup.mk c))) :=
  F.map ⟨interfaceCopyVerticalDefect φ hφ S T hS hST hT V hSV hstar hV τ hτ,
    interfaceCopyVerticalDefect_injective φ hφ S T hS hST hT V hSV hstar hV τ hτ⟩

/-- Membership in the copied family retains the original planar member. -/
theorem mem_interfaceCopiedVerticalFamily (F : Finset (InterfaceLocalVerticalDefect φ S τ))
    (d : AxisTorusDefect n Θ₁ Θ₂ 2
      (fun c => (LocalCopy.copy _ _ S τ).1 (QuotientAddGroup.mk c))) :
    d ∈ interfaceCopiedVerticalFamily φ hφ S T hS hST hT V hSV hstar hV τ hτ F ↔
      ∃ a ∈ F, interfaceCopyVerticalDefect φ hφ S T hS hST hT V hSV hstar hV τ hτ a = d := by
  constructor
  · intro hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact Finset.mem_map.mpr ⟨a, ha, rfl⟩

/-- Separation of the planar supports of a family of vertical defects. -/
def InterfaceLocalVerticalFamilySeparated (F : Finset (InterfaceLocalVerticalDefect φ S τ)) :
    Prop :=
  ∀ d ∈ F, ∀ e ∈ F, d ≠ e →
    ∀ x ∈ axisDefectSupport 2 d.1.1 τ.1, ∀ y ∈ axisDefectSupport 2 e.1.1 τ.1,
      ¬ (x = y ∨ SqStarAdj x y)

/-- The patch equation of a planar vertical family over `τ` giving the state `σ`. -/
def InterfaceLocalVerticalFamilyRealizes (F : Finset (InterfaceLocalVerticalDefect φ S τ))
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S) : Prop :=
  (∀ d ∈ F, ∀ c, axisPlanePoint 2 c ∈ axisDefectSupport 2 d.1.1 τ.1 → σ.1 c = d.1.1 c) ∧
    (∀ c, (∀ d ∈ F, axisPlanePoint 2 c ∉ axisDefectSupport 2 d.1.1 τ.1) → σ.1 c = τ.1 c)

/-- **The copied family has the source's actual separation** (the planar supports are separated; the chart
`V` injects into the transverse torus and contains the `∗`-neighbours of the sheet squares). -/
theorem interfaceCopiedVerticalFamily_separated (F : Finset (InterfaceLocalVerticalDefect φ S τ))
    (hF : InterfaceLocalVerticalFamilySeparated φ S τ F) :
    AxisDefectFamilySeparated
      (interfaceCopiedVerticalFamily φ hφ S T hS hST hT V hSV hstar hV τ hτ F) := by
  intro d hd e he hde q hq r hr hqr
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp he
  have hab : a ≠ b := fun h => hde (by rw [h])
  let U := axisPlanePoint 2 '' S
  have hUV : U ⊆ V := by
    rintro x ⟨c, hc, rfl⟩
    exact hSV hc
  have hdU := sosSmallLocality_lifted_pair_support_subset φ S 2 a.1 τ
  have heU := sosSmallLocality_lifted_pair_support_subset φ S 2 b.1 τ
  obtain ⟨x, hx, rfl⟩ := hq
  obtain ⟨y, hy, rfl⟩ := hr
  apply hF a ha b hb hab x hx y hy
  rcases hqr with heq | hadj
  · exact Or.inl (hV (hUV (hdU hx)) (hUV (heU hy)) heq)
  · exact Or.inr ((sosSmallLocality_axisAdj_iff n Θ₁ Θ₂ 2 U V hUV hstar hV
      (hdU hx) (heU hy)).mp hadj)

/-- **Patching the copied members is copying the planar patched state** (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem interfaceCopiedVerticalFamily_patch (F : Finset (InterfaceLocalVerticalDefect φ S τ))
    (hF : InterfaceLocalVerticalFamilySeparated φ S τ F)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)
    (hp : InterfaceLocalVerticalFamilyRealizes φ S τ F σ) :
    combineAxisDefectFamily n Θ₁ Θ₂ 2
      (fun c => (LocalCopy.copy _ _ S τ).1 (QuotientAddGroup.mk c))
      (interfaceCopiedVerticalFamily φ hφ S T hS hST hT V hSV hstar hV τ hτ F)
      (interfaceCopiedVerticalFamily_separated φ hφ S T hS hST hT V hSV hstar hV τ hτ F hF) =
        (fun c => (LocalCopy.copy _ _ S σ).1 (QuotientAddGroup.mk c)) := by
  let G := interfaceCopiedVerticalFamily φ hφ S T hS hST hT V hSV hstar hV τ hτ F
  let hG := interfaceCopiedVerticalFamily_separated φ hφ S T hS hST hT V hSV hstar hV τ hτ F hF
  let f := sosSmallLocality_surfaceSpin φ
  let π : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂ := QuotientAddGroup.mk
  have hmem := mem_interfaceCopiedVerticalFamily φ hφ S T hS hST hT V hSV hstar hV τ hτ F
  have hinj := sosSmallLocality_cylinderEmbedding n Θ₁ Θ₂ 2 V hV
  funext c
  by_cases hc : ∃ d ∈ G, axisPlanePoint 2 c ∈ axisSupportLift 2 d.support
  · obtain ⟨d, hd, hc⟩ := hc
    rw [combineAxisDefectFamily_eq_on_support G hG d hd c hc]
    obtain ⟨a, ha, rfl⟩ := (hmem d).mp hd
    change (QuotientAddGroup.mk (axisPlanePoint 2 c) : AxisSquareTorus n Θ₁ Θ₂ 2) ∈
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 2) ''
        axisDefectSupport 2 a.1.1 τ.1 at hc
    obtain ⟨v, hv, hvc⟩ := hc
    have hvV : v ∈ V := by
      obtain ⟨x, hx, rfl⟩ := sosSmallLocality_lifted_pair_support_subset φ S 2 a.1 τ hv
      exact hSV hx
    obtain ⟨p, b, hb, hcb⟩ := sosSmallLocality_fiber_representative n Θ₁ Θ₂ 2 {v} c
      ⟨v, Set.mem_singleton v, hvc⟩
    have hbv : axisPlanePoint 2 b = v := hb
    have hbV : b ∈ axisPlanePoint 2 ⁻¹' V := by simpa only [Set.mem_preimage, hbv] using hvV
    have hσ := sosPhysicalPullback_periodic n Θ₁ Θ₂ (LocalCopy.copy π f S σ).1 p b
    have ha' := sosPhysicalPullback_periodic n Θ₁ Θ₂ (LocalCopy.copy π f S a.1).1 p b
    change (LocalCopy.copy π f S a.1).1 (π c) = (LocalCopy.copy π f S σ).1 (π c)
    rw [hcb, ha', hσ,
      LocalCopy.copy_on_neighborhood π f S hSV hinj a.1 hbV,
      LocalCopy.copy_on_neighborhood π f S hSV hinj σ hbV]
    exact (hp.1 a ha b (hbv.symm ▸ hv)).symm
  · rw [combineAxisDefectFamily_eq_off_support G hG c (by
      intro d hd hdq
      exact hc ⟨d, hd, hdq⟩)]
    by_contra hne
    have hm : π c ∈ π '' {x | σ.1 x ≠ τ.1 x} := by
      rw [← LocalCopy.copy_pair_disagreement_support π f S (hT.mono hST) σ τ]
      exact Ne.symm hne
    obtain ⟨x, hx, hxc⟩ := hm
    have hown : ∃ a ∈ F, axisPlanePoint 2 x ∈ axisDefectSupport 2 a.1.1 τ.1 := by
      by_contra hn
      push Not at hn
      exact hx (hp.2 x hn)
    obtain ⟨a, ha, hxa⟩ := hown
    let d := interfaceCopyVerticalDefect φ hφ S T hS hST hT V hSV hstar hV τ hτ a
    have hd : d ∈ G := (hmem d).mpr ⟨a, ha, rfl⟩
    apply hc
    refine ⟨d, hd, ?_⟩
    change (QuotientAddGroup.mk (axisPlanePoint 2 c) : AxisSquareTorus n Θ₁ Θ₂ 2) ∈
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 2) ''
        axisDefectSupport 2 a.1.1 τ.1
    exact ⟨axisPlanePoint 2 x, hxa, physicalQuotient_eq_implies_axisQuotient_eq n Θ₁ Θ₂ 2 x c hxc⟩

end Copy

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interfaceCopyVerticalDefect`, `interfaceCopiedVerticalFamily_separated`, `interfaceCopiedVerticalFamily_patch`

Source: `lem:interface-perturbed-anchored-lifting` parts 2--3, the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] (copied components pass the same
admissibility tests, in particular the no-bubble test; supports in different lifted components are not `∗`-adjacent;
the patch equation is preserved).  Lean: fix a torus, a vertically monotone reference `φ` (`hφ : IsMonotoneSurface`), a
finite sheet `S ⊆ T` with the physical projection injective on `T`, a transverse chart `V` of the vertical axis
(`hSV`, `hstar`, `hV`), a stage reference `τ` equal to the lifted reference off `S` and vertically monotone (`hτ`), and a
planar vertical defect `d` over `τ` (sorting equation `tetris 2 d = τ`, `AdmissibleOneStep`, nonempty connected
support).  `interfaceCopyVerticalDefect` is the periodic `AxisTorusDefect` over the copy of `τ`: configuration = copy of
`d`, support = projection of the planar support; its field `periodicBubbleFree` is `interfaceCopy_isBubbleFree` (the
defect itself is not vertically monotone).  Injective (`interfaceCopyVerticalDefect_injective`).  For a finite planar
family `F` with separated supports (`InterfaceLocalVerticalFamilySeparated`) the copied family is separated and, if `F`
realizes the planar state `σ` (`InterfaceLocalVerticalFamilyRealizes`), its patch is the copy of `σ`.  Quantifier order:
`φ, S, T, V, τ, F, σ`.  Constants: none.  No premise is a source premise (chart data and first-exit setting).
-/
