-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedPlanarVerticalFamily

/-! # Assembling the planar third stage of a complete history

Continuation of `InterfacePerturbedPlanarVerticalFamily`
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`], part 3): the planar
no-bubble admissibility of every lifted vertical defect and of the lifted interface, the separation
of the lifted family, the patch equations of the lifted interface, and the packaging into the carrier
`InterfaceFinitePlanarVerticalDefect` of the planar third stage. Everything is relative to the chart
data `InterfaceVerticalChart` and a complete history `K` localized on its sheet.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

local notation "qCube" => (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)

section Assembly

variable (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) (ch : InterfaceVerticalChart n Θ₁ Θ₂)

/-- **Planar admissibility of a lifted vertical defect** (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; no height cutoff). The
lifted final surface is an SOS spin (`hF`), e.g. by `interface_exists_sosSpin_of_antitone` once its
vertical order is known. -/
theorem interfaceVerticalDefectState_admissible (hK : InterfaceVerticalLocalized K ch.S)
    (hF : ∃ h : Square → ℤ, interfaceLiftedFinal K ch = sosSpin h)
    (d : {d // d ∈ K.verticalDefects}) :
    AdmissibleOneStep (interfaceVerticalDefectState K ch d.1) := by
  obtain ⟨M, hM, hB⟩ := d.1.periodicBubbleFree
  exact interfaceLiftSpin_admissible (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) φ.1 d.1.configuration
    K.lower.finalSurface ch.S ch.V ch.inj ch.squares ch.star
    (interfaceVerticalDefect_localized K ch hK d.1 d.2)
    (interfaceBubbleFree_planeNoBubble M _ hM hB) hF

/-- **Planar admissibility of the lifted interface** (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem interfaceLiftedInterface_admissible (hK : InterfaceVerticalLocalized K ch.S)
    (hF : ∃ h : Square → ℤ, interfaceLiftedFinal K ch = sosSpin h) :
    AdmissibleOneStep (interfaceLiftedInterface K ch) := by
  obtain ⟨M, hM, hB⟩ := K.interfaceAdmissible
  exact interfaceLiftSpin_admissible (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) φ.1 K.interface
    K.lower.finalSurface ch.S ch.V ch.inj ch.squares ch.star hK.interface
    (interfaceBubbleFree_planeNoBubble M _ hM hB) hF

/-- The lifted interface is a finite planar state over the lifted final surface. -/
theorem interfaceLiftedInterface_finite :
    {c | interfaceLiftedInterface K ch c ≠ interfaceLiftedFinal K ch c}.Finite :=
  ch.finite.subset (interfaceLiftSpin_diff_subset φ.1 K.interface K.lower.finalSurface ch.S)

/-- The lifted interface sorts onto the lifted final surface (§3.3 [`sec:interface`], `verticalTetris`). -/
theorem interfaceLiftedInterface_tetris (hK : InterfaceVerticalLocalized K ch.S) :
    tetris 2 (interfaceLiftedInterface K ch) = interfaceLiftedFinal K ch := by
  let f := sosSmallLocality_surfaceSpin φ
  let sd := sosSmallLocality_localizedSurfaceState φ (interfaceSurfaceOf K) ch.S hK.interface
  let st := sosSmallLocality_localizedSurfaceState φ (interfaceFinalSurface K) ch.S hK.final
  have hends : HasFiberEnds 2 φ.1 :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ φ.1 (Classical.choose_spec φ.2) 2
  have hmono : AntitoneIn 2 φ.1 := hφ.2.2
  have hinj := interfaceVerticalChart_sheet ch
  let E := LocalCopy.equiv qCube f ch.S hinj
  have hdfe : HasFiberEnds 2 (E.symm sd).1 :=
    sosSmallLocality_finiteChange_hasFiberEnds _ _ ch.S ch.finite (E.symm sd).2 2 hends
  apply (sosSmallLocality_copy_sorting_pair_iff n Θ₁ Θ₂ 2 f ch.S ch.V ch.squares ch.inj
    (E.symm sd) (E.symm st) hends hdfe (tetris_eq_self_of_antitone 2 φ.1 hends hmono)).mp
  have hsd := E.apply_symm_apply sd
  have hst := E.apply_symm_apply st
  change LocalCopy.copy _ _ ch.S (E.symm sd) = sd at hsd
  change LocalCopy.copy _ _ ch.S (E.symm st) = st at hst
  rw [hsd, hst]
  exact K.verticalTetris

/-- The lift of the family is injective: no two periodic vertical defects have the same lift. -/
theorem interfaceVerticalDefectState_injective (hK : InterfaceVerticalLocalized K ch.S) :
    Function.Injective (fun d : {d // d ∈ K.verticalDefects} =>
      interfaceVerticalDefectState K ch d.1) := by
  intro d e hde
  exact sosSmallLocality_axisFamilyLiftMember_injective φ (interfaceFinalSurface K) ch.S
    K.verticalDefects K.verticalSeparated hK.final (interfaceVertical_patch_localized K ch hK)
    (interfaceVerticalChart_sheet ch) (Subtype.ext hde)

/-- **Separation of the lifted vertical family**: distinct members have planar supports that are
disjoint and not `∗`-adjacent (the quotient separation `K.verticalSeparated`, transferred through the
injective chart). -/
theorem interfaceVerticalFamily_separated (hK : InterfaceVerticalLocalized K ch.S)
    (d : {d // d ∈ K.verticalDefects}) (e : {d // d ∈ K.verticalDefects}) (hde : d ≠ e) :
    ∀ x ∈ axisDefectSupport 2 (interfaceVerticalDefectState K ch d.1) (interfaceLiftedFinal K ch),
    ∀ y ∈ axisDefectSupport 2 (interfaceVerticalDefectState K ch e.1) (interfaceLiftedFinal K ch),
      ¬ (x = y ∨ SqStarAdj x y) := by
  have hUV : axisPlanePoint 2 '' ch.S ⊆ ch.V := by
    rintro x ⟨c, hc, rfl⟩
    exact ch.squares hc
  intro x hx y hy hxy
  have hxU := interfaceVerticalDefectState_support_subset K ch hK d hx
  have hyU := interfaceVerticalDefectState_support_subset K ch hK e hy
  have hqx : (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ 2) ∈ d.1.support := by
    rw [← interfaceVerticalDefectState_support_image K ch hK d]
    exact ⟨x, hx, rfl⟩
  have hqy : (QuotientAddGroup.mk y : AxisSquareTorus n Θ₁ Θ₂ 2) ∈ e.1.support := by
    rw [← interfaceVerticalDefectState_support_image K ch hK e]
    exact ⟨y, hy, rfl⟩
  refine K.verticalSeparated d.1 d.2 e.1 e.2 (fun h => hde (Subtype.ext h)) _ hqx _ hqy ?_
  rcases hxy with rfl | hadj
  · exact Or.inl rfl
  · exact Or.inr (by
      have := (sosSmallLocality_axisAdj_iff n Θ₁ Θ₂ 2 (axisPlanePoint 2 '' ch.S) ch.V hUV ch.star
        ch.inj hxU hyU).mpr hadj
      exact this)

/-- A column of the lifted interface agrees with the member on the member's support (§3.3 [`sec:interface`],
`patch`, first clause), for every cube over the support. -/
theorem interfaceLiftedInterface_patch_support (hK : InterfaceVerticalLocalized K ch.S)
    (d : {d // d ∈ K.verticalDefects}) (c : Cube)
    (hc : axisPlanePoint 2 c ∈ axisDefectSupport 2 (interfaceVerticalDefectState K ch d.1)
      (interfaceLiftedFinal K ch)) :
    interfaceLiftedInterface K ch c = interfaceVerticalDefectState K ch d.1 c := by
  by_cases hcS : c ∈ ch.S
  · rw [interfaceLiftedInterface, interfaceVerticalDefectState,
      interfaceLiftSpin_of_mem hcS, interfaceLiftSpin_of_mem hcS]
    have hq : (QuotientAddGroup.mk (axisPlanePoint 2 c) : AxisSquareTorus n Θ₁ Θ₂ 2) ∈
        d.1.support := by
      rw [← interfaceVerticalDefectState_support_image K ch hK d]
      exact ⟨_, hc, rfl⟩
    have := combineAxisDefectFamily_eq_on_support K.verticalDefects K.verticalSeparated d.1 d.2 c hq
    rw [← K.interfaceIsPatch] at this
    exact this
  · rw [interfaceLiftedInterface, interfaceVerticalDefectState,
      interfaceLiftSpin_of_notMem hcS, interfaceLiftSpin_of_notMem hcS]

/-- Off the supports of the lifted family the lifted interface is the lifted final surface (§3.3 [`sec:interface`], `patch`, second clause). -/
theorem interfaceLiftedInterface_patch_off (hK : InterfaceVerticalLocalized K ch.S) (c : Cube)
    (hc : ∀ d : {d // d ∈ K.verticalDefects}, axisPlanePoint 2 c ∉
      axisDefectSupport 2 (interfaceVerticalDefectState K ch d.1) (interfaceLiftedFinal K ch)) :
    interfaceLiftedInterface K ch c = interfaceLiftedFinal K ch c := by
  by_cases hcS : c ∈ ch.S
  · rw [interfaceLiftedInterface, interfaceLiftedFinal, interfaceLiftSpin_of_mem hcS,
      interfaceLiftSpin_of_mem hcS]
    have hcV : axisPlanePoint 2 c ∈ ch.V := ch.squares hcS
    have hoff : ∀ d ∈ K.verticalDefects, axisPlanePoint 2 c ∉ axisSupportLift 2 d.support := by
      intro d hd hmem
      have hq : (QuotientAddGroup.mk (axisPlanePoint 2 c) : AxisSquareTorus n Θ₁ Θ₂ 2) ∈
          d.support := hmem
      have himg := interfaceVerticalDefectState_support_image K ch hK ⟨d, hd⟩
      rw [← himg] at hq
      obtain ⟨x, hx, hxq⟩ := hq
      have hxV : x ∈ ch.V := by
        obtain ⟨s, hs, hsx⟩ := interfaceVerticalDefectState_support_subset K ch hK ⟨d, hd⟩ hx
        exact hsx ▸ ch.squares hs
      have hxc : x = axisPlanePoint 2 c := ch.inj hxV hcV hxq
      exact hc ⟨d, hd⟩ (hxc ▸ hx)
    have := combineAxisDefectFamily_eq_off_support K.verticalDefects K.verticalSeparated c hoff
    rw [← K.interfaceIsPatch] at this
    exact this
  · rw [interfaceLiftedInterface, interfaceLiftedFinal, interfaceLiftSpin_of_notMem hcS,
      interfaceLiftSpin_of_notMem hcS]

/-- A lifted vertical defect as an element of the planar carrier `InterfaceFinitePlanarVerticalDefect`
over the lifted final surface. -/
def interfaceVerticalDefectLift (hK : InterfaceVerticalLocalized K ch.S)
    (hF : ∃ h : Square → ℤ, interfaceLiftedFinal K ch = sosSpin h)
    (d : {d // d ∈ K.verticalDefects}) :
    InterfaceFinitePlanarVerticalDefect (interfaceLiftedFinal K ch) :=
  ⟨⟨interfaceVerticalDefectState K ch d.1, interfaceVerticalDefectState_finite K ch d.1⟩,
    interfaceVerticalDefectState_tetris K ch hK d,
    interfaceVerticalDefectState_admissible K ch hK hF d,
    interfaceVerticalDefectState_support_nonempty K ch hK d,
    interfaceVerticalDefectState_support_connected K ch hK d⟩

theorem interfaceVerticalDefectLift_injective (hK : InterfaceVerticalLocalized K ch.S)
    (hF : ∃ h : Square → ℤ, interfaceLiftedFinal K ch = sosSpin h) :
    Function.Injective (interfaceVerticalDefectLift K ch hK hF) := by
  intro d e hde
  exact interfaceVerticalDefectState_injective K ch hK
    (congrArg (fun x : InterfaceFinitePlanarVerticalDefect (interfaceLiftedFinal K ch) => x.1.1)
      hde)

/-- The planar third stage of the history: the unordered family of lifted vertical defects. -/
def interfaceVerticalFamilyLift (hK : InterfaceVerticalLocalized K ch.S)
    (hF : ∃ h : Square → ℤ, interfaceLiftedFinal K ch = sosSpin h) :
    Finset (InterfaceFinitePlanarVerticalDefect (interfaceLiftedFinal K ch)) :=
  K.verticalDefects.attach.map ⟨interfaceVerticalDefectLift K ch hK hF,
    interfaceVerticalDefectLift_injective K ch hK hF⟩

end Assembly

end
end TiltedIsing.Impl.Interface

/-!
## Statement — planar admissibility, separation and patch of the lifted third stage

Source: the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] (no-bubble transfer), the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] (anchoring and separation of supports),
§3.3 [`sec:interface`] (patch). `interfaceVerticalDefectState_admissible`, `interfaceLiftedInterface_admissible`:
`AdmissibleOneStep` of every lifted vertical defect and of the lifted interface, given that the lifted
final surface is an SOS spin (`hF`; discharged for the lifted two-step history in
`interfaceLiftedFinal_isSosSpin`), via `interfaceLiftSpin_admissible`. `interfaceVerticalFamily_separated`:
distinct lifted members have disjoint, non-`∗`-adjacent planar supports (periodic separation through the
injective chart). `interfaceLiftedInterface_patch_support`, `_patch_off`: the two patch clauses of
`InterfaceFinitePlanarHistory`. `interfaceLiftedInterface_tetris`: the lifted interface sorts onto the lifted
final surface. `interfaceVerticalDefectState_injective`, `interfaceVerticalDefectLift`,
`interfaceVerticalFamilyLift`: the family as elements of `InterfaceFinitePlanarVerticalDefect`. All relative
to the chart data `InterfaceVerticalChart` and the localization `InterfaceVerticalLocalized K S`.
-/
