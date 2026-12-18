-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyNamedInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyJointMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionPhysicalOmissionInputs

import Mathlib.Tactic

/-! # Zero-budget retained exceptional input on the joint member -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

attribute [local irreducible] uvSectionS8JointMemberRowsAt uvSectionS8JointMemberRowsOfDatum

local notation "Window" => ℕ × Finset HexVertex
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

private theorem uvSectionJointKeep_project_not_inr
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (root : HexCoord) (p : TorusFirstTreesPlanarInput)
    (hkeep : UVSectionKeep D T root p)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex))
    (e : RGTorusEdgeOrbit T) :
    TorusFirstTreesPlanarInput.project T p hi ≠ Sum.inr e := by
  obtain ⟨A, rfl, hsupport, hsize⟩ := hkeep
  simp [TorusFirstTreesPlanarInput.project]

private theorem uvSectionJointEndpoint_pattern_small
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord) (patch : Finset HexVertex)
    (p : UVNativeFieldEndpoint T) (hp : p ∈ uvSectionEndpoints D T root patch) :
    ∃ P : RGTorusPattern T, p = .inl P ∧
      (rgTorusPatternSize P : ℝ) < D.cstar * (T.scale : ℝ) := by
  obtain ⟨matchOwner, hproject, hsmall⟩ := uvSection_exists_matchOwner D T root patch
  let q : ↥(uvSectionEndpoints D T root patch) := ⟨p, hp⟩
  obtain ⟨A, hA, hsupport, hkeepSize⟩ := (matchOwner q).property
  obtain ⟨hi, hproj⟩ := hproject q
  have hsize := (hsmall q A hA).2
  have hkeep : UVSectionKeep D T root ((matchOwner q).val.val) :=
    ⟨A, hA, hsupport, hkeepSize⟩
  cases p with
  | inl P =>
      refine ⟨P, rfl, ?_⟩
      simpa [torusFirstTreesInputPattern] using hsize
  | inr e =>
      have hneq := uvSectionJointKeep_project_not_inr D (T := T) root
        ((matchOwner q).val.val) hkeep hi e.val
      have heq : TorusFirstTreesPlanarInput.project T (matchOwner q).val.val hi =
          Sum.inr e.val := by
        calc
          TorusFirstTreesPlanarInput.project T (matchOwner q).val.val hi =
              Sum.elim Sum.inl (Sum.inr ∘ Subtype.val) (Sum.inr e) := hproj.symm
          _ = Sum.inr e.val := rfl
      exact (hneq heq).elim

private theorem uvSectionJointEndpoint_history_no_largeOwner
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord) (patch : Finset HexVertex)
    {k : ℕ} (h : UVNativeFieldHistory T k)
    (hmem : ∀ i, h.val.1 i ∈ uvSectionEndpoints D T root patch) :
    ¬ ∃ i : Fin (k+1), ∃ P : RGTorusPattern T,
      h.val.1 i = .inl P ∧ D.cstar * (T.scale : ℝ) ≤ (rgTorusPatternSize P : ℝ) := by
  rintro ⟨i, P, hi, hlarge⟩
  obtain ⟨P', hp', hsmall⟩ := uvSectionJointEndpoint_pattern_small D hT root patch
    (h.val.1 i) (hmem i)
  have hEq : P' = P := Sum.inl.inj (hp'.symm.trans hi)
  subst P'
  exact (not_le_of_gt hsmall) hlarge

private theorem uvSectionJointMemberExceptionRow_zero
    {F : RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β)
    (keepDec : DecidablePred (fun p : TorusFirstTreesPlanarInput =>
      UVSectionKeep F d.T 0 p)) (t : Window) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ[d.T]) :
    (let rows : UVSectionS8PhysicalRows P Γ[d.T] :=
      uvSectionS8JointMemberRowsOfDatum d keepDec
     rows.exceptional t (k+1) j) = 0 := by
  classical
  let patch := uvSectionS8WindowPatch t
  let H := UVNativeFieldHistory d.T k
  let histories : Finset H := Finset.univ.filter fun h =>
    ∀ v, h.val.1 v ∈ uvSectionEndpoints F d.T 0 patch
  let length (σ : Equiv.Perm (Fin (j.1+2))) (h : H) :=
    uvSectionFieldLength F d.hT 0 σ h
  have hNoLarge (h : H) (hh : h ∈ histories) :=
    uvSectionJointEndpoint_history_no_largeOwner F d.hT 0 patch h
      ((Finset.mem_filter.mp hh).2)
  have hlen (σ : Equiv.Perm (Fin (j.1+2))) (h : H) (hh : h ∈ histories) :
      length σ h ≠ none := by
    intro hnone
    have hlarge :=
      PhysicalT3Successor.uvSectionExceptional_none_imp_largeOwner F d.hT 0 σ h hnone
    exact hNoLarge h hh hlarge
  unfold uvSectionS8JointMemberRowsOfDatum uvSectionS8JointMemberRowsAt
  apply Finset.sum_eq_zero
  intro σ _
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro h hh
  have hnotNone := hlen σ h hh
  have hnot : (length σ h).isNone = false := by
    cases hl : length σ h with
    | none => exact False.elim (hnotNone hl)
    | some L => rfl
  simp [length, hnot]

private theorem uvSectionPhysicalExceptionRow_zero
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ[d.T]) :
    uvSectionS8PhysicalRowsAt d t (k+1) j 3 = 0 := by
  classical
  unfold uvSectionS8PhysicalRowsAt
  let patch := uvSectionS8WindowPatch t
  let H := UVNativeFieldHistory d.T k
  let histories : Finset H := Finset.univ.filter fun h =>
    ∀ v, h.val.1 v ∈ uvSectionEndpoints F d.T 0 patch
  let length (σ : Equiv.Perm (Fin (j.1+2))) (h : H) :=
    uvSectionFieldLength F d.hT 0 σ h
  have hNoLarge (h : H) (hh : h ∈ histories) :=
    uvSectionJointEndpoint_history_no_largeOwner F d.hT 0 patch h
      ((Finset.mem_filter.mp hh).2)
  have hlen (σ : Equiv.Perm (Fin (j.1+2))) (h : H) (hh : h ∈ histories) :
      length σ h ≠ none := by
    intro hnone
    have hlarge :=
      PhysicalT3Successor.uvSectionExceptional_none_imp_largeOwner F d.hT 0 σ h hnone
    exact hNoLarge h hh hlarge
  apply Finset.sum_eq_zero
  intro σ _
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro h hh
  have hnotNone := hlen σ h hh
  have hnot : (length σ h).isNone = false := by
    cases hl : length σ h with
    | none => exact False.elim (hnotNone hl)
    | some L => rfl
  simp [length, hnot]

/-- The retained exceptional input on the corrected joint-member rows has zero budget. Its
exceptional row vanishes by the owner-to-endpoint smallness statement and the implication from an
undefined section length to a large owner; the physical zero-budget producer supplies the
consumer contract after the row adapter below. -/
theorem physicalT3_uvSectionS8_jointMemberExceptionalInput_zero
    {F : ℝ → RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (Data : ∀ β : ℝ, Type*)
    (datum : ∀ β, Data β → UVSectionS8PhysicalDatum (F β) P β)
    (keepDec : ∀ β d,
      DecidablePred (fun p : TorusFirstTreesPlanarInput =>
        UVSectionKeep (F β) (datum β d).T 0 p))
    (κ ρ Cd cd rate : ℝ) :
    (let rows : ∀ β : ℝ, (d : Data β) →
        UVSectionS8PhysicalRows P Γ[(datum β d).T] :=
      fun β d => uvSectionS8JointMemberRowsOfDatum (datum β d) (keepDec β d)
     ExceptionalInput P (fun β d => (datum β d).T) rows κ ρ Cd cd rate 0) := by
  classical
  let jointRows : ∀ β : ℝ, (d : Data β) →
      UVSectionS8PhysicalRows P Γ[(datum β d).T] :=
    fun β d => uvSectionS8JointMemberRowsOfDatum (datum β d) (keepDec β d)
  have hT109 := physicalT3_uvSectionS8_exceptionalInput_zero P Data datum κ ρ Cd cd rate
  have hRows : ∀ β (d : Data β) (t : Window) (k : ℕ)
      (j : FiniteVolumeJetIndex Γ[(datum β d).T]),
      uvSectionS8Component (jointRows β d) 3 t k j =
        uvSectionS8Component (uvSectionS8PhysicalRowsOfDatum (datum β d)) 3 t k j := by
    intro β d t k j
    by_cases hk : k = 0
    · simp [uvSectionS8Component, hk]
    · cases k with
      | zero => exact (hk rfl).elim
      | succ k' =>
          by_cases he : Even (j.1 + 2)
          · simp only [uvSectionS8Component, if_neg hk, if_pos he]
            have hJoint :
                (jointRows β d).exceptional t (k' + 1) j = 0 := by
              simpa only [jointRows] using
                (uvSectionJointMemberExceptionRow_zero (datum β d) (keepDec β d) t k' j)
            have hJointRaw :
                uvSectionS8RawComponent (jointRows β d) 3 t (k' + 1) j = 0 := by
              change (jointRows β d).exceptional t (k' + 1) j = 0
              exact hJoint
            have hPhysicalRaw :
                uvSectionS8RawComponent (uvSectionS8PhysicalRowsOfDatum (datum β d))
                    3 t (k' + 1) j = 0 := by
              change uvSectionS8PhysicalRowsAt (datum β d) t (k' + 1) j 3 = 0
              exact uvSectionPhysicalExceptionRow_zero (datum β d) t k' j
            rw [hJointRaw, hPhysicalRaw]
          · simp [uvSectionS8Component, hk, he]
  change ExceptionalInput P (fun β d => (datum β d).T) jointRows κ ρ Cd cd rate 0
  simpa [ExceptionalInput, Input, uvSectionS8MassAt, hRows] using hT109

end TiltedIsing.Impl.RG.Packet3
