-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyJointMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLengthDomain
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionFieldGeometry
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionNativeEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVImages
import Mathlib.Tactic

/-! # The short physical row histories lie on the all-degree tuple carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Window" => ℕ × Finset HexVertex
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))

universe u

private theorem eq_mp_trans_shortCarrier {α β γ : Sort u}
    (h₁ : α = β) (h₂ : β = γ)
    (x : α) : Eq.mp (h₁.trans h₂) x = Eq.mp h₂ (Eq.mp h₁ x) := by
  cases h₁
  cases h₂
  rfl

private theorem eq_mpr_mp_shortCarrier {α β : Sort u} (h : α = β) (x : α) :
    Eq.mpr h (Eq.mp h x) = x := by
  cases h
  rfl

private theorem fastMember_cast_eq_mp_shortCarrier
    {A B : DressedDispersionSourceFastFamily} (h : A = B)
    (x : DressedSourceParameter A.toSmall.s₀.val A.toSmall.bStar) :
    h ▸ x = Eq.mp (congrArg (fun z : DressedDispersionSourceFastFamily =>
      DressedSourceParameter z.toSmall.s₀.val z.toSmall.bStar) h) x := by
  cases h
  rfl

/-- The additional small-scale cap for signed image periodization on the selected physical member.
The joint member selector should include this cap in its `capFor` minimum when it constructs the
member used by the short covariance rows. -/
noncomputable def uvSectionS8NativeImageCap (support H : {x : ℝ // 0 < x}) :
    {x : ℝ // 0 < x} := by
  let h := physicalT3_nativeUVEntry_images_on_member
    support.val H.val support.property H.property
  exact ⟨Classical.choose h, (Classical.choose_spec h).1⟩

/-- The joint selector cap that simultaneously supplies the inverse-reserve and native-image
caps required by the short covariance rows. Pass this value as its `capFor` component. -/
noncomputable def uvSectionS8JointMemberShortCap
    (support H floorRate : {x : ℝ // 0 < x}) : {x : ℝ // 0 < x} := by
  let scaleCap := uvSectionS8JointMemberScaleInverseCap support floorRate
  let imageCap := uvSectionS8NativeImageCap support H
  exact ⟨min scaleCap.val imageCap.val, lt_min scaleCap.property imageCap.property⟩

/-- A member selected under the joint short cap is within the native image cap. -/
theorem uvSectionS8_nativeImageCap_of_jointShortCap
    {support H floorRate : {x : ℝ // 0 < x}} {s : {x : ℝ // 0 < x}}
    (hcap : s.val ≤ (uvSectionS8JointMemberShortCap support H floorRate).val) :
    s.val ≤ (uvSectionS8NativeImageCap support H).val := by
  exact hcap.trans (min_le_right _ _)

/-- The signed images of the selected member's native covariance sum to the covariance entry used
by the short BBF rows. This is the `HasSum` premise for both selected and residual short changes. -/
theorem uvSectionS8_shortCovariance_hasSum_of_nativeImageCap
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {P : VacuumPacketOneMember W support s b}
    {β : ℝ} (d : UVSectionS8PhysicalDatum D P β) (hSupport : 0 < support)
    (hImageCap : s.val ≤ (uvSectionS8NativeImageCap
      ⟨support, hSupport⟩ ⟨D.shapeConstant, D.shapeConstant_pos⟩).val)
    (hr : d.receivingRadius ≠ 0)
    (a k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis))) :
    let lift (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis))) :=
      uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i)
    HasSum (physicalVacuumNativeSiteImage d.frame (P.O d.i d.y) 0 (lift a) (lift k))
      ((physicalTorusUVEffectiveSiteCovariance d.G d.frame (P.O d.i d.y) (P.cut d.i)
        d.receivingRadius d.G.sites 0) a k) := by
  classical
  have hCapExists := physicalT3_nativeUVEntry_images_on_member support D.shapeConstant
    hSupport D.shapeConstant_pos
  have hImageCap' : s.val ≤ Classical.choose hCapExists := by
    change s.val ≤ Classical.choose hCapExists at hImageCap
    exact hImageCap
  obtain ⟨M, c, hM, hc, hEntry⟩ := (Classical.choose_spec hCapExists).2 W s b P hImageCap'
  let lift (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis))) :=
    uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i)
  have hx (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis))) :
      (lift i : HexCoord ⧸ rgPeriodLattice d.T.basis) = rgBerezinCoordinateIndex d.T i :=
    physicalT3_uvMatchedSiteLift_project d.T 0 _
  let familyParamEq := congrArg (fun z : DressedDispersionSourceFastFamily =>
    DressedSourceParameter z.toSmall.s₀.val z.toSmall.bStar) d.hFrameFamily
  let scaleParamEq := congrArg₂ DressedSourceParameter d.hScale d.hStar
  let z : DressedSourceParameter (P.fast d.i).toSmall.s₀.val
      (P.fast d.i).toSmall.bStar := d.hFrameFamily ▸ d.frame.member
  have hmember : d.hFrameFamily ▸ d.frame.member = z := rfl
  have hscaleParamEq : scaleParamEq = rfl := Subsingleton.elim _ _
  have hzy : z = d.y := by
    have hm := d.hFrameMember
    rw [eq_mp_trans_shortCarrier familyParamEq scaleParamEq] at hm
    rw [hscaleParamEq] at hm
    have hzEq := fastMember_cast_eq_mp_shortCarrier d.hFrameFamily d.frame.member
    exact hzEq.trans hm
  have h := hEntry D le_rfl d.hT d.i z d.G d.frame d.hFrameFamily
    hmember d.receivingRadius hr a k (lift a) (lift k) (hx a) (hx k)
  rw [hzy] at h
  exact h.2.1

/-- The covariance `HasSum` follows directly from the combined selector cap used in `capFor`. -/
theorem uvSectionS8_shortCovariance_hasSum_of_jointShortCap
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {P : VacuumPacketOneMember W support s b}
    {β : ℝ} (d : UVSectionS8PhysicalDatum D P β) (hSupport : 0 < support)
    (floorRate : {x : ℝ // 0 < x})
    (hcap : s.val ≤ (uvSectionS8JointMemberShortCap
      ⟨support, hSupport⟩ ⟨D.shapeConstant, D.shapeConstant_pos⟩ floorRate).val)
    (hr : d.receivingRadius ≠ 0)
    (a k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis))) :
    let lift (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis))) :=
      uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i)
    HasSum (physicalVacuumNativeSiteImage d.frame (P.O d.i d.y) 0 (lift a) (lift k))
      ((physicalTorusUVEffectiveSiteCovariance d.G d.frame (P.O d.i d.y) (P.cut d.i)
        d.receivingRadius d.G.sites 0) a k) := by
  apply uvSectionS8_shortCovariance_hasSum_of_nativeImageCap d hSupport
    (uvSectionS8_nativeImageCap_of_jointShortCap hcap) hr

/-- A short summand in the selected-member physical row is represented by the small-pattern tuple
carrier at its actual emitted degree. The length witness can be passed to the field-geometry lemma
to place every support vertex in the quarter-systole ball. This binds the short-history index
to the tuple carrier without restricting the output degree to four. -/
theorem uvSectionS8_shortHistory_carrier_of_member
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum D P β)
    (order : ℕ) (j : FiniteVolumeJetIndex Γ[d.T])
    (σ : Equiv.Perm (Fin (j.1 + 2))) (h : UVNativeFieldHistory d.T order)
    (hdegree : physicalT3OuterEmittedDegree h.val = j.1 + 2)
    (hshort : (uvSectionFieldLength D d.hT 0 σ h).any
      (fun L => decide (L < vacuumTreeSystole d.T / 4)) = true) :
    ∃ q : PhysicalT3Successor.UVSmallTupleCarrier D d.T order,
      PhysicalT3Successor.uvSmallTupleToField q = h ∧
      (∃ L, uvSectionFieldLength D d.hT 0 σ h = some L ∧
        L < vacuumTreeSystole d.T / 4) := by
  classical
  let R := vacuumTreeSystole d.T / 4
  have hsome : ∃ L, uvSectionFieldLength D d.hT 0 σ h = some L := by
    cases hlen : uvSectionFieldLength D d.hT 0 σ h with
    | none => simp [hlen] at hshort
    | some L => exact ⟨L, rfl⟩
  obtain ⟨L, hL⟩ := hsome
  have hlt : L < R := by
    have hsomeShort : (some L : Option ℝ).any (fun x => decide (x < R)) = true := by
      simpa [hL, R] using hshort
    simpa only [Option.any_some, decide_eq_true_eq] using hsomeShort
  obtain ⟨q, hq⟩ := uvSectionFieldLength_dom_at_consumer_degree d.hT 0 σ h L hL hdegree
  exact ⟨q, hq, ⟨L, hL, hlt⟩⟩

 /-- Every vertex in a primitive of a selected-member short history has its owner lift in the
quarter-systole ball. This is the projected-patch premise needed by the short covariance rows. -/
theorem uvSectionS8_shortHistory_support_in_ball
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum D P β)
    (j : FiniteVolumeJetIndex Γ[d.T])
    (σ : Equiv.Perm (Fin (j.1 + 2))) (order : ℕ)
    (h : UVNativeFieldHistory d.T order)
    (hdegree : physicalT3OuterEmittedDegree h.val = j.1 + 2)
    (hshort : (uvSectionFieldLength D d.hT 0 σ h).any
      (fun L => decide (L < vacuumTreeSystole d.T / 4)) = true)
    (i : Fin (order + 1)) {z : QuotientHexVertex (rgPeriodLattice d.T.basis)}
    (hz : z ∈ torusFirstTreesInputSupport (h.val.1 i)) :
    (uvSectionOwners d.T 0 z.1, z.2) ∈ uvSectionBall d.T 0 := by
  obtain ⟨_, _, ⟨L, hL, hlt⟩⟩ := uvSectionS8_shortHistory_carrier_of_member
    d order j σ h hdegree hshort
  exact uvSectionFieldLength_mem_ball_of_lt D d.hT 0 σ h hdegree.symm
    (by omega) hL hz hlt

/-- The increasing finite patch eventually contains the complete quarter-systole ball. This is
the window-side premise needed to project a short history's endpoints into `uvSectionEndpoints`. -/
theorem uvSectionS8WindowPatch_eventually_contains_ball
    {T : RGTorusShape} :
    ∀ᶠ t : Window in 𝓕, uvSectionBall T 0 ⊆ uvSectionS8WindowPatch t := by
  have h : ∀ᶠ U : Finset HexVertex in (Filter.atTop : Filter (Finset HexVertex)),
      uvSectionBall T 0 ⊆ U.image firstTreePatchVertexEquiv.symm := by
    apply (Filter.eventually_all_finset (uvSectionBall T 0)).2
    intro v hv
    filter_upwards [Filter.eventually_ge_atTop
      ({firstTreePatchVertexEquiv v} : Finset HexVertex)] with U hU
    apply Finset.mem_image.mpr
    refine ⟨firstTreePatchVertexEquiv v, ?_, by simp⟩
    exact hU (by simp)
  exact Filter.tendsto_snd.eventually h

/-- Every endpoint of a short member history lies in the projected section patch once the
finite window contains the owner ball. This supplies the endpoint mask required by the selected
short covariance rows. -/
theorem uvSectionS8_shortHistory_endpoint_mem_of_ballPatch
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum D P β) (patch : Finset HexVertex)
    (hpatch : uvSectionBall d.T 0 ⊆ patch)
    (j : FiniteVolumeJetIndex Γ[d.T]) (σ : Equiv.Perm (Fin (j.1 + 2)))
    (order : ℕ) (h : UVNativeFieldHistory d.T order)
    (hdegree : physicalT3OuterEmittedDegree h.val = j.1 + 2)
    (hshort : (uvSectionFieldLength D d.hT 0 σ h).any
      (fun L => decide (L < vacuumTreeSystole d.T / 4)) = true)
    (i : Fin (order + 1)) :
    h.val.1 i ∈ uvSectionEndpoints D d.T 0 patch := by
  obtain ⟨_, _, ⟨L, hL, hlt⟩⟩ := uvSectionS8_shortHistory_carrier_of_member
    d order j σ h hdegree hshort
  exact uvSectionFieldLength_endpoint_mem_of_lt D d.hT 0 patch hpatch σ h hdegree.symm
    (by omega) hL hlt i

/-- The endpoint projection premise for the actual selected-member short row holds eventually on
the product of the growing physical windows. -/
theorem uvSectionS8_shortHistory_endpoints_eventually_projected
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum D P β)
    (j : FiniteVolumeJetIndex Γ[d.T]) (σ : Equiv.Perm (Fin (j.1 + 2)))
    (order : ℕ) (h : UVNativeFieldHistory d.T order)
    (hdegree : physicalT3OuterEmittedDegree h.val = j.1 + 2)
    (hshort : (uvSectionFieldLength D d.hT 0 σ h).any
      (fun L => decide (L < vacuumTreeSystole d.T / 4)) = true) :
    ∀ᶠ t : Window in 𝓕,
      ∀ i : Fin (order + 1),
        h.val.1 i ∈ uvSectionEndpoints D d.T 0 (uvSectionS8WindowPatch t) := by
  filter_upwards [uvSectionS8WindowPatch_eventually_contains_ball (T := d.T)] with t hpatch
  intro i
  exact uvSectionS8_shortHistory_endpoint_mem_of_ballPatch d _ hpatch j σ order h
    hdegree hshort i

end TiltedIsing.Impl.RG.Packet3
