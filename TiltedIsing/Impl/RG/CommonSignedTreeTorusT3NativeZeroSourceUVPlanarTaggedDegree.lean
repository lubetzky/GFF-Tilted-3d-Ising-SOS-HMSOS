-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarCorrectionWindows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedComplement
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionCutoff

/-! # The complete-degree bound of the physical tagged planar section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped Classical ENNReal

local instance nativeUVPlanarTaggedDegreeOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- On the literal finite plane section the restricted compensated child
vanishes above the number of section jet occurrences. At primitive order
zero this is antisymmetry of the compensating jet. At positive primitive
orders it is the same ordered-support cancellation in the patch child. -/
theorem physicalT3_nativeUVPlanarCompensatedSection_eq_zero_of_card_lt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (window : Finset HexVertex) (V : Finset Pt) (k n : ℕ)
    (hn : Fintype.card (JetLeg × V) < n) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    vacuumPlanarSpatialRestrict V
      (fun _ => physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites window k) [] n a x = 0 := by
  let O := P.O i y
  cases k with
  | zero =>
    let J := JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y.val)
    change vacuumPlanarSpatialRestrict V (fun _ => J.value) [] n a x = 0
    apply vacuumPlanarSpatial_restrictedRaw_eq_zero_of_card_lt V (fun _ => J.value) [] hn a x
    apply vacuumPlanarSpatial_correctionCarry_eq
    intro σ
    have hperm : (∀ j, (x ∘ σ) j ∈ V) ↔ (∀ j, x j ∈ V) := by
      constructor
      · intro h j
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm j)
      · exact fun h j => h (σ j)
    by_cases h : ∀ j, x j ∈ V
    · simp only [vacuumPlanarSpatialRestrict, ite_eq_left h, ite_eq_left (hperm.mpr h),
        J.antisymmetric]
    · simp only [vacuumPlanarSpatialRestrict, ite_eq_right h, ite_eq_right (mt hperm.mp h),
        mul_zero]
  | succ k =>
    by_cases hx : ∀ j, x j ∈ V
    · simp only [vacuumPlanarSpatialRestrict, ite_eq_left hx,
        physicalT3NativeUVPlanarCompensatedWindowRaw, physicalT3NativeUVPlanarOuterWindowRaw]
      unfold coefficientRgZeroJetRaw
      split
      · let slot (j : Fin n) : JetLeg × V := (a j, ⟨x j, hx j⟩)
        have hRepeat : ¬ Function.Injective slot := by
          intro hinj
          have hcard := Fintype.card_le_of_injective slot hinj
          rw [Fintype.card_fin] at hcard
          exact (not_lt_of_ge hcard) hn
        let occ := initialEndpoint_originalTuple (fun j => (a j).1) (fun j => -x j)
        have hOcc : ¬ Function.Injective occ := by
          intro hinj
          apply hRepeat
          intro j l h
          apply hinj
          exact congrArg (fun u : JetLeg × V =>
            initialEndpoint_originalTuple (fun _ : Fin 1 => u.1.1)
              (fun _ => -u.2.val) 0) h
        change initialEndpoint_orderedSupport _ occ * _ = 0
        rw [initialEndpoint_orderedSupport_repeated _ occ hOcc, zero_mul]
      · rfl
    · simp only [vacuumPlanarSpatialRestrict, ite_eq_right hx]

/-- Once the cutoff covers the finite section, its bounded colour sum
is precisely the full tagged colour sum of the physical restricted
children. Vanishing outside the cutoff comes from the original ordered
coefficients on this section. -/
theorem physicalT3_nativeUVPlanarCompensatedSection_boundedColors_eq_tsum_of_card
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (window : Finset HexVertex) (V : Finset Pt) (r k cut n : ℕ)
    (hcut : Fintype.card (JetLeg × V) ≤ 2*cut)
    (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let O := P.O i y
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let U (j : ℕ) := vacuumPlanarSpatialRestrict V
      (fun _ => physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites window j) []
    (∑ j : VacuumPlanarSpatialBoundedColorIndex r cut,
      physicalT3NativeUVPlanarTaggedColor g (vacuumPlanarSpatial_boundedColorDatum j) U k n a x) =
      ∑' d : JetKernelOneStepColorDatum (r+1),
        physicalT3NativeUVPlanarTaggedColor g d U k n a x := by
  intro O g U
  have hU : (fun (j m : ℕ) (α : Fin m → JetLeg) (x : Fin m → Pt) =>
      if m ≤ 2*cut then U j m α x else 0) = U := by
    funext j m α z
    by_cases hm : m ≤ 2*cut
    · exact ite_eq_left hm
    · rw [ite_eq_right hm]
      exact (physicalT3_nativeUVPlanarCompensatedSection_eq_zero_of_card_lt
        Q P i y sites window V j m (hcut.trans_lt (lt_of_not_ge hm)) α z).symm
  have h := physicalT3_nativeUVPlanarTaggedDegreeSum_eq_tsum g U r k cut n a x
  dsimp only at h
  rw [hU] at h
  exact h

end TiltedIsing.Impl.RG.Packet3
