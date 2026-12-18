-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarCorrectionWindows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarOrderedWord
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSectionWindowLimit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSitePolynomial
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOuterSiteCoordinate
import TiltedIsing.Impl.RG.JetKernelLocalNorm
import Mathlib.Tactic

/-! # Odd-degree vanishing of the planar rows

The planar compensated window of every primitive order has no component in an odd degree, and the
canonical colour contractions of even inputs have an even number of retained fields. Hence the
tagged planar image row `uvFieldPlanarTaggedImageRow` vanishes at every odd chart degree, whatever
section restriction is applied to the children. The planar half of the odd-degree statement of the
finite-section comparison follows (Plan B).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer Weak51
open scoped Classical ENNReal FirstSourceGaussianBanach Topology

local instance uvPlaneOddOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

/-- Public copy of the private lemma of `UVPlanarOuterSiteCoordinate`: the finite-window planar
coefficient of a support of odd cardinality vanishes. -/
theorem physicalT3NativeUVPlanarOuterWindow_eq_zero_of_odd
    {I : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (S : Finset FieldOccurrence) (W : Finset HexVertex)
    (hS : ¬ Even S.card) (r : ℕ) :
    physicalT3NativeUVPlanarOuterWindow Q K L M sites z S W (r+1) = 0 :=
  nativeUVPlanarOuterWindow_eq_zero_of_odd Q K z L M sites S W hS r

section Raw

variable {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
  {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
  (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
  {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
  {s : {x : ℝ // 0 < x}} {b : ℝ}
  (P : VacuumPacketOneMember W support s b) (i : W.weights)
  (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)

/-- The planar window of a positive primitive order has no odd-degree component. -/
theorem physicalT3NativeUVPlanarOuterWindowRaw_eq_zero_of_odd
    (window : Finset HexVertex) (k n : ℕ) (hn : ¬ Even n) (α : Fin n → JetLeg)
    (x : Fin n → Pt) :
    physicalT3NativeUVPlanarOuterWindowRaw Q P i y sites window k n α x = 0 := by
  unfold physicalT3NativeUVPlanarOuterWindowRaw coefficientRgZeroJetRaw
  split_ifs with h
  · simp only [coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport]
    by_cases hinj : Function.Injective
        (initialEndpoint_originalTuple (fun j => (α j).1) (fun j => -x j))
    · have hcard : (Finset.univ.image
          (initialEndpoint_originalTuple (fun j => (α j).1) (fun j => -x j))).card = n := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have h0 := physicalT3NativeUVPlanarOuterWindow_eq_zero_of_odd Q (P.K i) y P.packingSize
        (P.packing i) sites (Finset.univ.image
          (initialEndpoint_originalTuple (fun j => (α j).1) (fun j => -x j))) window
        (by rwa [hcard]) k
      exact mul_eq_zero_of_left (mul_eq_zero_of_right _ h0) _
    · have h0 := initialEndpoint_orderedSupport_repeated
        (fun S => physicalT3NativeUVPlanarOuterWindow Q (P.K i) P.packingSize (P.packing i)
          sites y S window (k+1)) _ hinj
      exact mul_eq_zero_of_left h0 _
  · rfl

/-- The planar compensated window has no odd-degree component at any primitive order: order zero
is the exactly local compensating quadratic. -/
theorem physicalT3NativeUVPlanarCompensatedWindowRaw_eq_zero_of_odd
    (window : Finset HexVertex) (k n : ℕ) (hn : ¬ Even n) (α : Fin n → JetLeg)
    (x : Fin n → Pt) :
    physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites window k n α x = 0 := by
  cases k with
  | zero =>
    have h2 : n ≠ 2 := fun h => hn (h ▸ even_two)
    have h4 : n ≠ 4 := fun h => hn (h ▸ (by decide : Even 4))
    simp [physicalT3NativeUVPlanarCompensatedWindowRaw, JetKernel.localize, JetKernel.add,
      JetKernel.finSum, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, h2, h4]
  | succ k =>
    exact physicalT3NativeUVPlanarOuterWindowRaw_eq_zero_of_odd Q P i y sites window k n hn α x

end Raw

/-- A canonical colour contraction of kernels of even degree has no odd-degree component. -/
theorem physicalT3NativeUVPlanarTaggedColor_eq_zero_of_odd
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    (d : JetKernelOneStepColorDatum (r+1)) (U : ℕ → Raw) (k n : ℕ) (hn : ¬ Even n)
    (α : Fin n → JetLeg) (x : Fin n → Pt) :
    physicalT3NativeUVPlanarTaggedColor g d U k n α x = 0 := by
  have hne : n ≠ d.external := fun h => hn (h ▸ d.external_even)
  unfold physicalT3NativeUVPlanarTaggedColor
  refine Finset.sum_eq_zero fun z _ => ?_
  unfold sourceRGRawColorContraction sourceRGRawSector
  exact dif_neg hne

/-- Every tagged root of a family of children vanishes at odd degree, provided the root child
does. The contraction roots vanish by the evenness of the colour datum. -/
theorem physicalT3NativeUVPlanarTaggedRoot_eq_zero_of_odd
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : ℕ → Raw) (k : ℕ)
    (hU : ∀ n, ¬ Even n → ∀ α x, U k n α x = 0) (u : OrderedFieldRoot) (n : ℕ)
    (hn : ¬ Even n) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    physicalT3NativeUVPlanarTaggedRoot g U k u n α x = 0 := by
  rcases u with u | u | u
  · exact hU n hn α x
  · exact physicalT3NativeUVPlanarTaggedColor_eq_zero_of_odd g _ U k n hn α x
  · obtain ⟨r, d⟩ := u
    change ((r+2).factorial : ℂ)⁻¹ * physicalT3NativeUVPlanarTaggedColor g d U k n α x = 0
    rw [physicalT3NativeUVPlanarTaggedColor_eq_zero_of_odd g d U k n hn α x, mul_zero]

/-- The tagged planar image row vanishes at every odd chart degree, whatever the children are, as
long as the child of the tagged order has no odd-degree component. -/
theorem uvFieldPlanarTaggedImageRow_eq_zero_of_odd
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (K : ℕ → Raw) (k : ℕ)
    (hK : ∀ n, ¬ Even n → ∀ α x, K k n α x = 0) (j : FiniteVolumeJetIndex Γ[T])
    (hj : ¬ Even (j.1 + 2)) :
    uvFieldPlanarTaggedImageRow G D g K k j = 0 := by
  unfold uvFieldPlanarTaggedImageRow
  refine (tsum_congr fun u => ?_).trans tsum_zero
  rw [physicalT3NativeUVPlanarTaggedRoot_eq_zero_of_odd g K k hK u.2 (j.1+2) hj, mul_zero]

/-- The section restriction of a child with no odd-degree component has none. -/
theorem vacuumPlanarSpatialRestrict_eq_zero_of_odd (V : Finset Pt) (U : Raw) (n : ℕ)
    (hU : ∀ α x, U n α x = 0) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    vacuumPlanarSpatialRestrict V (fun _ => U) [] n α x = 0 := by
  unfold vacuumPlanarSpatialRestrict
  split_ifs
  · exact hU α x
  · rfl

/-- The planar half of the odd-degree statement of the finite-section comparison: for the section
restrictions of the planar compensated windows, the tagged planar image row of every positive
order vanishes at an odd chart degree. -/
theorem uvFieldPlanarTaggedImageRow_sectionWindow_eq_zero_of_odd
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (patch : Finset HexVertex) (V : Finset Pt) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ[T]) (hj : ¬ Even (j.1 + 2)) :
    uvFieldPlanarTaggedImageRow G D g
      (fun a => vacuumPlanarSpatialRestrict V
        (fun _ => physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites patch a) []) k j = 0 :=
  uvFieldPlanarTaggedImageRow_eq_zero_of_odd G D g _ k
    (fun n hn α x => vacuumPlanarSpatialRestrict_eq_zero_of_odd V _ n
      (fun α x => physicalT3NativeUVPlanarCompensatedWindowRaw_eq_zero_of_odd Q P i y sites
        patch k n hn α x) α x) j hj

/-- The native history window vanishes at odd degree: the emitted degree is even. -/
theorem physicalT3UVNativeJetHistoryVertexWindow_eq_zero_of_odd
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (cut : TorusFirstStepCutoff) (r : ℝ) (k d : ℕ) (hd : ¬ Even d)
    (U : Finset (UVNativeFieldEndpoint T)) (α : Fin d → JetLeg) (x : Fin d → Q[T]) :
    physicalT3UVNativeJetHistoryVertexWindow F β ξ hT G frame O ix cut r k d U α x = 0 := by
  unfold physicalT3UVNativeJetHistoryVertexWindow
  refine Finset.sum_eq_zero fun h _ => ?_
  have hne : d ≠ physicalT3OuterEmittedDegree h.val := fun e =>
    hd (e ▸ physicalT3OuterEmittedDegree_even h.val)
  dsimp only
  by_cases hU : ∀ v, h.val.1 v ∈ U
  · rw [if_pos hU, dif_neg hne]
  · rw [if_neg hU]

/-- The pinned native window vanishes at every odd chart degree. -/
theorem physicalT3UVPinnedNativeJetVertexWindow_eq_zero_of_odd
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (U : Finset (UVNativeFieldEndpoint T)) (k : ℕ) (j : FiniteVolumeJetIndex Γ[T])
    (hj : ¬ Even (j.1 + 2)) :
    physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix cut r U k j = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    have hz : ∀ α x, physicalT3UVNativeJetHistoryVertexWindow F β ξ hT G frame O ix cut r k
        (j.1+2) U α x = 0 := fun α x =>
      physicalT3UVNativeJetHistoryVertexWindow_eq_zero_of_odd F β ξ hT G frame O ix cut r k
        (j.1+2) hj U α x
    unfold physicalT3UVPinnedNativeJetVertexWindow physicalT3UVPinSiteCoefficient
      physicalT3UVFieldAlternatingImageFibre
    simp [hz]

/-- The finite-section comparison of every positive order vanishes at every odd chart degree. -/
theorem physicalT3_uvSectionDerivativeComparison_eq_zero_of_odd
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (r : ℝ)
    (sectionSites : ℕ × Finset HexVertex → Finset Pt) (t : ℕ × Finset HexVertex) (l : ℕ)
    (j : FiniteVolumeJetIndex Γ[T]) (hj : ¬ Even (j.1 + 2)) :
    physicalT3UVSectionDerivativeComparison Q P i y sites hT G frame ix r sectionSites t (l+1)
      j = 0 := by
  have h1 := physicalT3UVPinnedNativeJetVertexWindow_eq_zero_of_odd F β ξ hT G frame (P.O i y) ix
    (P.cut i) r (uvNativeFieldEndpointWindow T t.1) (l+1) j hj
  have h2 := uvFieldPlanarTaggedImageRow_sectionWindow_eq_zero_of_odd Q P i y sites G
    (physicalNativeShellChart (movingNativeChart (P.O i y)))
    (sourceRGShellPairing (P.O i y) (movingNativeCorrectionSymbol (P.O i y))) t.2 (sectionSites t)
    (l+1) j hj
  unfold physicalT3UVSectionDerivativeComparison
  dsimp only
  rw [h1, h2, sub_zero]

end TiltedIsing.Impl.RG.Packet3
