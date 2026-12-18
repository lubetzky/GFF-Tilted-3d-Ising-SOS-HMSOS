-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPrincipalWindowDifference
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarOrderedWord
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarCorrectionWindows

/-! # The section coefficient test in receiving-chart units -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

/-- The ordered signed coefficient test, with the initial receiving site
pinned to zero, differs from the corresponding chart coefficient by
the product of the nonroot site phases. -/
theorem uvFieldPinAlternating_eq_signedSum_div_gauge
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (D : AdaptedInfraredCutoffData)
    (c : (d : ℕ) → (Fin d → JetLeg) → (Fin d → Q[T]) → ℂ) (j : FiniteVolumeJetIndex Γ[T]) :
    let x : Fin (j.1+2) → Q[T] := Fin.cons 0 j.2.2
    let gauge := ∏ i, finiteVolumeBBFLegGauge Γ[T] (G.flavorTwist D)
      (j.2.1 i.succ).1 (j.2.2 i)
    uvFieldPinAlternating G D c j =
      (∑ σ : Equiv.Perm (Fin (j.1+2)), (σ.sign : ℂ) *
        c (j.1+2) (j.2.1 ∘ σ) (x ∘ σ)) / gauge := by
  intro x gauge
  let f : ℂ := ((j.1+2).factorial : ℂ)
  have hf : f ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [uvFieldPinAlternating, physicalT3UVPinSiteCoefficient,
    physicalT3UVFieldAlternatingImageFibre, x, Function.comp_apply]
  rw [← mul_assoc, mul_inv_cancel₀ hf, one_mul]
  rfl

/-- The order of the sums in the section test is histories first, and
then the signed exterior permutations. Interchanging these two finite
sums gives the pre-projection chart coefficient and transports the
section exit in the same gauge. -/
theorem uvFieldPinAlternating_eq_chartReadback_of_sectionSignedSum
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (D : AdaptedInfraredCutoffData)
    {H : Type*} (mask : Finset H)
    (c : (d : ℕ) → (Fin d → JetLeg) → (Fin d → Q[T]) → H → ℂ)
    (j : FiniteVolumeJetIndex Γ[T]) (sectionValue sectionExit : ℂ) :
    let x : Fin (j.1+2) → Q[T] := Fin.cons 0 j.2.2
    let gauge := ∏ i, finiteVolumeBBFLegGauge Γ[T] (G.flavorTwist D)
      (j.2.1 i.succ).1 (j.2.2 i)
    (∑ h ∈ mask, ∑ σ : Equiv.Perm (Fin (j.1+2)), (σ.sign : ℂ) *
        c (j.1+2) (j.2.1 ∘ σ) (x ∘ σ) h) = sectionValue + sectionExit →
    uvFieldPinAlternating G D (fun d α x => ∑ h ∈ mask, c d α x h) j =
      sectionValue / gauge + sectionExit / gauge := by
  intro x gauge h
  rw [uvFieldPinAlternating_eq_signedSum_div_gauge]
  simp only [Finset.mul_sum, gauge]
  rw [Finset.sum_comm, h, add_div]

private theorem uvFieldPlanarTaggedRoot_zero_congr
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (K V : ℕ → Raw) (h : K 0 = V 0) (tag : OrderedFieldRoot) :
    physicalT3NativeUVPlanarTaggedRoot g K 0 tag =
      physicalT3NativeUVPlanarTaggedRoot g V 0 tag := by
  have hc {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) :
      physicalT3NativeUVPlanarTaggedColor g d K 0 =
        physicalT3NativeUVPlanarTaggedColor g d V 0 := by
    funext n a x
    simp only [physicalT3NativeUVPlanarTaggedColor]
    apply Finset.sum_congr rfl
    intro z _
    have hz : ∀ i, (z i).val = 0 := fun i => Nat.lt_one_iff.mp (z i).isLt
    simp only [hz, h]
  rcases tag with _ | (d | ⟨r,d⟩)
  · exact h
  · exact hc d.datum
  · simp only [physicalT3NativeUVPlanarTaggedRoot, hc]

/-- Every independent planar patch has exactly the same order-zero
chart row. This includes the contracted compensator rows as well as the
carry, because each child has primitive order zero. -/
theorem physicalT3_uvPlanarTaggedImageRow_zero_eq_empty
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (patch : Finset HexVertex) (j : FiniteVolumeJetIndex Γ[T]) :
    let O := P.O i y
    let D := physicalNativeShellChart (movingNativeChart O)
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let K := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites
    uvFieldPlanarTaggedImageRow G D g (K patch) 0 j =
      uvFieldPlanarTaggedImageRow G D g (K ∅) 0 j := by
  intro O D g K
  have h : K patch 0 = K ∅ 0 := by
    simp only [K, physicalT3NativeUVPlanarCompensatedWindowRaw]
  unfold uvFieldPlanarTaggedImageRow
  refine tsum_congr fun u => ?_
  rw [uvFieldPlanarTaggedRoot_zero_congr g (K patch) (K ∅) h u.2]

/-- The actual signed derivative window contributes zero at connected
order zero for every pair of primitive windows. -/
theorem physicalT3_uvSignedDerivativeWindow_orderZero
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (r : ℝ)
    (U : Finset (UVNativeFieldEndpoint T))
    (patch : Finset HexVertex) (j : FiniteVolumeJetIndex Γ[T]) :
    let O := P.O i y
    let D := physicalNativeShellChart (movingNativeChart O)
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let K := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites
    let plane (patch : Finset HexVertex) := uvFieldPlanarTaggedImageRow G D g (K patch) 0
    physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix (P.cut i) r U 0 j -
      (plane patch j - plane ∅ j) = 0 := by
  intro O D g K plane
  exact physicalT3_uvDerivativeWindow_zero_of_emptyPlanarRow F β ξ hT G frame O ix
    (P.cut i) r U plane patch j
    (physicalT3_uvPlanarTaggedImageRow_zero_eq_empty Q P i y sites G patch j)

end TiltedIsing.Impl.RG.Packet3
