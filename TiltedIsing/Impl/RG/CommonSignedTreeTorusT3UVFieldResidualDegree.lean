-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualSectionFourierLimit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualFlavorSupport

/-! # Exterior degree of the compensated primitive-zero field -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Classical Matrix Topology

/-- After summing the original histories on the pinned Fourier test, the
primitive-zero compensator has zero readout in every exterior degree
above two. This holds before the active-mode projection. -/
theorem physicalT3_uvPlanarResidual_pinnedFourier_eq_zero_of_degree_gt_two
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord) (window : Finset HexVertex)
    {M : ℝ} (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast i) y) (P.O i y) M)
    (m : Finset Pt → ℕ) (ix : (V : Finset Pt) → Fin (m V) ≃ JetLeg × V)
    (n : ℕ) (a : Fin (n+2) → JetLeg) (ψ : (Fin (n+1) → Pt) → ℂ)
    (hψ : ∀ x, ‖ψ x‖ = 1) (E : Raw)
    {κ ρ σ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hσ : 0 < σ) :
    let O := P.O i y
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let K := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites window
    (∀ d α x, ‖K 0 d α x‖ ≤ ‖E d α x‖) →
    Summable (fun u : (Σ d, CorrectionPositiveWord d 0) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g (fun _ => E) Fin.elim0 κ ρ σ u.1 u.2) →
    (∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (α : Fin d.external → JetLeg) (x : Fin d.external → Pt)
      (π : Equiv.Perm (Fin d.external)), Summable (fun t =>
        ‖correctionRetainedHistoryRow d.family g.value
          (sourceRGRawMaskedInput d.family d.mask (fun _ => E)) (α ∘ π) (x ∘ π) t‖)) →
    0 < n →
    (∑' u : (Fin (n+1) → Pt) × OrderedFieldRoot,
      ψ u.1 * physicalT3NativeUVPlanarTaggedRoot g K 0 u.2 (n+2) a (Fin.cons 0 u.1)) = 0 := by
  intro O g K hE hMass hHist hn
  have h := physicalT3_uvPlanarResidualSection_pinnedFourier_tendsto_of_memberReserves
    Q P i y sites window hM m ix n a ψ hψ E hκ hρ hσ hE hMass hHist
  dsimp only at h
  apply tendsto_nhds_unique h
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun V => ?_)
  simp only [uvFieldResidualSectionPinnedFourierTest]
  split_ifs
  · simp only [uvFieldResidualSection_test_bilinearForm_otherDegree (ix V) _
      (show n+2 ≠ 2 by omega), mul_zero, Finset.sum_const_zero]
  · rfl

/-- In a black-first quadratic test, the pinned planar residual has
no cross-flavour term and the first leg carries only the zero jet. -/
theorem physicalT3_uvPlanarResidual_pinnedFourier_eq_zero_of_flavor_ne_or_blackJet_ne_zero
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support bound : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s bound) (i : W.weights)
    (y : DressedSourceParameter s.val bound) (sites : ℕ ≃ HexCoord) (window : Finset HexVertex)
    {M : ℝ} (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast i) y) (P.O i y) M)
    (m : Finset Pt → ℕ) (ix : (V : Finset Pt) → Fin (m V) ≃ JetLeg × V)
    (b w : Fin 2) (e d : JetMultiIndex) (ψ : (Fin 1 → Pt) → ℂ)
    (hBad : b ≠ w ∨ e ≠ JetMultiIndex.zero)
    (hψ : ∀ x, ‖ψ x‖ = 1) (E : Raw)
    {κ ρ σ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hσ : 0 < σ) :
    let O := P.O i y
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let K := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites window
    let a : Fin 2 → JetLeg := ![(jetBlackLabel b,e),(jetWhiteLabel w,d)]
    (∀ d α x, ‖K 0 d α x‖ ≤ ‖E d α x‖) →
    Summable (fun u : (Σ d, CorrectionPositiveWord d 0) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g (fun _ => E) Fin.elim0 κ ρ σ u.1 u.2) →
    (∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (α : Fin d.external → JetLeg) (x : Fin d.external → Pt)
      (π : Equiv.Perm (Fin d.external)), Summable (fun t =>
        ‖correctionRetainedHistoryRow d.family g.value
          (sourceRGRawMaskedInput d.family d.mask (fun _ => E)) (α ∘ π) (x ∘ π) t‖)) →
    (∑' u : (Fin 1 → Pt) × OrderedFieldRoot,
      ψ u.1 * physicalT3NativeUVPlanarTaggedRoot g K 0 u.2 2 a (Fin.cons 0 u.1)) = 0 := by
  intro O g K a hE hMass hHist
  have h := physicalT3_uvPlanarResidualSection_pinnedFourier_tendsto_of_memberReserves
    Q P i y sites window hM m ix 0 a ψ hψ E hκ hρ hσ hE hMass hHist
  dsimp only at h
  apply tendsto_nhds_unique h
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun V => ?_)
  simp only [uvFieldResidualSectionPinnedFourierTest]
  by_cases hp : (0 : Pt) ∈ V
  · rw [dite_eq_left hp]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    have hw : (fun l => (a l, @Fin.cons 1 (fun _ => ↥V) ⟨0,hp⟩ x l)) =
        ![((jetBlackLabel b,e), (⟨0,hp⟩ : V)), ((jetWhiteLabel w,d), x 0)] := by
      funext l
      fin_cases l <;> rfl
    rw [hw, uvFieldResidualSection_test_bilinearForm_black_white _ _ _
      (by simp [jetBlackLabel]) (by simp [jetWhiteLabel])]
    have hZero := physicalT3_uvResidualSection_entry_zero_of_flavor_ne_or_blackJet_ne_zero
      (sourceFastSetup (P.fast i) y) O hM V (ix V) ⟨0,hp⟩ (x 0) b w e d hBad
    dsimp only at hZero
    unfold vacuumPlanarSpatial_sectionCutoffMatrix at hZero
    rw [vacuumPlanarSpatial_sectionDiagonal_zero] at hZero
    rw [hZero, mul_zero]
  · rw [dite_eq_right hp]

end TiltedIsing.Impl.RG.Packet3
