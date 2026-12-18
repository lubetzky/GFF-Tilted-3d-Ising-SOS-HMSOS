-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualSectionFourier
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualFourierExhaustion

/-! # Pinned planar Fourier limits of the section resolvent -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Classical Matrix Topology

/-- The finite-section resolvent, tested with the first leg fixed, has
the unperiodized tagged-root series as its limit under the ordinary
child reserve. No section size factor enters this limit. -/
theorem physicalT3_uvPlanarResidualSection_pinnedFourier_tendsto_of_memberReserves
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
    let C (V : Finset Pt) : Matrix (Fin (m V)) (Fin (m V)) ℂ := fun i j =>
      g.value (((ix V) i).1, ((ix V) i).2.val) (((ix V) j).1, ((ix V) j).2.val)
    let J (V : Finset Pt) := vacuumPlanarSpatial_windowCompensator (sourceFastSetup (P.fast i) y) V (ix V)
    let R (V : Finset Pt) := J V - J V * (C V * (1 + (J V).transpose * C V)⁻¹).transpose * J V
    let result (V : Finset Pt) := uvFieldResidualSectionPinnedFourierTest (ix V) (R V) a ψ
    (∀ d α x, ‖K 0 d α x‖ ≤ ‖E d α x‖) →
    Summable (fun u : (Σ d, CorrectionPositiveWord d 0) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g (fun _ => E) Fin.elim0 κ ρ σ u.1 u.2) →
    (∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (α : Fin d.external → JetLeg) (x : Fin d.external → Pt)
      (π : Equiv.Perm (Fin d.external)), Summable (fun t =>
        ‖correctionRetainedHistoryRow d.family g.value
          (sourceRGRawMaskedInput d.family d.mask (fun _ => E)) (α ∘ π) (x ∘ π) t‖)) →
    Tendsto result atTop (𝓝 (∑' u : (Fin (n+1) → Pt) × OrderedFieldRoot,
      ψ u.1 * physicalT3NativeUVPlanarTaggedRoot g K 0 u.2 (n+2) a (Fin.cons 0 u.1))) := by
  intro O g K C J R result hE hMass hHist
  let S (V : Finset Pt) (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K j) []
  let A := (Fin (n+1) → Pt) × OrderedFieldRoot
  let term (U : ℕ → Raw) (u : A) :=
    ψ u.1 * physicalT3NativeUVPlanarTaggedRoot g U 0 u.2 (n+2) a (Fin.cons 0 u.1)
  obtain ⟨hs, _, hlim⟩ := physicalT3_uvPlanarPureCompensator_pinnedFourier_tendsto_of_childMass
    g E (K 0) hκ hρ hσ hMass hE hHist n a ψ hψ
  have hEq {U B : ℕ → Raw} (h : U 0 = B 0) (u : A) : term U u = term B u := by
    unfold term
    rw [physicalT3_uvPlanarTaggedRoot_zero_congr g h u.2]
  have hAt (V : Finset Pt) :
      (∑' u, term (fun _ => S V 0) u) = result V := by
    have hSame (u : A) : term (fun _ => S V 0) u = term (S V) u :=
      hEq (U := fun _ => S V 0) (B := S V) rfl u
    have hSumm : Summable (term (S V)) := (hs V).of_norm.congr hSame
    have hRootSum : (∑' u, term (fun _ => S V 0) u) = ∑' u, term (S V) u :=
      tsum_congr hSame
    rw [hRootSum]
    have hRead := physicalT3_uvPlanarTaggedResidualSection_pinnedFourier_eq_resolventSum
      Q P i y sites window V (ix V) hM n a ψ hψ hSumm
    exact hRead
  have hAll : (∑' u, term (fun _ => K 0) u) = ∑' u, term K u :=
    tsum_congr (hEq (U := fun _ => K 0) (B := K) rfl)
  rw [← hAll]
  exact hlim.congr' (Eventually.of_forall hAt)

end TiltedIsing.Impl.RG.Packet3
