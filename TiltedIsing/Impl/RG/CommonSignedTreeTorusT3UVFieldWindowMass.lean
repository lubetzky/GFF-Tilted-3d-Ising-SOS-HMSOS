-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPinnedExhaustion
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVChartMass

/-! # Pre-projection mass and the receiving columns of the native UV window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer Weak51
open scoped Classical Topology

/-- The native site window uses the zero-jet representation. On every
other receiving column its subtraction from a planar row is exactly the
negative of the planar coefficient, at every finite window. -/
theorem physicalT3_uvPinnedNativeFieldWindow_eq_zero_of_nonzeroJet
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    (o : (HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)) → HexCoord)
    (U : Finset (torusFirstStepModePeriodLattice T)) (k : ℕ)
    (j : FiniteVolumeJetIndex (torusFirstStepModePeriodLattice T))
    (hj : (fun h => (j.2.1 h).2) ≠ fun _ => JetMultiIndex.zero) :
    physicalT3UVPinnedNativeFieldWindow F β ξ hT G S O cut r o U k j = 0 := by
  cases k with
  | zero => simp only [physicalT3UVPinnedNativeFieldWindow, Pi.zero_apply]
  | succ k =>
    simp only [physicalT3UVPinnedNativeFieldWindow, physicalT3UVPinSiteCoefficient,
      physicalT3UVFieldZeroJetFibre, ite_eq_right hj, mul_zero, zero_div]

/-- A bound for every finite subsum of the exhausted signed rows, with a
strict reserve in the constant, gives the eventual finite-window bound.
The limit and the finite window use the same signed rows and weights. -/
theorem physicalT3_uvReceivingWindow_chartMass_le_of_limitMass
    {L : Type*} {l : Filter L} (Γ : AddSubgroup (ℤ × ℤ))
    (κ ρ s : ℝ) {C B : ℝ} (hCB : C < B)
    (window : L → ℕ → FiniteVolumeJetIndex Γ → ℂ)
    (row : ℕ → FiniteVolumeJetIndex Γ → ℂ)
    (hLimit : ∀ k i, Tendsto (fun t => window t k i) l (𝓝 (row k i)))
    (hMass : ∀ I : Finset (ℕ × FiniteVolumeJetIndex Γ),
      ∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ s p.2 * ‖row p.1 p.2‖ ≤ C) :
    ∀ I : Finset (ℕ × FiniteVolumeJetIndex Γ), ∀ᶠ t in l,
      ∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ s p.2 * ‖window t p.1 p.2‖ ≤ B := by
  intro I
  have h : Tendsto
      (fun t => ∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ s p.2 * ‖window t p.1 p.2‖)
      l (𝓝 (∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ s p.2 * ‖row p.1 p.2‖)) :=
    tendsto_finsetSum I fun p _ => tendsto_const_nhds.mul (hLimit p.1 p.2).norm
  exact (h.eventually (gt_mem_nhds ((hMass I).trans_lt hCB))).mono fun _ ht => ht.le

/-- At a positive-derivative address a native site window can meet the
signed finite-subsum bound only if the independent planar limit already
obeys the same singleton bound. This test is before any polynomial readout. -/
theorem physicalT3_uvPlanarJetColumn_le_of_pinnedWindowMass
    {L : Type*} {l : Filter L} [l.NeBot]
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    (o : (HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)) → HexCoord)
    (U : L → Finset (torusFirstStepModePeriodLattice T))
    (k : ℕ) (j : FiniteVolumeJetIndex (torusFirstStepModePeriodLattice T))
    (hj : (fun h => (j.2.1 h).2) ≠ fun _ => JetMultiIndex.zero)
    (plane : L → ℂ) (z : ℂ) (hPlane : Tendsto plane l (𝓝 z))
    {w B : ℝ} (hMass : ∀ᶠ t in l,
      w * ‖physicalT3UVPinnedNativeFieldWindow F β ξ hT G S O cut r o (U t) k j - plane t‖ ≤ B) :
    w * ‖z‖ ≤ B := by
  have h : ∀ᶠ t in l, w * ‖plane t‖ ≤ B := by
    simpa only [physicalT3_uvPinnedNativeFieldWindow_eq_zero_of_nonzeroJet
      F β ξ hT G S O cut r o _ k j hj, zero_sub, norm_neg] using hMass
  exact le_of_tendsto (tendsto_const_nhds.mul hPlane.norm) h

end TiltedIsing.Impl.RG.Packet3
