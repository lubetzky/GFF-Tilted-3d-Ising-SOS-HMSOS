-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarOrderedWord
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialHistoryMask

/-! # Remove the finite plane section on the signed receiving window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer Weak51
open scoped Classical Topology

/-- The signed section omission goes to zero in each pinned coordinate.
The primitive window and the section may grow together on the original
filter. The section restricts all child slots, including contracted ones,
before summing the original roots and the outgoing period images. -/
theorem uvFieldPlanarTaggedImageRow_sectionDefect_tendsto_zero_of_childMass
    {I : Type*} {l : Filter I} [l.NeBot] {p : Fin 2 → ℝ × ℝ}
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (D : AdaptedInfraredCutoffData)
    (g : JetKernelOneStepPairingData p) (E : Raw) {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hMass : Summable (fun u : (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g (fun _ => E) Fin.elim0 κ ρ s u.1 u.2))
    (k : ℕ) (K : I → ℕ → Raw) (V : ℕ → Raw) (sectionSites : I → Finset Pt)
    (hSection : ∀ U : Finset Pt, ∀ᶠ t in l, U ⊆ sectionSites t)
    (hLimit : ∀ j d a x, Tendsto (fun t => K t j d a x) l (𝓝 (V j d a x)))
    (hBound : ∀ t d a x, ∑ j : Fin (k+1), ‖K t j.val d a x‖ ≤ ‖E d a x‖)
    (hHistory : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (α : Fin d.external → JetLeg) (y : Fin d.external → Pt)
      (σ : Equiv.Perm (Fin d.external)), Summable (fun i =>
        ‖correctionRetainedHistoryRow d.family g.value
          (sourceRGRawMaskedInput d.family d.mask (fun _ => E)) (α ∘ σ) (y ∘ σ) i‖))
    (j : FiniteVolumeJetIndex (torusFirstStepModePeriodLattice T)) :
    let Ksec (t : I) (m : ℕ) := vacuumPlanarSpatialRestrict (sectionSites t) (fun _ => K t m) []
    Tendsto (fun t => uvFieldPlanarTaggedImageRow G D g (K t) k j -
      uvFieldPlanarTaggedImageRow G D g (Ksec t) k j) l (𝓝 0) := by
  intro Ksec
  let Γ := torusFirstStepModePeriodLattice T
  let τ (i : Fin (j.1+1)) := finiteVolumeBBFGridRowPhase Γ (G.flavorTwist D) (j.2.1 i.succ).1
  have hτ (i : Fin (j.1+1)) (u : Γ) : ‖τ i u‖ = 1 :=
    finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p
      (torusFirstStepOrientationCharacter G.twist)⁻¹
      (fun γ => by simp [torusFirstStepOrientationCharacter_norm]) (j.2.1 i.succ).1 u
  have hSecLimit (m d : ℕ) (a : Fin d → JetLeg) (x : Fin d → Pt) :
      Tendsto (fun t => Ksec t m d a x) l (𝓝 (V m d a x)) := by
    apply (hLimit m d a x).congr'
    filter_upwards [hSection (Finset.univ.image x)] with t ht
    have hMem (i : Fin d) : x i ∈ sectionSites t := ht (Finset.mem_image_of_mem x (Finset.mem_univ i))
    simp only [Ksec, vacuumPlanarSpatialRestrict, ite_eq_left hMem]
  have hSecBound (t : I) (d : ℕ) (a : Fin d → JetLeg) (x : Fin d → Pt) :
      ∑ m : Fin (k+1), ‖Ksec t m.val d a x‖ ≤ ‖E d a x‖ := by
    by_cases hMem : ∀ i, x i ∈ sectionSites t
    · simpa only [Ksec, vacuumPlanarSpatialRestrict, ite_eq_left hMem] using hBound t d a x
    · simp only [Ksec, vacuumPlanarSpatialRestrict, ite_eq_right hMem, norm_zero,
        Finset.sum_const_zero, norm_nonneg]
  have hFull := physicalT3_nativeUVPlanarTaggedRootImages_tendsto_of_childMass
    g E hκ hρ hs hMass Γ j.1 j.2.1 τ hτ j.2.2 k K V hLimit hBound hHistory
  have hSec := physicalT3_nativeUVPlanarTaggedRootImages_tendsto_of_childMass
    g E hκ hρ hs hMass Γ j.1 j.2.1 τ hτ j.2.2 k Ksec V hSecLimit hSecBound hHistory
  have hDifference := hFull.sub hSec
  rwa [sub_self] at hDifference

end TiltedIsing.Impl.RG.Packet3
