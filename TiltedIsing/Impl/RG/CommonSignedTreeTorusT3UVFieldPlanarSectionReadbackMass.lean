-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionImages
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionMass

/-! # Section readback using the original planar history budget -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

/-- Read each surviving receiving image using its ordered root identity.
The original child envelope supplies the two summability obligations of
the finite-section readback. -/
theorem uvFieldPlanarTaggedImageRow_section_eq_sum_of_childMass_and_rootReadback
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (D : AdaptedInfraredCutoffData)
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (K : ℕ → Raw) (k : ℕ) (V : Finset Pt)
    (E : Raw) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hMass : Summable (fun u : (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g (fun _ => E) Fin.elim0 κ ρ s u.1 u.2))
    (hK : ∀ l α y, ∑ m : Fin (k+1), ‖K m.val l α y‖ ≤ ‖E l α y‖)
    (hHistory : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (α : Fin d.external → JetLeg) (y : Fin d.external → Pt)
      (σ : Equiv.Perm (Fin d.external)), Summable (fun i =>
        ‖correctionRetainedHistoryRow d.family g.value
          (sourceRGRawMaskedInput d.family d.mask (fun _ => E)) (α ∘ σ) (y ∘ σ) i‖))
    (j : FiniteVolumeJetIndex (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let lift (u : Fin (j.1+1) → Γ) := finiteVolumeRelativeImageEquiv Γ _ (j.2.2,u)
    let y u : Fin (j.1+2) → Pt := Fin.cons 0 (lift u)
    let phase (u : Fin (j.1+1) → Γ) := ∏ i,
      finiteVolumeBBFGridRowPhase Γ (G.flavorTwist D) (j.2.1 i.succ).1 (u i)
    let U (m : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K m) []
    let row u h := physicalT3NativeUVPlanarTaggedRoot g U k h (j.1+2) j.2.1 (y u)
    let Image := {u // ∀ i, y u i ∈ V}
    let : Finite Image := uvFieldPlanarSectionImages_finite Γ j.2.2 V
    let : Fintype Image := Fintype.ofFinite Image
    ∀ (read : Image → ℂ),
      (∀ u : Image, Summable (row u.val) → (∑' h, row u.val h) = read u) →
      uvFieldPlanarTaggedImageRow G D g U k j = ∑ u : Image, phase u.val * read u := by
  intro Γ lift y phase U row Image hFinite hFintype read hRead
  let τ (i : Fin (j.1+1)) := finiteVolumeBBFGridRowPhase Γ (G.flavorTwist D) (j.2.1 i.succ).1
  have hτ (i : Fin (j.1+1)) (u : Γ) : ‖τ i u‖ = 1 :=
    finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p
      (torusFirstStepOrientationCharacter G.twist)⁻¹
      (fun γ => by simp [torusFirstStepOrientationCharacter_norm]) (j.2.1 i.succ).1 u
  have hU (l : ℕ) (α : Fin l → JetLeg) (z : Fin l → Pt) :
      ∑ m : Fin (k+1), ‖U m.val l α z‖ ≤ ‖E l α z‖ := by
    by_cases h : ∀ i, z i ∈ V
    · simpa only [U, vacuumPlanarSpatialRestrict, ite_eq_left h] using hK l α z
    · simp only [U, vacuumPlanarSpatialRestrict, ite_eq_right h, norm_zero,
        Finset.sum_const_zero, norm_nonneg]
  have hNorm : Summable (fun u : (Fin (j.1+1) → Γ) × OrderedFieldRoot =>
      ‖phase u.1 * row u.1 u.2‖) :=
    uvFieldPlanarTaggedImageRows_norm_summable_of_childMass
      g E hκ hρ hs hMass Γ j.1 j.2.1 τ hτ j.2.2 k U hU hHistory
  refine uvFieldPlanarTaggedImageRow_section_eq_sum_of_rootReadback G D g K k V j read
    hNorm.of_norm fun u => hRead u ?_
  have hPhase : ‖phase u.val‖ = 1 := by
    change ‖∏ i, τ i (u.val i)‖ = 1
    simp only [norm_prod, hτ, Finset.prod_const_one]
  apply Summable.of_norm
  simpa only [norm_mul, hPhase, one_mul] using hNorm.prod_factor u.val

end TiltedIsing.Impl.RG.Packet3
