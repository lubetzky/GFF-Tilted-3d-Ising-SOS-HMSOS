-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldZeroOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialHistoryMask
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedImages

/-! # Exhaust the compensator against pinned planar Fourier waves -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Weak51
open scoped Classical Topology

/-- Absolute summability and spatial exhaustion hold jointly over the
nonroot lattice positions and the signed root addresses. The modulus-one
test sits inside the sum. The root leg remains fixed throughout. -/
theorem physicalT3_uvPlanarPureCompensator_pinnedFourier_tendsto_of_childMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (E J : Raw)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hMass : Summable (fun u : (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g (fun _ => E) Fin.elim0 κ ρ s u.1 u.2))
    (hJ : ∀ n a x, ‖J n a x‖ ≤ ‖E n a x‖)
    (hHist : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (α : Fin d.external → JetLeg) (y : Fin d.external → Pt)
      (σ : Equiv.Perm (Fin d.external)), Summable (fun i =>
        ‖correctionRetainedHistoryRow d.family g.value
          (sourceRGRawMaskedInput d.family d.mask (fun _ => E)) (α ∘ σ) (y ∘ σ) i‖))
    (n : ℕ) (a : Fin (n+2) → JetLeg) (ψ : (Fin (n+1) → Pt) → ℂ)
    (hψ : ∀ x, ‖ψ x‖ = 1) :
    let S (V : Finset Pt) := vacuumPlanarSpatialRestrict V (fun _ => J) []
    let f (K : Raw) (u : (Fin (n+1) → Pt) × OrderedFieldRoot) :=
      ψ u.1 * physicalT3NativeUVPlanarTaggedRoot g (fun _ => K) 0 u.2 (n+2)
        a (Fin.cons 0 u.1)
    (∀ V, Summable (fun u => ‖f (S V) u‖)) ∧ Summable (fun u => ‖f J u‖) ∧
      Tendsto (fun V => ∑' u, f (S V) u) atTop (𝓝 (∑' u, f J u)) := by
  intro S f
  let env (u : (Fin (n+1) → Pt) × OrderedFieldRoot) :=
    vacuumPlanarCorrectionRootEnvelope g (fun _ => E) [] (n+2) a (Fin.cons 0 u.1) u.2
  have hEnv : Summable env :=
    physicalT3_nativeUVPlanarPinnedRoots_summable_of_sectorMass g (fun _ => E) hκ hρ hs hMass n a
  have hChild (V : Finset Pt) (m : ℕ) (α : Fin m → JetLeg) (x : Fin m → Pt) :
      ‖S V m α x‖ ≤ ‖E m α x‖ := by
    by_cases h : ∀ j, x j ∈ V
    · simpa only [S, vacuumPlanarSpatialRestrict, ite_eq_left h] using hJ m α x
    · simp only [S, vacuumPlanarSpatialRestrict, ite_eq_right h, norm_zero, norm_nonneg]
  have hPoint (m : ℕ) (α : Fin m → JetLeg) (x : Fin m → Pt) :
      Tendsto (fun V => S V m α x) atTop (𝓝 (J m α x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (Finset.univ.image x)] with V hV
    have h : ∀ j, x j ∈ V := fun j => hV (Finset.mem_image_of_mem x (Finset.mem_univ j))
    exact (ite_eq_left h).symm
  have hColor {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (x : Fin (n+2) → Pt) :=
    nativeUVPlanarTaggedColor_limit g d (fun V _ => S V) (fun _ => J) E 0
      (fun _ => hPoint)
      (fun V m α y => by
        change (∑ _ : Fin 1, ‖S V m α y‖) ≤ ‖E m α y‖
        rw [Fin.sum_univ_one]
        exact hChild V m α y)
      (fun _ m α y _ => hJ m α y) (n+2) a x (hHist r d)
  have hLim (u : (Fin (n+1) → Pt) × OrderedFieldRoot) :
      Tendsto (fun V => f (S V) u) atTop (𝓝 (f J u)) := by
    apply Tendsto.const_mul
    rcases u with ⟨x, _ | (d | ⟨r,d⟩)⟩
    · exact hPoint _ a (Fin.cons 0 x)
    · exact (hColor d.datum (Fin.cons 0 x)).2
    · exact (hColor d (Fin.cons 0 x)).2.const_mul _
  have hDom (V : Finset Pt) (u : (Fin (n+1) → Pt) × OrderedFieldRoot) :
      ‖f (S V) u‖ ≤ env u := by
    simp only [f, norm_mul, hψ, one_mul]
    rcases u with ⟨x, _ | (d | ⟨r,d⟩)⟩
    · exact hChild V _ a (Fin.cons 0 x)
    · simp only [env, physicalT3NativeUVPlanarTaggedRoot, vacuumPlanarCorrectionRootEnvelope,
        nativeUVPlanar_emptyAllocated_envelope, Nat.zero_add, Nat.factorial_one, Nat.cast_one,
        inv_one, norm_one, one_mul]
      exact (hColor d.datum (Fin.cons 0 x)).1 V
    · simp only [env, physicalT3NativeUVPlanarTaggedRoot, vacuumPlanarCorrectionRootEnvelope,
        nativeUVPlanar_emptyAllocated_envelope, norm_mul]
      exact mul_le_mul_of_nonneg_left ((hColor d (Fin.cons 0 x)).1 V) (norm_nonneg _)
  exact ⟨fun V => hEnv.of_nonneg_of_le (fun _ => norm_nonneg _) (hDom V),
    hEnv.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u =>
      le_of_tendsto (hLim u).norm (Eventually.of_forall fun V => hDom V u)),
    tendsto_tsum_of_dominated_convergence hEnv hLim (Eventually.of_forall hDom)⟩

end TiltedIsing.Impl.RG.Packet3
