-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOuterOrders
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOuterOrders
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Exhaust the full planar patch mask at fixed primitive order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge
open scoped Classical ENNReal Topology

variable [LinearOrder FieldOccurrence]
  {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
  {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
  {C : FirstStepFamilyConstants}
  (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
  (K : FirstStepFamilyData ι C) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
  (sites : ℕ ≃ HexCoord) (y : ι)

/-- The original ordinary coefficient with each complete input patch
restricted to the finite planar window. The primitive order is retained. -/
@[expose] noncomputable def physicalT3NativeUVPlanarOuterWindow
    (S : Finset FieldOccurrence) (window : Finset HexVertex) : ℕ → ℂ
  | 0 => 0
  | k+1 => if S.Nonempty then
      ∑' i : Fin (k+1) → FirstTreeCanonicalInput,
        if ∀ v, firstTreePatchSupport (firstTreeCanonicalInputData L M (i v)).2.2 ⊆ window then
          movingFirstStepSignedGlobalCoefficient Q L M K y 1 sites ⟨k,i⟩ S
        else 0
    else 0

/-- The full patch mask saturates on every original tuple at the fixed
primitive order. The rooted envelope permits taking its limit
through the sum with the exterior sign intact. -/
theorem physicalT3_nativeUVPlanarOuterWindow_tendsto_of_outputBounds
    (a c : {x : ℝ // 0 < x}) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q L M K y (fun _ => 1) c.val
            (firstTreeWindowSite sites n) i)
          (firstTreeWindowOutput sites n) a.val root) ≤ B)
    (S : Finset FieldOccurrence) (k : ℕ) :
    Tendsto (fun window => physicalT3NativeUVPlanarOuterWindow Q K L M sites y S window k)
      atTop (𝓝 (physicalT3NativeUVPlanarOuterCoefficient Q K L M sites y S k)) := by
  cases k with
  | zero => exact tendsto_const_nhds
  | succ k =>
    by_cases hS : S.Nonempty
    swap
    · simp only [physicalT3NativeUVPlanarOuterWindow, physicalT3NativeUVPlanarOuterCoefficient,
        ite_eq_right hS]
      exact tendsto_const_nhds
    let f (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      firstStepFamilySourceGlobalCoefficient Q L M K y (fun _ => 1) 1 sites i S
    let row (i : Fin (k+1) → FirstTreeCanonicalInput) :=
      movingFirstStepSignedGlobalCoefficient Q L M K y 1 sites ⟨k,i⟩ S
    have hAbs : Summable (fun i => ‖row i‖) := by
      have hf : Summable (fun i => ‖f i‖) :=
        ((firstStepFamilySourceEffectiveKernel_bound_of_marked Q L M K y (fun _ => 1)
          sites a c B hB hbound).2.2 S hS).1
      simpa only [row, nativeUV_outerSignedTerm_eq, norm_mul] using
        (hf.sigma_factor k).mul_left ‖initialEndpoint_supportSign sites S‖
    let masked (window : Finset HexVertex) (i : Fin (k+1) → FirstTreeCanonicalInput) :=
      if ∀ v, firstTreePatchSupport (firstTreeCanonicalInputData L M (i v)).2.2 ⊆ window then row i else 0
    have hrow i : Tendsto (fun window => masked window i) atTop (𝓝 (row i)) := by
      let V := Finset.univ.biUnion (fun v => firstTreePatchSupport
        (firstTreeCanonicalInputData L M (i v)).2.2)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop V] with window hwindow
      exact (ite_eq_left (show ∀ v, firstTreePatchSupport
        (firstTreeCanonicalInputData L M (i v)).2.2 ⊆ window from
          fun v x hx => hwindow (Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,hx⟩))).symm
    have hnorm : ∀ᶠ window in atTop, ∀ i, ‖masked window i‖ ≤ ‖row i‖ :=
      Eventually.of_forall (fun window i => by unfold masked; split <;> simp)
    simpa only [physicalT3NativeUVPlanarOuterWindow, physicalT3NativeUVPlanarOuterCoefficient,
      ite_eq_left hS] using tendsto_tsum_of_dominated_convergence hAbs hrow hnorm

end TiltedIsing.Impl.RG.Packet3
