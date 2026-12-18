-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationSignedTranslation
import TiltedIsing.Impl.RG.MovingFirstIntegrationEffectiveNorm
import TiltedIsing.Impl.RG.BulkFirstStepKernelTranslation
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignTransport
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedTranslation
import Mathlib.Tactic

/-! # Resolve the signed planar outer coefficient by primitive order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge
open scoped Classical ENNReal

variable [LinearOrder FieldOccurrence]
  {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
  {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
  {C : FirstStepFamilyConstants}
  (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
  (K : FirstStepFamilyData ι C) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
  (sites : ℕ ≃ HexCoord) (y : ι)

private theorem nativeUV_outerSignedTerm_eq (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (S : Finset FieldOccurrence) :
    movingFirstStepSignedGlobalCoefficient Q L M K y 1 sites i S =
      initialEndpoint_supportSign sites S *
        firstStepFamilySourceGlobalCoefficient Q L M K y (fun _ => 1) 1 sites i S := by
  by_cases hp : FirstTreePhysicalSupport S
  · let n := firstTreeSupportWindowSize sites S
    let U := firstTreeWindowLabels sites n S
    have hU : U.image (firstTreeWindowOutput sites n) = S :=
      firstTreeWindowLabels_image sites n S (firstTreePhysicalSupport_subset_window sites S hp)
    have h := initialEndpoint_windowInteraction_coordinate sites n
      (firstStepFamilyCanonicalSourceSeriesTerm Q L M K y (fun _ => 1) 1
        (firstTreeWindowSite sites n) i) U
    rw [hU] at h
    simp only [movingFirstStepSignedGlobalCoefficient, movingFirstStepSignedWindowCoefficient,
      firstStepFamilySourceGlobalCoefficient, firstStepFamilySourceWindowCoefficient, hp, ite_true]
    exact h.trans (mul_comm _ _)
  · simp [movingFirstStepSignedGlobalCoefficient, firstStepFamilySourceGlobalCoefficient, hp]

/-- The signed ordinary outer coefficient at the original nonzero
primitive order. The empty support belongs to the vacuum. -/
@[expose] noncomputable def physicalT3NativeUVPlanarOuterCoefficient
    (S : Finset FieldOccurrence) : ℕ → ℂ
  | 0 => 0
  | k+1 => if S.Nonempty then
      ∑' i : Fin (k+1) → FirstTreeCanonicalInput,
        movingFirstStepSignedGlobalCoefficient Q L M K y 1 sites ⟨k,i⟩ S
    else 0

/-- Translation preserves each primitive order and applies the physical
exterior permutation sign on the original emitted support. -/
theorem physicalT3_nativeUVPlanarOuterCoefficient_translate
    (S : Finset FieldOccurrence) (z : HexCoord) (k : ℕ) :
    physicalT3NativeUVPlanarOuterCoefficient Q K L M sites y
      (S.image (firstBulkFieldTranslation z)) k =
    physicalT3NativeUVPlanarOuterCoefficient Q K L M sites y S k *
      initialEndpoint_transportSign (firstBulkFieldTranslation z) S := by
  cases k with
  | zero => simp [physicalT3NativeUVPlanarOuterCoefficient]
  | succ k =>
    by_cases hS : S.Nonempty
    swap
    · simp [physicalT3NativeUVPlanarOuterCoefficient, hS]
    let E : (Fin (k+1) → FirstTreeCanonicalInput) ≃ (Fin (k+1) → FirstTreeCanonicalInput) :=
      Equiv.piCongrRight fun _ => firstBulkInputTranslation z
    let R (i : Fin (k+1) → FirstTreeCanonicalInput) := movingFirstStepSignedGlobalCoefficient
      Q L M K y 1 sites ⟨k,i⟩ (S.image (firstBulkFieldTranslation z))
    have hTerm (i : Fin (k+1) → FirstTreeCanonicalInput) : R (E i) =
        movingFirstStepSignedGlobalCoefficient Q L M K y 1 sites ⟨k,i⟩ S *
          initialEndpoint_transportSign (firstBulkFieldTranslation z) S := by
      by_cases hp : FirstTreePhysicalSupport S
      swap
      · simp [R, movingFirstStepSignedGlobalCoefficient, firstBulkPhysicalSupport_translate, hp]
      unfold R
      rw [movingFirstStepSignedGlobalCoefficient_independent Q L M K y 1 sites
        (firstBulkSitesTranslation z sites), nativeUV_outerSignedTerm_eq, nativeUV_outerSignedTerm_eq,
        show (⟨k,E i⟩ : FirstTreeInputTupleIndex FirstTreeCanonicalInput) =
          firstBulkTupleTranslation z ⟨k,i⟩ from rfl,
        firstStepFamilySourceGlobalCoefficient_translate Q L L M M K y,
        initialEndpoint_supportSign_translate sites z S hp]
      ring
    simp only [physicalT3NativeUVPlanarOuterCoefficient, hS, hS.image _, ite_true]
    change (∑' i, R i) = _
    rw [← E.tsum_eq R]
    change (∑' i, R (E i)) = _
    simp only [hTerm, tsum_mul_right]

/-- The ordered tuples sum to the exact signed kernel, with the
original number of vertices recorded before any cutoff correction. -/
theorem physicalT3_nativeUVPlanarOuterCoefficient_hasSum_of_outputBounds
    (a c : {x : ℝ // 0 < x}) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q L M K y (fun _ => 1) c.val
            (firstTreeWindowSite sites n) i)
          (firstTreeWindowOutput sites n) a.val root) ≤ B)
    (S : Finset FieldOccurrence) :
    HasSum (physicalT3NativeUVPlanarOuterCoefficient Q K L M sites y S)
      (movingFirstStepSignedKernel Q K L M 1 sites y S) := by
  by_cases hS : S.Nonempty
  swap
  · have hz : physicalT3NativeUVPlanarOuterCoefficient Q K L M sites y S = fun _ => 0 := by
      funext k
      cases k <;> simp [physicalT3NativeUVPlanarOuterCoefficient, hS]
    rw [hz]
    simp [movingFirstStepSignedKernel, hS]
  let f (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
    firstStepFamilySourceGlobalCoefficient Q L M K y (fun _ => 1) 1 sites i S
  have hSummable : Summable f :=
    ((firstStepFamilySourceEffectiveKernel_bound_of_marked Q L M K y (fun _ => 1)
      sites a c B hB hbound).2.2 S hS).2
  have hLimit : initialEndpoint_supportSign sites S * (∑' i, f i) =
      movingFirstStepSignedKernel Q K L M 1 sites y S := by
    by_cases hp : FirstTreePhysicalSupport S
    · simp only [movingFirstStepSignedKernel, hS, hp, and_self, ite_true, f,
        firstStepFamilySourceGlobalCoefficient, firstStepFamilySourceWindowCoefficient]
    · simp [movingFirstStepSignedKernel, hp, f, firstStepFamilySourceGlobalCoefficient]
  let g (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
    movingFirstStepSignedGlobalCoefficient Q L M K y 1 sites i S
  have hG : HasSum g (movingFirstStepSignedKernel Q K L M 1 sites y S) := by
    rw [← hLimit]
    refine (hSummable.hasSum.mul_left _).congr_fun ?_
    intro i
    exact nativeUV_outerSignedTerm_eq Q K L M sites y i S
  have hGrouped := hG.sigma (fun j => (hG.summable.sigma_factor j).hasSum)
  apply (hasSum_nat_add_iff' 1).mp
  simpa only [physicalT3NativeUVPlanarOuterCoefficient, hS, ite_true, g,
    Finset.sum_range_one, sub_zero] using hGrouped

/-- Taking norms after grouping by primitive order costs at most the
ungrouped absolute sum on the same exterior support. -/
theorem physicalT3_nativeUVPlanarOuterCoefficient_enorm_tsum_le
    (S : Finset FieldOccurrence) :
    (∑' k, ‖physicalT3NativeUVPlanarOuterCoefficient Q K L M sites y S k‖ₑ) ≤
      ∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        ‖firstStepFamilySourceGlobalCoefficient Q L M K y (fun _ => 1) 1 sites i S‖ₑ := by
  by_cases hne : S.Nonempty
  swap
  · have hz (k : ℕ) : physicalT3NativeUVPlanarOuterCoefficient Q K L M sites y S k = 0 := by
      cases k <;> simp [physicalT3NativeUVPlanarOuterCoefficient, hne]
    simp [hz]
  have hsupp : ‖initialEndpoint_supportSign sites S‖ = 1 := by
    have hinj : Function.Injective (initialEndpoint_windowTuple sites
        (firstTreeSupportWindowSize sites S)
        (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)) :=
      (firstTreeWindowOutput_injective sites _).comp (Finset.orderEmbOfFin _ rfl).injective
    obtain ⟨σ,hσ⟩ := initialEndpoint_orderingSign_isSign _ hinj
    unfold initialEndpoint_supportSign
    rw [hσ]
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  rw [tsum_eq_zero_add' ENNReal.summable, ENNReal.tsum_sigma']
  simp only [physicalT3NativeUVPlanarOuterCoefficient, hne, ite_true, enorm_zero, zero_add]
  apply ENNReal.tsum_le_tsum
  intro k
  refine enorm_tsum_le_tsum_enorm.trans_eq ?_
  apply tsum_congr
  intro i
  rw [nativeUV_outerSignedTerm_eq, ← ofReal_norm, norm_mul, hsupp, one_mul, ofReal_norm]

/-- The existing rooted mass controls the entire ordered family
at once, including the sum over primitive orders after resolving its signs. -/
theorem physicalT3_nativeUVPlanarOuterCoefficient_mass_le_of_outputBounds
    (a c : {x : ℝ // 0 < x}) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q L M K y (fun _ => 1) c.val
            (firstTreeWindowSite sites n) i)
          (firstTreeWindowOutput sites n) a.val root) ≤ B)
    (root : FieldOccurrence) :
    (∑' S : Finset FieldOccurrence, ∑' k : ℕ, if root ∈ S then
      ENNReal.ofReal (‖physicalT3NativeUVPlanarOuterCoefficient Q K L M sites y S k‖ *
        c.val ^ S.card * Real.exp (a.val * anchoredTreeLength S)) else 0) ≤ B := by
  have hRaw := (firstStepFamilySourceEffectiveKernel_bound_of_marked Q L M K y (fun _ => 1)
    sites a c B hB hbound).1 root
  rw [ENNReal.tsum_comm] at hRaw
  refine le_trans (ENNReal.tsum_le_tsum fun S => ?_) hRaw
  by_cases hS : root ∈ S
  swap
  · simp [hS]
  let weight := c.val ^ S.card * Real.exp (a.val * anchoredTreeLength S)
  simp only [hS, ite_true, mul_assoc]
  change (∑' k, ENNReal.ofReal (‖physicalT3NativeUVPlanarOuterCoefficient Q K L M sites y S k‖ *
    weight)) ≤ ∑' i, ENNReal.ofReal
      (‖firstStepFamilySourceGlobalCoefficient Q L M K y (fun _ => 1) 1 sites i S‖ * weight)
  simp only [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ENNReal.tsum_mul_right]
  exact mul_le_mul (physicalT3_nativeUVPlanarOuterCoefficient_enorm_tsum_le Q K L M sites y S)
    le_rfl bot_le bot_le

end TiltedIsing.Impl.RG.Packet3
