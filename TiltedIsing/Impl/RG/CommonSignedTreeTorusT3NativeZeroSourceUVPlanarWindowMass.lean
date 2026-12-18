-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarCorrectionWindows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOuterOrders
import TiltedIsing.Impl.RG.MovingFirstIntegrationEffectiveNorm

/-! # Joint primitive-order mass of the original planar patch windows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Weak51
open scoped Classical ENNReal Topology

local instance nativeUVPlanarWindowMassOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
  {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
  (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
  {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
  {s : {x : ℝ // 0 < x}} {b : ℝ}
  (P : VacuumPacketOneMember W support s b) (i : W.weights)
  (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)

private theorem nativeUVPlanar_windowCoefficient_enorm_tsum_le
    (window : Finset HexVertex) (S : Finset FieldOccurrence) :
    (∑' k, ‖physicalT3NativeUVPlanarOuterWindow Q (P.K i) P.packingSize (P.packing i)
      sites y S window k‖ₑ) ≤
      ∑' u : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        ‖firstStepFamilySourceGlobalCoefficient Q P.packingSize (P.packing i) (P.K i)
          y (fun _ => 1) 1 sites u S‖ₑ := by
  by_cases hS : S.Nonempty
  swap
  · have hz (k : ℕ) : physicalT3NativeUVPlanarOuterWindow Q (P.K i) P.packingSize
        (P.packing i) sites y S window k = 0 := by
      cases k <;> simp [physicalT3NativeUVPlanarOuterWindow, hS]
    simp [hz]
  have hinj : Function.Injective (initialEndpoint_windowTuple sites
      (firstTreeSupportWindowSize sites S)
      (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)) :=
    (firstTreeWindowOutput_injective sites _).comp (Finset.orderEmbOfFin _ rfl).injective
  obtain ⟨σ,hσ⟩ := initialEndpoint_orderingSign_isSign _ hinj
  have hSign : ‖initialEndpoint_supportSign sites S‖ = 1 := by
    unfold initialEndpoint_supportSign
    rw [hσ]
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  rw [tsum_eq_zero_add' ENNReal.summable, ENNReal.tsum_sigma']
  simp only [physicalT3NativeUVPlanarOuterWindow, hS, ite_true, enorm_zero, zero_add]
  refine ENNReal.tsum_le_tsum (fun k => enorm_tsum_le_tsum_enorm.trans ?_)
  apply ENNReal.tsum_le_tsum
  intro u
  split_ifs
  · rw [nativeUV_outerSignedTerm_eq, ← ofReal_norm, norm_mul, hSign, one_mul, ofReal_norm]
  · rw [enorm_zero]
    exact bot_le

/-- All compensated window children share one bound after summation
over primitive order. The fixed chart compensator is charged once.
The positive orders keep the original complete-input patch mask. -/
theorem physicalT3_nativeUVPlanarCompensatedWindow_jointMass_le_of_outerEnvelope
    (a c : {x : ℝ // 0 < x}) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q P.packingSize (P.packing i) (P.K i) y
            (fun _ => 1) c.val (firstTreeWindowSite sites n) t)
          (firstTreeWindowOutput sites n) a.val root) ≤ B)
    (E : JetKernel (P.O i y).shell.p)
    (hEnv : ∀ n (γ : Fin n → JetLeg) (z : Fin n → Pt),
      ‖E.value n γ z‖ =
        ‖coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
          (vacuumPlanarOuterOrdinaryEnvelope Q (P.K i) P.packingSize (P.packing i) sites y)
          (P.O i y).shell.p) n γ z‖)
    (window : Finset HexVertex) (n : ℕ) (γ : Fin n → JetLeg) (z : Fin n → Pt) :
    let J := JetKernel.localize (P.O i y).shell.p (P.O i y).shell.dStar.val
      (coefficientRgCompensatingJet y.val)
    (∑' k, ‖physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites window k n γ z‖ₑ) ≤
      ‖(vacuumPlanarCompensatedEnvelope E J).value n γ z‖ₑ := by
  intro J
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [physicalT3NativeUVPlanarCompensatedWindowRaw]
  simp only [← ofReal_norm]
  rw [vacuumPlanarCompensatedEnvelope_norm,
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), add_comm]
  apply add_le_add_left
  rw [hEnv n γ z]
  simp only [ofReal_norm]
  simp only [physicalT3NativeUVPlanarOuterWindowRaw, coefficientRgZeroJetRaw]
  split_ifs
  · simp only [coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport,
      ← ofReal_norm, norm_mul]
    simp_rw [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.ofReal_mul (norm_nonneg _)]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    refine mul_le_mul ?_ le_rfl bot_le bot_le
    refine mul_le_mul le_rfl ?_ bot_le bot_le
    generalize (Finset.univ.image (initialEndpoint_originalTuple
      (fun j => (γ j).1) (fun j => -z j))) = S
    by_cases hS : S.Nonempty
    · have hf := ((firstStepFamilySourceEffectiveKernel_bound_of_marked Q P.packingSize
        (P.packing i) (P.K i) y (fun _ => 1) sites a c B hB hbound).2.2 S hS).1
      simp only [vacuumPlanarOuterOrdinaryEnvelope, hS, ite_true, Complex.norm_real,
        Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hf]
      simp only [ofReal_norm]
      have h := nativeUVPlanar_windowCoefficient_enorm_tsum_le Q P i y sites window S
      rw [tsum_eq_zero_add' ENNReal.summable] at h
      have hzero : physicalT3NativeUVPlanarOuterWindow Q (P.K i) P.packingSize
          (P.packing i) sites y S window 0 = 0 := rfl
      rw [hzero, enorm_zero, zero_add] at h
      exact h
    · simp [physicalT3NativeUVPlanarOuterWindow, vacuumPlanarOuterOrdinaryEnvelope, hS]
  · simp

end TiltedIsing.Impl.RG.Packet3
