-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOrdinaryDegreeBudget
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignTransport
import TiltedIsing.Impl.RG.MovingFirstIntegrationSignedTranslation
import Mathlib.Tactic

/-! # Primitive orders on the compensated planar jet carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Grassmann Weak51
open scoped Classical ENNReal

local instance nativeUVPlanarKernelOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

private theorem nativeUVPlanar_orderedSupport_translate
    (K : Finset FieldOccurrence → ℂ)
    (hK : ∀ S z, K (S.image (firstBulkFieldTranslation z)) =
      K S * initialEndpoint_transportSign (firstBulkFieldTranslation z) S)
    {n : ℕ} (v : Fin n → FieldOccurrence) (z : HexCoord) :
    initialEndpoint_orderedSupport K (firstBulkFieldTranslation z ∘ v) =
      initialEndpoint_orderedSupport K v := by
  let f := firstBulkFieldTranslation z
  by_cases hv : Function.Injective v
  · have hdec (u : Fin n → FieldOccurrence) : @Finset.image (Fin n) FieldOccurrence
        (fun a b => LinearOrder.toDecidableEq a b) u Finset.univ = Finset.univ.image u := by
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have him : Finset.univ.image (f ∘ v) = (Finset.univ.image v).image f :=
      Finset.image_image.symm
    unfold initialEndpoint_orderedSupport
    rw [initialEndpoint_orderingSign_transport f v hv, hdec, hdec, him, hK]
    change _ = _
    calc
      _ = (initialEndpoint_orderingSign v * K (Finset.univ.image v)) *
          (initialEndpoint_transportSign f (Finset.univ.image v) *
            initialEndpoint_transportSign f (Finset.univ.image v)) := by ring
      _ = _ := by rw [initialEndpoint_transportSign_sq, mul_one]
  · rw [initialEndpoint_orderedSupport_repeated _ _ (fun h => hv (Function.Injective.of_comp h)),
      initialEndpoint_orderedSupport_repeated _ _ hv]

private theorem nativeUVPlanar_orderedSupport_enorm_tsum_le
    {n : ℕ} (v : Fin n → FieldOccurrence) (E : Finset FieldOccurrence → ℂ)
    (K : ℕ → Finset FieldOccurrence → ℂ)
    (hE : ∀ S, (∑' k, ‖K k S‖ₑ) ≤ ‖E S‖ₑ) :
    (∑' k, ‖initialEndpoint_orderedSupport (K k) v‖ₑ) ≤
      ‖initialEndpoint_orderedSupport E v‖ₑ := by
  simp only [initialEndpoint_orderedSupport, enorm_mul, ENNReal.tsum_mul_left]
  exact mul_le_mul le_rfl (hE _) bot_le bot_le

private theorem nativeUVPlanar_zeroJetRaw_translate
    (K : Finset FieldOccurrence → ℂ)
    (hK : ∀ S z, K (S.image (firstBulkFieldTranslation z)) =
      K S * initialEndpoint_transportSign (firstBulkFieldTranslation z) S)
    (p : Fin 2 → ℝ × ℝ) {n : ℕ} (a : Fin n → JetLeg) (x : Fin n → Pt) (z : Pt) :
    let U := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
    U n a (fun i => x i + z) = U n a x * renormalizedLatticeCharacter (jetWordMomentum p a) z := by
  intro U
  simp only [U, coefficientRgZeroJetRaw]
  split_ifs
  · let α := fun i => (a i).1
    have he : initialEndpoint_originalTuple α (fun i => -(x i + z)) =
        firstBulkFieldTranslation (z.1, -z.2) ∘
          initialEndpoint_originalTuple α (fun i => -x i) := by
      funext i
      simp [initialEndpoint_originalTuple, firstBulkFieldTranslation, firstBulkFourierShift,
        selectedPatchFourierCoord]
      exact add_comm _ _
    change initialEndpoint_orderedSupport K (initialEndpoint_originalTuple α (fun i => -(x i + z))) *
        infraredFermiPhase p α (fun i => x i + z) =
      (initialEndpoint_orderedSupport K (initialEndpoint_originalTuple α (fun i => -x i)) *
        infraredFermiPhase p α x) * renormalizedLatticeCharacter (jetWordMomentum p a) z
    rw [he, nativeUVPlanar_orderedSupport_translate K hK, infraredFermiPhase_translate, mul_assoc]
    rfl
  · simp

private theorem nativeUVPlanar_zeroJetRaw_reindex
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    {n : ℕ} (a : Fin n → JetLeg) (x : Fin n → Pt) (σ : Equiv.Perm (Fin n)) :
    let U := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
    U n (a ∘ σ) (x ∘ σ) = (Equiv.Perm.sign σ : ℂ) * U n a x := by
  intro U
  have hperm : (∀ i, ((a ∘ σ) i).2 = JetMultiIndex.zero) ↔
      ∀ i, (a i).2 = JetMultiIndex.zero := by
    constructor
    · intro h i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm i)
    · intro h i
      exact h (σ i)
  simp only [U, coefficientRgZeroJetRaw, hperm]
  split_ifs
  · let α := fun i => (a i).1
    let v := initialEndpoint_originalTuple α (fun i => -x i)
    change initialEndpoint_orderedSupport K (v ∘ σ) * infraredFermiPhase p (α ∘ σ) (x ∘ σ) =
      (Equiv.Perm.sign σ : ℂ) * (initialEndpoint_orderedSupport K v * infraredFermiPhase p α x)
    have hPhase : infraredFermiPhase p (α ∘ σ) (x ∘ σ) = infraredFermiPhase p α x :=
      infraredFermiPhase_reindex p α x σ
    rw [initialEndpoint_orderedSupport_reindex, hPhase, mul_assoc]
  · simp

private theorem nativeUVPlanar_zeroJetRaw_supported
    (K : Finset FieldOccurrence → ℂ)
    (hK : ∀ S, ¬ InitialEndpointBalancedSupport S → K S = 0)
    (p : Fin 2 → ℝ × ℝ) {n : ℕ} (a : Fin n → JetLeg) (x : Fin n → Pt)
    (h : ¬ (2 ≤ n ∧ Even n ∧ InfraredBalancedLabels (fun i => (a i).1))) :
    coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p) n a x = 0 := by
  simp only [coefficientRgZeroJetRaw, coefficientRgTorusFirstStepOrderedBulkKernel]
  split_ifs with hj
  swap
  · rfl
  let α := fun i => (a i).1
  let v := initialEndpoint_originalTuple α (fun i => -x i)
  have hb : ¬ InfraredBalancedLabels α := by
    intro ha
    obtain ⟨m, hm⟩ := infraredBalancedLabels_even α ha
    exact h ⟨hj.1, ⟨m, by omega⟩, ha⟩
  change initialEndpoint_orderedSupport K v * _ = 0
  by_cases hi : Function.Injective v
  · have hS : ¬ InitialEndpointBalancedSupport (Finset.univ.image v) := by
      intro hs
      apply hb
      unfold InitialEndpointBalancedSupport at hs
      rw [Finset.filter_image, Finset.filter_image,
        Finset.card_image_of_injective _ hi, Finset.card_image_of_injective _ hi] at hs
      simpa only [v, initialEndpoint_originalTuple, initialEndpoint_originalColor, Fin.ext_iff,
        Fin.val_zero, Fin.val_one, InfraredBalancedLabels] using hs
    have hdec : @Finset.image (Fin n) FieldOccurrence
        (fun a b => LinearOrder.toDecidableEq a b) v Finset.univ = Finset.univ.image v := by
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
    simp only [initialEndpoint_orderedSupport, hdec, hK _ hS, mul_zero, zero_mul]
  · rw [initialEndpoint_orderedSupport_repeated _ _ hi, zero_mul]

variable {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
  {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
  (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
  {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
  {s : {x : ℝ // 0 < x}} {b : ℝ}
  (P : VacuumPacketOneMember W support s b) (i : W.weights)
  (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)

private theorem nativeUVPlanar_outer_envelope
    (a c : {x : ℝ // 0 < x}) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q P.packingSize (P.packing i) (P.K i) y
            (fun _ => 1) c.val (firstTreeWindowSite sites n) t)
          (firstTreeWindowOutput sites n) a.val root) ≤ B)
    (S : Finset FieldOccurrence) :
    (∑' k, ‖physicalT3NativeUVPlanarOuterCoefficient Q (P.K i) P.packingSize (P.packing i)
      sites y S k‖ₑ) ≤ ‖vacuumPlanarOuterOrdinaryEnvelope Q (P.K i) P.packingSize (P.packing i)
        sites y S‖ₑ := by
  by_cases hS : S.Nonempty
  · have h := ((firstStepFamilySourceEffectiveKernel_bound_of_marked Q P.packingSize
      (P.packing i) (P.K i) y 1 sites a c B hB hbound).2.2 S hS).1
    refine (physicalT3_nativeUVPlanarOuterCoefficient_enorm_tsum_le Q (P.K i) P.packingSize
      (P.packing i) sites y S).trans_eq ?_
    simp only [vacuumPlanarOuterOrdinaryEnvelope, hS, ite_true, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) h).symm
  · have hz (k : ℕ) : physicalT3NativeUVPlanarOuterCoefficient Q (P.K i) P.packingSize (P.packing i)
        sites y S k = 0 := by
      cases k <;> simp [physicalT3NativeUVPlanarOuterCoefficient, hS]
    simp [hz, vacuumPlanarOuterOrdinaryEnvelope, hS]

/-- The compensated outer input at one primitive order. Fixed chart
compensation occurs at order zero, and the signed contribution
keeps its ordering, reflected positions and Fermi phase. -/
@[expose] noncomputable def physicalT3NativeUVPlanarOuterKernelOrder
    (a c : {x : ℝ // 0 < x}) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q P.packingSize (P.packing i) (P.K i) y
            (fun _ => 1) c.val (firstTreeWindowSite sites n) t)
          (firstTreeWindowOutput sites n) a.val root) ≤ B)
    (k : ℕ) : JetKernel (P.O i y).shell.p :=
  let O := P.O i y
  let K (S : Finset FieldOccurrence) :=
    physicalT3NativeUVPlanarOuterCoefficient Q (P.K i) P.packingSize (P.packing i) sites y S k
  let bare : JetKernel O.shell.p :=
    { value := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K O.shell.p)
      antisymmetric := by
        intro _ a x σ
        exact nativeUVPlanar_zeroJetRaw_reindex K O.shell.p a x σ
      support := by
        intro _ α h x
        refine nativeUVPlanar_zeroJetRaw_supported K ?_ O.shell.p α x h
        intro S hS
        have hMass := (ENNReal.le_tsum (f := fun j =>
            ‖physicalT3NativeUVPlanarOuterCoefficient Q (P.K i) P.packingSize (P.packing i)
              sites y S j‖ₑ) k).trans (nativeUVPlanar_outer_envelope Q P i y sites a c B hB hbound S)
        rw [vacuumPlanarOuterOrdinaryEnvelope_unbalanced Q (P.K i) P.packingSize (P.packing i)
            sites y S hS, enorm_zero] at hMass
        exact enorm_eq_zero.mp (le_antisymm hMass bot_le)
      translate := by
        intro _ a x z
        exact nativeUVPlanar_zeroJetRaw_translate K
          (fun S t => physicalT3_nativeUVPlanarOuterCoefficient_translate Q (P.K i) P.packingSize
            (P.packing i) sites y S t k) O.shell.p a x z }
  if k = 0 then JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y.val)
  else bare

/-- Summing the signed lifted orders recovers the same compensated
outer input used by the corrected endpoint. -/
theorem physicalT3_nativeUVPlanarOuterKernelOrders_tsum_eq
    (a c : {x : ℝ // 0 < x})
    (hw : firstBulkSourceMarkedNorm
      (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 < ⊤)
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q P.packingSize (P.packing i) (P.K i) y
            (fun _ => 1) c.val (firstTreeWindowSite sites n) t)
          (firstTreeWindowOutput sites n) a.val root) ≤ B) :
    JetKernel.tsum (physicalT3NativeUVPlanarOuterKernelOrder Q P i y sites a c B hB hbound) =
      physicalT2OuterInput Q P i y sites a c hw := by
  apply JetKernel.ext_value
  funext n α x
  refine (HasSum.congr_fun (physicalT3_nativeUVCompensatedOuter_hasSum_of_outputBounds
    Q P i y sites a c hw B hB hbound n α x) ?_).tsum_eq
  intro k
  by_cases hk : k = 0
  · subst k
    simp [physicalT3NativeUVPlanarOuterKernelOrder, coefficientRgZeroJetRaw,
      coefficientRgTorusFirstStepOrderedBulkKernel, physicalT3NativeUVPlanarOuterCoefficient,
      initialEndpoint_orderedSupport]
  · simp only [physicalT3NativeUVPlanarOuterKernelOrder, ite_eq_right hk, add_zero]
    rfl

private theorem nativeUVPlanar_normAt_tsum_le {p : Fin 2 → ℝ × ℝ}
    (K : ℕ → JetKernel p) (E : JetKernel p) (κ ρ s : ℝ)
    (h : ∀ n a x, (∑' k, ‖(K k).value n a x‖ₑ) ≤ ‖E.value n a x‖ₑ) :
    (∑' k, (K k).normAt κ ρ s) ≤ E.normAt κ ρ s := by
  have hsector (n : ℕ) (a : Fin (n + 1) → JetLeg) :
      (∑' k, (K k).sectorNorm κ s n a) ≤ E.sectorNorm κ s n a := by
    rw [E.sectorNorm_eq_at κ s n a 0]
    simp_rw [(K _).sectorNorm_eq_at κ s n a 0]
    simp only [add_zero, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    rw [ENNReal.tsum_comm]
    apply ENNReal.tsum_le_tsum
    intro x
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul (h (n + 1) a x.val) le_rfl bot_le bot_le
  have hdegree (n : ℕ) :
      (∑' k, (K k).degreeNorm κ s n) ≤ E.degreeNorm κ s n := by
    simp only [JetKernel.degreeNorm]
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul le_rfl ?_ bot_le bot_le
    rw [ENNReal.tsum_comm]
    exact ENNReal.tsum_le_tsum (hsector (n + 1))
  simp only [JetKernel.normAt]
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul le_rfl (hdegree n) bot_le bot_le

/-- The literal primitive orders have a joint weighted outer bound.
The original envelope pays for every positive primitive order,
while the deterministic compensation keeps its own norm at order zero. -/
theorem physicalT3_nativeUVPlanarOuterKernelOrders_normAt_le
    (a c : {x : ℝ // 0 < x}) (ε : ConditionalRGDegreeParameter)
    (κ : {x : ℝ // 0 < x}) (η ρ : ℝ)
    (hs : s.val ≤ 1) (hη : 0 < η) (hspace : 2 * κ.val * Real.sqrt s.val + η ≤ a.val)
    (hc : 4 / ε.val ≤ c.val) (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε.val⁻¹)
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q P.packingSize (P.packing i) (P.K i) y
            (fun _ => 1) c.val (firstTreeWindowSite sites n) t)
          (firstTreeWindowOutput sites n) a.val root) ≤ B) :
    let O := P.O i y
    let K := physicalT3NativeUVPlanarOuterKernelOrder Q P i y sites a c B hB hbound
    let J := JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y.val)
    (∑' k, (K k).normAt κ.val ρ (infraredScale O.shell 0)) ≤
      J.normAt κ.val ρ (infraredScale O.shell 0) +
        ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹) * B := by
  intro O K J
  have hdO : O.shell.dStar = s := (P.chart i y).1
  have hsO : infraredScale O.shell 0 = s.val := by
    simp only [infraredScale, pow_zero, div_one, hdO]
  obtain ⟨hE, hEnv, _⟩ := vacuumPlanarOuterOrdinaryInteraction_normAt_le_of_anchored
    Q (P.K i) P.packingSize (P.packing i) sites y a c
    (movingNativeScale O.shell.dStar) O.shell.p (physicalT2_nativeSeparated O)
    ε s κ η ρ hs hη hspace hc hρ hρε B hB hbound
  let E := (vacuumPlanarOuterOrdinaryInteraction Q (P.K i) P.packingSize (P.packing i)
    sites y a c (movingNativeScale O.shell.dStar) O.shell.p (physicalT2_nativeSeparated O)
    hE).toJetKernel
  let env := vacuumPlanarOuterOrdinaryEnvelope Q (P.K i) P.packingSize (P.packing i) sites y
  have hEnv' : E.normAt κ.val ρ s.val ≤ _ := hEnv
  have hPoint n α x : (∑' k, ‖(K (k+1)).value n α x‖ₑ) ≤ ‖E.value n α x‖ₑ := by
    have hNorm := vacuumPlanarOuterOrdinaryInteraction_value_norm Q (P.K i) P.packingSize
      (P.packing i) sites y a c (movingNativeScale O.shell.dStar) O.shell.p
      (physicalT2_nativeSeparated O) hE n α x
    change ‖E.value n α x‖ = _ at hNorm
    simp only [← ofReal_norm, hNorm]
    simp only [K, physicalT3NativeUVPlanarOuterKernelOrder, Nat.add_one_ne_zero, ite_false,
      coefficientRgZeroJetRaw]
    split_ifs with hz
    swap
    · simp
    simp only [coefficientRgTorusFirstStepOrderedBulkKernel, norm_mul, infraredFermiPhase_norm,
      mul_one, ofReal_norm]
    refine nativeUVPlanar_orderedSupport_enorm_tsum_le _ env _ (fun S => ?_)
    refine (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective (fun k =>
      ‖physicalT3NativeUVPlanarOuterCoefficient Q (P.K i) P.packingSize (P.packing i)
        sites y S k‖ₑ)).trans ?_
    exact nativeUVPlanar_outer_envelope Q P i y sites a c B hB hbound S
  rw [tsum_eq_zero_add' ENNReal.summable, show K 0 = J by rfl, hsO]
  exact add_le_add_right ((nativeUVPlanar_normAt_tsum_le (fun k => K (k + 1)) E
    κ.val ρ s.val hPoint).trans hEnv') _

end TiltedIsing.Impl.RG.Packet3
