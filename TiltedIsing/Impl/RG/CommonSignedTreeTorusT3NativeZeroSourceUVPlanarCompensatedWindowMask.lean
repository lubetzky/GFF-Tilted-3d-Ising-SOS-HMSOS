-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOuterWindowMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarCorrectionWindows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedComplement
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOuterOrders
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOuterImages
import TiltedIsing.Impl.RG.MovingFirstIntegrationEffectiveNorm
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionCutoff

/-! # The masked compensated window children (M1, step 3)

`physicalT3NativeUVPlanarOuterWindowRawMask` and `physicalT3NativeUVPlanarCompensatedWindowRawMask`
are `physicalT3NativeUVPlanarOuterWindowRaw` and `physicalT3NativeUVPlanarCompensatedWindowRaw`
with the patch mask replaced by an arbitrary predicate `fits` on canonical inputs. The envelope
bounds, the joint mass over primitive orders and the section cutoff of the children hold
verbatim for every `fits`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Weak51
open scoped Classical ENNReal Topology

local instance nativeUVPlanarCompensatedWindowMaskOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
  {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
  (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
  {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
  {s : {x : ℝ // 0 < x}} {b : ℝ}
  (P : VacuumPacketOneMember W support s b) (i : W.weights)
  (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)

/-- The canonical inputs whose original planar pattern lies in the finite set `Z`. -/
@[expose] def uvPlanarFitsIn (Z : Finset TorusFirstTreesPlanarInput)
    (p : FirstTreeCanonicalInput) : Prop :=
  (Sum.inl p.1 : TorusFirstTreesPlanarInput) ∈ Z

/-- The masked version of `physicalT3NativeUVPlanarOuterWindowRaw`. -/
@[expose] noncomputable def physicalT3NativeUVPlanarOuterWindowRawMask
    (fits : FirstTreeCanonicalInput → Prop) (k : ℕ) : Raw :=
  coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
    (fun S => physicalT3NativeUVPlanarOuterWindowMask Q (P.K i) P.packingSize (P.packing i)
      sites y S fits (k+1)) (P.O i y).shell.p)

/-- The masked version of `physicalT3NativeUVPlanarCompensatedWindowRaw`. -/
@[expose] noncomputable def physicalT3NativeUVPlanarCompensatedWindowRawMask
    (fits : FirstTreeCanonicalInput → Prop) (k : ℕ) : Raw :=
  match k with
  | 0 => (JetKernel.localize (P.O i y).shell.p (P.O i y).shell.dStar.val
      (coefficientRgCompensatingJet y.val)).value
  | k+1 => physicalT3NativeUVPlanarOuterWindowRawMask Q P i y sites fits k

private theorem nativeUVPlanarOuterWindowMask_norm_le
    (a c : {x : ℝ // 0 < x}) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q P.packingSize (P.packing i) (P.K i) y
            (fun _ => 1) c.val (firstTreeWindowSite sites n) t)
          (firstTreeWindowOutput sites n) a.val root) ≤ B)
    (S : Finset FieldOccurrence) (fits : FirstTreeCanonicalInput → Prop) (k : ℕ) :
    ‖physicalT3NativeUVPlanarOuterWindowMask Q (P.K i) P.packingSize (P.packing i)
        sites y S fits (k+1)‖ ≤
      ‖vacuumPlanarOuterOrdinaryEnvelope Q (P.K i) P.packingSize (P.packing i) sites y S‖ := by
  by_cases hS : S.Nonempty
  swap
  · simp [physicalT3NativeUVPlanarOuterWindowMask, hS]
  let f (t : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
    ‖firstStepFamilySourceGlobalCoefficient Q P.packingSize (P.packing i) (P.K i) y
      (fun _ => 1) 1 sites t S‖
  have hF : Summable f :=
    ((firstStepFamilySourceEffectiveKernel_bound_of_marked Q P.packingSize
      (P.packing i) (P.K i) y (fun _ => 1) sites a c B hB hbound).2.2 S hS).1
  let v (t : Fin (k+1) → FirstTreeCanonicalInput) :=
    if ∀ j, fits (t j) then
      movingFirstStepSignedGlobalCoefficient Q P.packingSize (P.packing i) (P.K i) y 1 sites ⟨k,t⟩ S
    else 0
  have hSign : ‖initialEndpoint_supportSign sites S‖ = 1 := by
    have hinj : Function.Injective (initialEndpoint_windowTuple sites
        (firstTreeSupportWindowSize sites S)
        (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)) :=
      (firstTreeWindowOutput_injective sites _).comp (Finset.orderEmbOfFin _ rfl).injective
    obtain ⟨σ,hσ⟩ := initialEndpoint_orderingSign_isSign _ hinj
    unfold initialEndpoint_supportSign
    rw [hσ]
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  have hV t : ‖v t‖ ≤ f ⟨k,t⟩ := by
    dsimp only [v]
    split_ifs
    · rw [nativeUV_outerSignedTerm_eq, norm_mul, hSign, one_mul]
    · exact norm_zero.trans_le (norm_nonneg _)
  have hFiber := hF.sigma_factor k
  have hAbs : Summable (fun t => ‖v t‖) :=
    hFiber.of_nonneg_of_le (fun _ => norm_nonneg _) hV
  change ‖if S.Nonempty then ∑' t, v t else 0‖ ≤ _
  rw [ite_eq_left hS]
  calc
    _ ≤ ∑' t, ‖v t‖ := norm_tsum_le_tsum_norm hAbs
    _ ≤ ∑' t, f ⟨k,t⟩ := hAbs.tsum_le_tsum hV hFiber
    _ ≤ ∑' t, f t :=
      hFiber.tsum_le_tsum_of_inj (fun t => (⟨k,t⟩ : FirstTreeInputTupleIndex FirstTreeCanonicalInput))
        (fun _ _ h => by simpa using h) (fun _ _ => norm_nonneg _) (fun _ => le_rfl) hF
    _ = _ := by simp [vacuumPlanarOuterOrdinaryEnvelope, hS, f,
      Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]

/-- The masked compensated children share an absolute envelope at every primitive order. -/
theorem physicalT3_nativeUVPlanarCompensatedWindowMask_norm_le_of_outerEnvelope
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
    (fits : FirstTreeCanonicalInput → Prop) (k n : ℕ) (γ : Fin n → JetLeg) (z : Fin n → Pt) :
    let J := JetKernel.localize (P.O i y).shell.p (P.O i y).shell.dStar.val
      (coefficientRgCompensatingJet y.val)
    ‖physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites fits k n γ z‖ ≤
      ‖(vacuumPlanarCompensatedEnvelope E J).value n γ z‖ := by
  intro J
  rw [vacuumPlanarCompensatedEnvelope_norm]
  cases k with
  | zero =>
    simp only [physicalT3NativeUVPlanarCompensatedWindowRawMask]
    exact le_add_of_nonneg_left (norm_nonneg (E.value n γ z))
  | succ k' =>
    refine le_trans ?_ (le_add_of_nonneg_right (norm_nonneg (J.value n γ z)))
    rw [hEnv n γ z]
    simp only [physicalT3NativeUVPlanarCompensatedWindowRawMask,
      physicalT3NativeUVPlanarOuterWindowRawMask, coefficientRgZeroJetRaw]
    split_ifs
    · simp only [coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (nativeUVPlanarOuterWindowMask_norm_le Q P i y sites a c B hB hbound _ fits k')
        (norm_nonneg _)) (norm_nonneg _)
    · simp

private theorem nativeUVPlanar_windowCoefficientMask_enorm_tsum_le
    (fits : FirstTreeCanonicalInput → Prop) (S : Finset FieldOccurrence) :
    (∑' k, ‖physicalT3NativeUVPlanarOuterWindowMask Q (P.K i) P.packingSize (P.packing i)
      sites y S fits k‖ₑ) ≤
      ∑' u : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        ‖firstStepFamilySourceGlobalCoefficient Q P.packingSize (P.packing i) (P.K i)
          y (fun _ => 1) 1 sites u S‖ₑ := by
  by_cases hS : S.Nonempty
  swap
  · have hz (k : ℕ) : physicalT3NativeUVPlanarOuterWindowMask Q (P.K i) P.packingSize
        (P.packing i) sites y S fits k = 0 := by
      cases k <;> simp [physicalT3NativeUVPlanarOuterWindowMask, hS]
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
  simp only [physicalT3NativeUVPlanarOuterWindowMask, hS, ite_true, enorm_zero, zero_add]
  refine ENNReal.tsum_le_tsum (fun k => enorm_tsum_le_tsum_enorm.trans ?_)
  apply ENNReal.tsum_le_tsum
  intro u
  split_ifs
  · rw [nativeUV_outerSignedTerm_eq, ← ofReal_norm, norm_mul, hSign, one_mul, ofReal_norm]
  · rw [enorm_zero]
    exact bot_le

/-- The masked compensated children share one bound after summation over primitive order. -/
theorem physicalT3_nativeUVPlanarCompensatedWindowMask_jointMass_le_of_outerEnvelope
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
    (fits : FirstTreeCanonicalInput → Prop) (n : ℕ) (γ : Fin n → JetLeg) (z : Fin n → Pt) :
    let J := JetKernel.localize (P.O i y).shell.p (P.O i y).shell.dStar.val
      (coefficientRgCompensatingJet y.val)
    (∑' k, ‖physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites fits k n γ z‖ₑ) ≤
      ‖(vacuumPlanarCompensatedEnvelope E J).value n γ z‖ₑ := by
  intro J
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [physicalT3NativeUVPlanarCompensatedWindowRawMask]
  simp only [← ofReal_norm]
  rw [vacuumPlanarCompensatedEnvelope_norm,
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), add_comm]
  apply add_le_add_left
  rw [hEnv n γ z]
  simp only [ofReal_norm]
  simp only [physicalT3NativeUVPlanarOuterWindowRawMask, coefficientRgZeroJetRaw]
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
      have h := nativeUVPlanar_windowCoefficientMask_enorm_tsum_le Q P i y sites fits S
      rw [tsum_eq_zero_add' ENNReal.summable] at h
      have hzero : physicalT3NativeUVPlanarOuterWindowMask Q (P.K i) P.packingSize
          (P.packing i) sites y S fits 0 = 0 := rfl
      rw [hzero, enorm_zero, zero_add] at h
      exact h
    · simp [physicalT3NativeUVPlanarOuterWindowMask, vacuumPlanarOuterOrdinaryEnvelope, hS]
  · simp

/-- The masked version of `physicalT3_nativeUVPlanarCompensatedSection_eq_zero_of_card_lt`. -/
theorem physicalT3_nativeUVPlanarCompensatedSectionMask_eq_zero_of_card_lt
    (fits : FirstTreeCanonicalInput → Prop) (V : Finset Pt) (k n : ℕ)
    (hn : Fintype.card (JetLeg × V) < n) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    vacuumPlanarSpatialRestrict V
      (fun _ => physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites fits k) [] n a x = 0 := by
  let O := P.O i y
  cases k with
  | zero =>
    let J := JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y.val)
    change vacuumPlanarSpatialRestrict V (fun _ => J.value) [] n a x = 0
    apply vacuumPlanarSpatial_restrictedRaw_eq_zero_of_card_lt V (fun _ => J.value) [] hn a x
    apply vacuumPlanarSpatial_correctionCarry_eq
    intro σ
    have hperm : (∀ j, (x ∘ σ) j ∈ V) ↔ (∀ j, x j ∈ V) := by
      constructor
      · intro h j
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm j)
      · exact fun h j => h (σ j)
    by_cases h : ∀ j, x j ∈ V
    · simp only [vacuumPlanarSpatialRestrict, ite_eq_left h, ite_eq_left (hperm.mpr h),
        J.antisymmetric]
    · simp only [vacuumPlanarSpatialRestrict, ite_eq_right h, ite_eq_right (mt hperm.mp h),
        mul_zero]
  | succ k =>
    by_cases hx : ∀ j, x j ∈ V
    · simp only [vacuumPlanarSpatialRestrict, ite_eq_left hx,
        physicalT3NativeUVPlanarCompensatedWindowRawMask, physicalT3NativeUVPlanarOuterWindowRawMask]
      unfold coefficientRgZeroJetRaw
      split
      · let slot (j : Fin n) : JetLeg × V := (a j, ⟨x j, hx j⟩)
        have hRepeat : ¬ Function.Injective slot := by
          intro hinj
          have hcard := Fintype.card_le_of_injective slot hinj
          rw [Fintype.card_fin] at hcard
          exact (not_lt_of_ge hcard) hn
        let occ := initialEndpoint_originalTuple (fun j => (a j).1) (fun j => -x j)
        have hOcc : ¬ Function.Injective occ := by
          intro hinj
          apply hRepeat
          intro j l h
          apply hinj
          exact congrArg (fun u : JetLeg × V =>
            initialEndpoint_originalTuple (fun _ : Fin 1 => u.1.1)
              (fun _ => -u.2.val) 0) h
        change initialEndpoint_orderedSupport _ occ * _ = 0
        rw [initialEndpoint_orderedSupport_repeated _ occ hOcc, zero_mul]
      · rfl
    · simp only [vacuumPlanarSpatialRestrict, ite_eq_right hx]

/-- The masked version of `physicalT3_nativeUVPlanarCompensatedSection_boundedColors_eq_tsum_of_card`. -/
theorem physicalT3_nativeUVPlanarCompensatedSectionMask_boundedColors_eq_tsum_of_card
    (fits : FirstTreeCanonicalInput → Prop) (V : Finset Pt) (r k cut n : ℕ)
    (hcut : Fintype.card (JetLeg × V) ≤ 2*cut)
    (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let O := P.O i y
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let U (j : ℕ) := vacuumPlanarSpatialRestrict V
      (fun _ => physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites fits j) []
    (∑ j : VacuumPlanarSpatialBoundedColorIndex r cut,
      physicalT3NativeUVPlanarTaggedColor g (vacuumPlanarSpatial_boundedColorDatum j) U k n a x) =
      ∑' d : JetKernelOneStepColorDatum (r+1),
        physicalT3NativeUVPlanarTaggedColor g d U k n a x := by
  intro O g U
  have hU : (fun (j m : ℕ) (α : Fin m → JetLeg) (x : Fin m → Pt) =>
      if m ≤ 2*cut then U j m α x else 0) = U := by
    funext j m α z
    by_cases hm : m ≤ 2*cut
    · exact ite_eq_left hm
    · rw [ite_eq_right hm]
      exact (physicalT3_nativeUVPlanarCompensatedSectionMask_eq_zero_of_card_lt
        Q P i y sites fits V j m (hcut.trans_lt (lt_of_not_ge hm)) α z).symm
  have h := physicalT3_nativeUVPlanarTaggedDegreeSum_eq_tsum g U r k cut n a x
  dsimp only at h
  rw [hU] at h
  exact h

end TiltedIsing.Impl.RG.Packet3

