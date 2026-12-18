-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOuterRaw
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOuterOrdinaryEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOuterTranslation
public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartScale
import Mathlib.Tactic

/-! # The original outer window yields the compensated and marked raw inputs -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Weak51
open scoped ENNReal Topology

private theorem vacuumPlanar_markedNorm_mono_of_norm_le
    (w E : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (h : ∀ S m, ‖w S m‖ ≤ ‖E S m‖) :
    firstBulkSourceMarkedNorm w a c ρ ≤ firstBulkSourceMarkedNorm E a c ρ := by
  unfold firstBulkSourceMarkedNorm
  apply iSup_mono
  intro root
  apply ENNReal.tsum_le_tsum
  intro S
  apply ENNReal.tsum_le_tsum
  intro m
  split_ifs
  · apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h S m) (pow_nonneg c.property.le _))
      (pow_nonneg (NNReal.coe_nonneg ρ) _)) (Real.exp_nonneg _)
  · exact le_rfl

/-- The absolute ordered tuple budget gives an envelope for
the actual positive marked raw input, uniformly in the original
finite input window. This includes a child with both marked slots. -/
theorem vacuumPlanar_markedRawWindow_limits_of_outerBudgets
    [LinearOrder FieldOccurrence] {ι : Type*} {C : FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (y : ι) {R : ℝ} (hR : 0 < R)
    (hseries : ∀ J, MovingFirstStepSourceDoubleSummable Q K L M sites y R J)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ) {B : ℝ≥0∞} (hB : B < ⊤)
    (habs : firstBulkSourceMarkedAbsoluteSeries (movingFirstStepMarkedTuple Q K L M sites y)
      a c ρ ≤ B)
    (hv : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q K L M sites y) a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) (e : PosWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    let w (W : Finset HexVertex) (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) :=
      movingFirstStepMarkedWindowCoefficient Q K L M sites y S m W
    let E := vacuumPlanarOuterMarkedEnvelope Q K L M sites y
    (∀ W, ‖firstStepOrderedSourceEndpoint (w W) p e n α x‖ ≤
      ‖firstStepOrderedSourceEndpoint E p e n α x‖) ∧
    Tendsto (fun W => firstStepOrderedSourceEndpoint (w W) p e n α x) atTop
      (𝓝 (firstStepOrderedSourceEndpoint (movingFirstStepBulkKernel Q K L M sites y) p e n α x)) := by
  intro w E
  obtain ⟨hE, hdom⟩ := vacuumPlanarOuterMarkedEnvelope_bounds_of_absoluteSeries
    Q K L M sites y a c ρ hρ hB.ne habs
  have hall W S m : ‖w W S m‖ ≤ ‖E S m‖ := hdom S m W
  have hw W : firstBulkSourceMarkedNorm (w W) a c ρ < ⊤ :=
    ((vacuumPlanar_markedNorm_mono_of_norm_le (w W) E a c ρ (hall W)).trans hE).trans_lt hB
  have hlim S m (hm : m ≠ 0) : Tendsto (fun W => w W S m) atTop
      (𝓝 (movingFirstStepBulkKernel Q K L M sites y S m)) :=
    movingFirstStepMarkedWindowCoefficient_tendsto_of_doubleSummable Q K L M sites y hR S m hm
      (hseries m.support)
  exact vacuumPlanar_orderedMarkedWindow_limits_of_support w (movingFirstStepBulkKernel Q K L M sites y)
    E a c ρ hρ hw hv (hE.trans_lt hB) hall hlim p e n α x

/-- The window restriction of the original ordinary outer polynomial
converges to the compensated input of the native correction. The
same local compensator is included on every window. -/
theorem vacuumPlanar_compensatedRawWindow_limits_of_outputBounds
    [LinearOrder FieldOccurrence] {C : FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {s b : ℝ} (K : FirstStepFamilyData (DressedSourceParameter s b) C)
    (z : DressedSourceParameter s b) (O : AdaptedInfraredCutoffData)
    (a c : {x : ℝ // 0 < x})
    (hp : ∀ i j, i ≠ j → 2 * (movingNativeScale O.shell.dStar).val <
      momentumTorusDistance (O.shell.p i) (O.shell.p j))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L M 1 sites z) a c ≠ ⊤)
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q L M K z (fun _ => 1) c.val
            (firstTreeWindowSite sites n) i)
          (firstTreeWindowOutput sites n) a.val root) ≤ B)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    let w (W : Finset HexVertex) (S : Finset FieldOccurrence) :=
      vacuumPlanarOuterOrdinaryWindow Q K L M sites z S W
    let coeff := firstStepFamilySourceGlobalCoefficient Q L M K z (fun _ => 1) 1 sites
    let E (S : Finset FieldOccurrence) : ℂ := if S.Nonempty then (∑' i, ‖coeff i S‖ : ℝ) else 0
    let p := O.shell.p
    let W₀ := movingFirstStepPhysicalInteraction Q L M K z sites a c
      (movingNativeScale O.shell.dStar) p hp hK
    let V := coefficientRgCompensatedInitialInteraction W₀.toJetKernel O.shell.dStar.val z.val
    let J := JetKernel.localize p O.shell.dStar.val (coefficientRgCompensatingJet z.val)
    let lift (A : Finset FieldOccurrence → ℂ) :=
      coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel A p) n α x
    (∀ W, ‖lift (w W) + J.value n α x‖ ≤ ‖lift E‖ + ‖J.value n α x‖) ∧
    Tendsto (fun W => lift (w W) + J.value n α x) atTop (𝓝 (V.value n α x)) := by
  intro w coeff E p W₀ V J lift
  obtain ⟨_, h⟩ := vacuumPlanarOuterOrdinaryWindow_bounds_of_outputBounds
    Q K L M sites z a c B hB hbound
  let v := movingFirstStepSignedKernel Q K L M 1 sites z
  have hv : V.value n α x = lift v + J.value n α x := rfl
  rw [hv]
  exact vacuumPlanar_orderedOrdinaryWindow_limits_of_support w v E
    (fun W S => (h S).1 W) (fun S => (h S).2) p J.value n α x

end TiltedIsing.Impl.RG.Packet3

