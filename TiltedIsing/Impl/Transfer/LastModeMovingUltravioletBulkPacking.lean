-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkTail
import TiltedIsing.Impl.RG.MovingFirstIntegrationTranslation

/-! # Packing independence of the signed moving planar coefficients -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal

variable {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
variable {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
variable {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- The signed planar tuple coefficient is independent of the entropy
patch packing, even at a nonempty physical support (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingSignedGlobal_eq_of_patchChoice
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L L' : ℕ+) (M M' : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence) :
    movingFirstStepSignedGlobalCoefficient Q L M D member r sites i S =
      movingFirstStepSignedGlobalCoefficient Q L' M' D member r sites i S := by
  by_cases hS : FirstTreePhysicalSupport S
  · rw [movingFirstStepSignedGlobalCoefficient, ite_eq_left hS,
      movingFirstStepSignedGlobalCoefficient, ite_eq_left hS]
    let site := firstTreeWindowSite sites (firstTreeSupportWindowSize sites S)
    have hzero : rgTranslatePlanarEdge (0 : HexCoord) = id := by
      funext e
      simp [rgTranslatePlanarEdge, translateHex]
    have h := firstStepFamilyCanonicalSourceCumulant_translate Q L' L M' M D member
      (fun _ => 1) r site 0 i.2 i.2 (fun _ => by rw [hzero, Set.image_id]) (fun _ => rfl)
    have hsite : (fun j => site j + firstBulkFourierShift 0) = site := by
      funext j
      simp [firstBulkFourierShift, selectedPatchFourierCoord]
    rw [hsite] at h
    unfold movingFirstStepSignedWindowCoefficient firstStepFamilyCanonicalSourceSeriesTerm
    rw [h]
  · simp [movingFirstStepSignedGlobalCoefficient, hS]

/-- The convergent interaction used in the physical bulk row can use
the same packing as the finite-size chart comparison. -/
theorem lastMode_movingSignedKernel_eq_of_patchChoice
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L L' : ℕ+) (M M' : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord) :
    movingFirstStepSignedKernel Q D L M r sites member =
      movingFirstStepSignedKernel Q D L' M' r sites member := by
  funext S
  by_cases hS : S.Nonempty ∧ FirstTreePhysicalSupport S
  · rw [lastMode_movingSignedKernel_eq_tsum_global Q L M D member r sites S hS.1 hS.2,
      lastMode_movingSignedKernel_eq_tsum_global Q L' M' D member r sites S hS.1 hS.2]
    exact tsum_congr fun i => lastMode_movingSignedGlobal_eq_of_patchChoice Q L L' M M' D member r sites i S
  · simp [movingFirstStepSignedKernel, hS]

/-- The packing change preserves each bulk row summand, so it also
preserves the separate regular fibre and exceptional tail estimates. -/
theorem lastMode_movingBulkRowTerm_eq_of_patchChoice
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L L' : ℕ+) (M M' : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) :
    lastMode_movingBulkRowTerm Q L M D member r sites T y n q =
      lastMode_movingBulkRowTerm Q L' M' D member r sites T y n q := by
  funext p
  dsimp only [lastMode_movingBulkRowTerm]
  rw [lastMode_movingSignedGlobal_eq_of_patchChoice Q L L' M M' D member r sites]

set_option backward.isDefEq.respectTransparency false in
/-- The regular fibre expansion and planar exceptional bound apply
with the same packing as the matched torus comparison. The packing can
be chosen after the two uniform error constants and the temperature
threshold (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The constants are uniform for the recorded cutoff above the fixed positive
floor with shared row and exterior bounds. -/
theorem lastMode_movingPhysicalBulkRow_tail_for_any_packing_uniform_of_cutoffFloor
    (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (a : ℝ) (ha : a ≤ (18 * A.shapeConstant)⁻¹) :
    ∃ c B rate : ℝ,
      0 < c ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching),
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C),
        pressure ≤ freeDimerPressure D.weights →
        C₀.scale ≤ C.scale →
        C.ordinaryMass = C₀.ordinaryMass → C.rowExponent = C₀.rowExponent →
        C.rowMass = C₀.rowMass → C.externalExponent = C₀.externalExponent →
        C.externalMass = C₀.externalMass →
        firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤ pressure / 32 →
      ∀ (member : ι) (sites : ℕ ≃ HexCoord)
        (T : RGTorusShape) (_hT : T ∈ A.tori) (y : Fin 3 → ℂ),
      let Γ := rgPeriodLattice T.basis
      let value n (q : TorusFirstStepImageRow Γ n) :=
        lastMode_movingBulkRowTerm Q L M D member r sites T y n q
      let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
      let J := FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
      let fibre n q (p : J) := ∑' x : (Fin (n + 1) → Γ) ×
          {i : I // ∃ hi, torusFirstStepCanonicalTupleProject T i hi = p},
        value n q (x.1, x.2.val)
      let big n q p := if torusFirstStepImageBulkLarge T a p then value n q p else 0
      (∀ n q, torusFirstStepImagePhysicalBulkRow T y
        (movingFirstStepSignedKernel Q D L M r sites member) n q =
          (∑' p : J, if torusFirstStepImageTorusLarge T a p then 0 else fibre n q p) +
            ∑' p, big n q p) ∧
      (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' p, ENNReal.ofReal ‖big n q p‖) ≤
        ENNReal.ofReal (Real.exp (-c * (a * (T.scale : ℝ))) *
          (B * Real.exp (-rate * Real.rpow β (2 / 5)))) := by
  obtain ⟨L, matching, c, B, rate, hc, hB, hrate, htail⟩ :=
    lastMode_movingPhysicalBulkRow_tail_uniform_of_cutoffFloor A hexistence hparity pressure hp C₀ r hr a ha
  refine ⟨c, B, rate, hc, hB, hrate, ?_⟩
  filter_upwards [htail] with β htail
  intro L' M' hβ ξ hξ Q ι C D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y
  have h := htail hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y
  change _ at h
  dsimp only at h ⊢
  rw [lastMode_movingSignedKernel_eq_of_patchChoice Q L L' (matching D.weights) M' D member r sites] at h
  simp only [lastMode_movingBulkRowTerm_eq_of_patchChoice Q L L' (matching D.weights) M' D member r sites T y] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The regular fibre expansion and planar exceptional bound apply
with the same packing as the matched torus comparison. The packing can
be chosen after the two uniform error constants and the temperature
threshold (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPhysicalBulkRow_tail_for_any_packing_uniform_of_pressureFloor
    (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤
      pressure / 32)
    (a : ℝ) (ha : a ≤ (18 * A.shapeConstant)⁻¹) :
    ∃ c B rate : ℝ,
      0 < c ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching),
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        {ι : Type*} (D : FirstStepFamilyData ι C), pressure ≤ freeDimerPressure D.weights →
      ∀ (member : ι) (sites : ℕ ≃ HexCoord)
        (T : RGTorusShape) (_hT : T ∈ A.tori) (y : Fin 3 → ℂ),
      let Γ := rgPeriodLattice T.basis
      let value n (q : TorusFirstStepImageRow Γ n) :=
        lastMode_movingBulkRowTerm Q L M D member r sites T y n q
      let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
      let J := FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
      let fibre n q (p : J) := ∑' x : (Fin (n + 1) → Γ) ×
          {i : I // ∃ hi, torusFirstStepCanonicalTupleProject T i hi = p},
        value n q (x.1, x.2.val)
      let big n q p := if torusFirstStepImageBulkLarge T a p then value n q p else 0
      (∀ n q, torusFirstStepImagePhysicalBulkRow T y
        (movingFirstStepSignedKernel Q D L M r sites member) n q =
          (∑' p : J, if torusFirstStepImageTorusLarge T a p then 0 else fibre n q p) +
            ∑' p, big n q p) ∧
      (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' p, ENNReal.ofReal ‖big n q p‖) ≤
        ENNReal.ofReal (Real.exp (-c * (a * (T.scale : ℝ))) *
          (B * Real.exp (-rate * Real.rpow β (2 / 5)))) := by
  obtain ⟨c, B, rate, hc, hB, hrate, H⟩ :=
    lastMode_movingPhysicalBulkRow_tail_for_any_packing_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C r hr a ha
  refine ⟨c, B, rate, hc, hB, hrate, ?_⟩
  filter_upwards [H] with β H
  intro L M hβ ξ hξ Q ι D hpressure
  exact H L M hβ ξ hξ Q D hpressure le_rfl rfl rfl rfl rfl rfl hsmall

/-- The regular fibre expansion and planar exceptional bound apply
with the same packing as the matched torus comparison. The packing can
be chosen after the two uniform error constants and the temperature
threshold (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPhysicalBulkRow_tail_for_any_packing
    (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (D : FirstStepFamilyData ι C)
    (r : ℝ) (hr : 0 ≤ r)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤
      freeDimerPressure D.weights / 32)
    (a : ℝ) (ha : a ≤ (18 * A.shapeConstant)⁻¹) :
    ∃ c B rate : ℝ,
      0 < c ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching),
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) (member : ι) (sites : ℕ ≃ HexCoord)
        (T : RGTorusShape) (_hT : T ∈ A.tori) (y : Fin 3 → ℂ),
      let Γ := rgPeriodLattice T.basis
      let value n (q : TorusFirstStepImageRow Γ n) :=
        lastMode_movingBulkRowTerm Q L M D member r sites T y n q
      let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
      let J := FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
      let fibre n q (p : J) := ∑' x : (Fin (n + 1) → Γ) ×
          {i : I // ∃ hi, torusFirstStepCanonicalTupleProject T i hi = p},
        value n q (x.1, x.2.val)
      let big n q p := if torusFirstStepImageBulkLarge T a p then value n q p else 0
      (∀ n q, torusFirstStepImagePhysicalBulkRow T y
        (movingFirstStepSignedKernel Q D L M r sites member) n q =
          (∑' p : J, if torusFirstStepImageTorusLarge T a p then 0 else fibre n q p) +
            ∑' p, big n q p) ∧
      (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' p, ENNReal.ofReal ‖big n q p‖) ≤
        ENNReal.ofReal (Real.exp (-c * (a * (T.scale : ℝ))) *
          (B * Real.exp (-rate * Real.rpow β (2 / 5)))) := by
  obtain ⟨c, B, rate, hc, hB, hrate, hbound⟩ :=
    lastMode_movingPhysicalBulkRow_tail_for_any_packing_uniform_of_pressureFloor A hexistence hparity
      (freeDimerPressure D.weights) (fatPatternPositivePressure D.weights).2 C r hr hsmall a ha
  exact ⟨c, B, rate, hc, hB, hrate,
    hbound.mono fun _ h L M hβ ξ hξ Q => h L M hβ ξ hξ Q D le_rfl⟩

end TiltedIsing.Impl.Transfer
