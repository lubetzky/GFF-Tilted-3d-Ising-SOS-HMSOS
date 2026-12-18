-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOutputCollision
import TiltedIsing.Impl.RG.TorusFirstStepImageMIAssembly

/-! # The physical bulk error on regular torus words -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal

/-- Restrict the periodized bulk interaction to regular input tuples and
injective quotient output words. The discarded large patterns and
colliding output words cost a single diameter-weighted finite-size error
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The constants are uniform for the recorded cutoff above the fixed positive
floor with shared row and exterior bounds. -/
theorem lastMode_movingPhysicalBulkRow_regularInjectiveError_uniform_of_cutoffFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (a : ℝ) (ha : 0 < a) (haMax : a ≤ (18 * A.shapeConstant)⁻¹) :
    ∃ (a₀ c B rate : ℝ),
      0 < a₀ ∧ 0 < c ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (L' : ℕ+) (M' : Dimers.PlaneHoneycombMatching),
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
        lastMode_movingBulkRowTerm Q L' M' D member r sites T y n q
      let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
      let J := FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
      let fibre n q (p : J) := ∑' x : (Fin (n + 1) → Γ) ×
          {i : I // ∃ hi, torusFirstStepCanonicalTupleProject T i hi = p},
        value n q (x.1, x.2.val)
      let regular n q := ∑' p : J, if torusFirstStepImageTorusLarge T a p then 0 else fibre n q p
      let position n (q : TorusFirstStepImageRow Γ n) (j : Fin (n + 2)) :=
        -torusFirstStepModeQuotientEquiv T
          (Fin.cons (α := fun _ => HexCoord ⧸ Γ) 0 q.2 j)
      let weight n q := Real.exp (a₀ * Real.sqrt
        (finiteVolumeJetDiameter (torusFirstStepModePeriodLattice T) (position n q)))
      (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ENNReal.ofReal (weight n q *
        ‖torusFirstStepImagePhysicalBulkRow T y
          (movingFirstStepSignedKernel Q D L' M' r sites member) n q -
            (if Function.Injective (torusFirstStepImageRowGenerator T n q) then regular n q else 0)‖)) ≤
        ENNReal.ofReal (Real.exp (-c * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          (B * Real.exp (-rate * Real.rpow β (2 / 5)))) := by
  obtain ⟨u, v, B₁, b₁, hu, hv, hB₁, hb₁, hlarge⟩ :=
    lastMode_movingPhysicalBulkRow_diameterError_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C₀ r hr a haMax
  obtain ⟨w, B₂, b₂, hw, hB₂, hb₂, hcollision⟩ :=
    lastMode_movingPhysicalBulkRow_outputCollisionTail_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C₀ r hr
  let a₀ := min u w
  let K := (6 * A.shapeConstant)⁻¹
  let L₀ := Real.exp (w ^ 2 * K / (4 * (v * a)))
  refine ⟨a₀, w, L₀ * B₁ + B₂, min b₁ b₂, lt_min hu hw, hw, by positivity,
    lt_min hb₁ hb₂, ?_⟩
  filter_upwards [hlarge, hcollision, eventually_ge_atTop (0 : ℝ)] with β hlarge hcollision hβ₀
  intro L M hβ ξ hξ Q ι C D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y Γ value I J fibre regular position weight
  obtain ⟨hsum, hcollision⟩ := hcollision L M hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y
  specialize hlarge L M hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y
  let bulk n q := torusFirstStepImagePhysicalBulkRow T y
    (movingFirstStepSignedKernel Q D L M r sites member) n q
  let inj n q := Function.Injective (torusFirstStepImageRowGenerator T n q)
  let allLarge n q := Real.exp (u * Real.sqrt
    (finiteVolumeJetDiameter (torusFirstStepModePeriodLattice T) (position n q))) *
      ‖bulk n q - regular n q‖
  let collision n q p := if inj n q then 0 else value n q p
  let allCollision n q := ∑' p, ENNReal.ofReal (Real.exp (w * Real.sqrt
    (finiteVolumeJetDiameter (torusFirstStepModePeriodLattice T) (position n q))) *
      ‖collision n q p‖)
  have hpoint (n : ℕ) (q : TorusFirstStepImageRow Γ n) :
      ENNReal.ofReal (weight n q * ‖bulk n q - (if inj n q then regular n q else 0)‖) ≤
      ENNReal.ofReal (allLarge n q) + allCollision n q := by
    by_cases h : inj n q
    · rw [ite_eq_left h]
      refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left u w) (Real.sqrt_nonneg _))
    · rw [ite_eq_right h, sub_zero]
      refine le_trans ?_ (le_add_left le_rfl)
      have hf : bulk n q = ∑' p, value n q p :=
        lastMode_movingPhysicalBulkRow_eq_tsum_of_summable Q L M D member r sites T y n q (hsum n q)
      have hweight : weight n q ≤ Real.exp (w * Real.sqrt
          (finiteVolumeJetDiameter (torusFirstStepModePeriodLattice T) (position n q))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right u w) (Real.sqrt_nonneg _))
      change _ ≤ allCollision n q
      simp only [allCollision, collision, ite_eq_right h, ENNReal.ofReal_mul (Real.exp_nonneg _),
        ENNReal.tsum_mul_left, ofReal_norm]
      rw [hf, ENNReal.ofReal_mul (Real.exp_nonneg _), ofReal_norm]
      exact mul_le_mul (ENNReal.ofReal_le_ofReal hweight) enorm_tsum_le_tsum_enorm bot_le bot_le
  have hN : 0 ≤ (T.scale : ℝ) := by positivity
  have hshape := A.shapeConstant_pos
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let decay := Real.exp (-w * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
  have hdecay : Real.exp (-v * (a * (T.scale : ℝ))) ≤ L₀ * decay := by
    have h := torusFirstStep_windingRate_mul_sizeReserve_le w (v * a) K
      ((T.scale : ℝ) / (6 * A.shapeConstant)) T.scale hw.le (mul_pos hv ha) hK hN
      (by positivity) (by dsimp [K]; rw [div_eq_mul_inv, mul_comm])
    rw [show -v * (a * (T.scale : ℝ)) = -(v * a * (T.scale : ℝ)) by ring]
    calc
      _ ≤ L₀ / Real.exp (w * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) := by
        apply (le_div_iff₀ (Real.exp_pos _)).mpr
        rw [mul_comm]
        exact h
      _ = L₀ * decay := by simp only [div_eq_mul_inv, ← Real.exp_neg, decay, neg_mul]
  let δ b := Real.exp (-b * Real.rpow β (2 / 5))
  have hδ {b : ℝ} (hb : min b₁ b₂ ≤ b) : δ b ≤ δ (min b₁ b₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb) (Real.rpow_nonneg hβ₀ _))
  have hsumPoint : (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q,
      ENNReal.ofReal (weight n q * ‖bulk n q - (if inj n q then regular n q else 0)‖)) ≤
        (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ENNReal.ofReal (allLarge n q)) +
        (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, allCollision n q) := by
    refine (ENNReal.tsum_le_tsum fun n => mul_le_mul_of_nonneg_left
      (ENNReal.tsum_le_tsum (hpoint n)) bot_le).trans_eq ?_
    simp only [ENNReal.tsum_add, mul_add]
  refine hsumPoint.trans ((add_le_add hlarge hcollision).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (L₀ * decay) * (B₁ * δ (min b₁ b₂)) + decay * (B₂ * δ (min b₁ b₂)) :=
      add_le_add (mul_le_mul hdecay
        (mul_le_mul_of_nonneg_left (hδ (min_le_left _ _)) hB₁.le) (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hδ (min_le_right _ _)) hB₂.le)
          (Real.exp_nonneg _))
    _ = _ := by ring

/-- Restrict the periodized bulk interaction to regular input tuples and
injective quotient output words. The discarded large patterns and
colliding output words cost a single diameter-weighted finite-size error
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPhysicalBulkRow_regularInjectiveError_uniform_of_pressureFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤
      pressure / 32)
    (a : ℝ) (ha : 0 < a) (haMax : a ≤ (18 * A.shapeConstant)⁻¹) :
    ∃ (a₀ c B rate : ℝ),
      0 < a₀ ∧ 0 < c ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (L' : ℕ+) (M' : Dimers.PlaneHoneycombMatching),
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        {ι : Type*} (D : FirstStepFamilyData ι C), pressure ≤ freeDimerPressure D.weights →
      ∀ (member : ι) (sites : ℕ ≃ HexCoord)
        (T : RGTorusShape) (_hT : T ∈ A.tori) (y : Fin 3 → ℂ),
      let Γ := rgPeriodLattice T.basis
      let value n (q : TorusFirstStepImageRow Γ n) :=
        lastMode_movingBulkRowTerm Q L' M' D member r sites T y n q
      let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
      let J := FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
      let fibre n q (p : J) := ∑' x : (Fin (n + 1) → Γ) ×
          {i : I // ∃ hi, torusFirstStepCanonicalTupleProject T i hi = p},
        value n q (x.1, x.2.val)
      let regular n q := ∑' p : J, if torusFirstStepImageTorusLarge T a p then 0 else fibre n q p
      let position n (q : TorusFirstStepImageRow Γ n) (j : Fin (n + 2)) :=
        -torusFirstStepModeQuotientEquiv T
          (Fin.cons (α := fun _ => HexCoord ⧸ Γ) 0 q.2 j)
      let weight n q := Real.exp (a₀ * Real.sqrt
        (finiteVolumeJetDiameter (torusFirstStepModePeriodLattice T) (position n q)))
      (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ENNReal.ofReal (weight n q *
        ‖torusFirstStepImagePhysicalBulkRow T y
          (movingFirstStepSignedKernel Q D L' M' r sites member) n q -
            (if Function.Injective (torusFirstStepImageRowGenerator T n q) then regular n q else 0)‖)) ≤
        ENNReal.ofReal (Real.exp (-c * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          (B * Real.exp (-rate * Real.rpow β (2 / 5)))) := by
  obtain ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, H⟩ :=
    lastMode_movingPhysicalBulkRow_regularInjectiveError_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C r hr a ha haMax
  refine ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, ?_⟩
  filter_upwards [H] with β H
  intro L M hβ ξ hξ Q ι D hpressure
  exact H L M hβ ξ hξ Q D hpressure le_rfl rfl rfl rfl rfl rfl hsmall

/-- Restrict the periodized bulk interaction to regular input tuples and
injective quotient output words. The discarded large patterns and
colliding output words cost a single diameter-weighted finite-size error
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPhysicalBulkRow_regularInjectiveError_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (r : ℝ) (hr : 0 ≤ r)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤
      freeDimerPressure D.weights / 32)
    (a : ℝ) (ha : 0 < a) (haMax : a ≤ (18 * A.shapeConstant)⁻¹) :
    ∃ (a₀ c B rate : ℝ),
      0 < a₀ ∧ 0 < c ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (L' : ℕ+) (M' : Dimers.PlaneHoneycombMatching),
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) (member : ι) (sites : ℕ ≃ HexCoord)
        (T : RGTorusShape) (_hT : T ∈ A.tori) (y : Fin 3 → ℂ),
      let Γ := rgPeriodLattice T.basis
      let value n (q : TorusFirstStepImageRow Γ n) :=
        lastMode_movingBulkRowTerm Q L' M' D member r sites T y n q
      let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
      let J := FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
      let fibre n q (p : J) := ∑' x : (Fin (n + 1) → Γ) ×
          {i : I // ∃ hi, torusFirstStepCanonicalTupleProject T i hi = p},
        value n q (x.1, x.2.val)
      let regular n q := ∑' p : J, if torusFirstStepImageTorusLarge T a p then 0 else fibre n q p
      let position n (q : TorusFirstStepImageRow Γ n) (j : Fin (n + 2)) :=
        -torusFirstStepModeQuotientEquiv T
          (Fin.cons (α := fun _ => HexCoord ⧸ Γ) 0 q.2 j)
      let weight n q := Real.exp (a₀ * Real.sqrt
        (finiteVolumeJetDiameter (torusFirstStepModePeriodLattice T) (position n q)))
      (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ENNReal.ofReal (weight n q *
        ‖torusFirstStepImagePhysicalBulkRow T y
          (movingFirstStepSignedKernel Q D L' M' r sites member) n q -
            (if Function.Injective (torusFirstStepImageRowGenerator T n q) then regular n q else 0)‖)) ≤
        ENNReal.ofReal (Real.exp (-c * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          (B * Real.exp (-rate * Real.rpow β (2 / 5)))) := by
  obtain ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, hbound⟩ :=
    lastMode_movingPhysicalBulkRow_regularInjectiveError_uniform_of_pressureFloor A hexistence hparity
      (freeDimerPressure D.weights) (fatPatternPositivePressure D.weights).2 C r hr hsmall a ha haMax
  exact ⟨a₀, c, B, rate, ha₀, hc, hB, hrate,
    hbound.mono fun _ h L M hβ ξ hξ Q => h L M hβ ξ hξ Q D le_rfl⟩

end TiltedIsing.Impl.Transfer
