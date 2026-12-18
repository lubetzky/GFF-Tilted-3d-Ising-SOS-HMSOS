-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkExceptional
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkFibre
import Mathlib.Tactic

/-! # Uniform exceptional tail for the moving planar comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal

/-- The actual periodized moving kernel splits into regular torus fibres
and a tail at the common initial size threshold.
The absolute exceptional mass, summed over relative output words with their
ordering factorials, retains both the temperature rate and the finite-size
rate (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The constants are uniform for the recorded cutoff above the fixed positive
floor with shared row and exterior bounds. -/
theorem lastMode_movingPhysicalBulkRow_tail_uniform_of_cutoffFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (a : ℝ) (ha : a ≤ (18 * A.shapeConstant)⁻¹) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (c B rate : ℝ),
      0 < c ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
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
        (T : RGTorusShape) (hT : T ∈ A.tori) (y : Fin 3 → ℂ),
      let Γ := rgPeriodLattice T.basis
      let value n (q : TorusFirstStepImageRow Γ n) :=
        lastMode_movingBulkRowTerm Q L (matching D.weights) D member r sites T y n q
      let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
      let J := FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
      let fibre n q (p : J) := ∑' x : (Fin (n + 1) → Γ) ×
          {i : I // ∃ hi, torusFirstStepCanonicalTupleProject T i hi = p},
        value n q (x.1, x.2.val)
      let big n q p := if torusFirstStepImageBulkLarge T a p then value n q p else 0
      (∀ n q, torusFirstStepImagePhysicalBulkRow T y
        (movingFirstStepSignedKernel Q D L (matching D.weights) r sites member) n q =
          (∑' p : J, if torusFirstStepImageTorusLarge T a p then 0 else fibre n q p) +
            ∑' p, big n q p) ∧
      (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' p, ENNReal.ofReal ‖big n q p‖) ≤
        ENNReal.ofReal (Real.exp (-c * (a * (T.scale : ℝ))) *
          (B * Real.exp (-rate * Real.rpow β (2 / 5)))) := by
  obtain ⟨L, matching, b, B, rate, hb, hB, hrate, hmark⟩ :=
    lastMode_movingPlanarMarked_sizeMoment_uniform_of_cutoffFloor A hexistence hparity pressure hp C₀ r hr
  refine ⟨L, matching, 12 * b, 4 * B, rate, by positivity, by positivity, hrate, ?_⟩
  filter_upwards [hmark] with β hmark
  intro hβ ξ hξ Q ι C D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y Γ value I J fibre big
  let M := matching D.weights
  let δ := ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5)))
  let budget (S : Finset FieldOccurrence) := ∑' i : I, ENNReal.ofReal
    (Real.exp (12 * b * firstSourceTupleSize i) *
      ‖movingFirstStepSignedGlobalCoefficient Q L M D member r sites i S‖)
  let m n q (p : (Fin (n + 1) → Γ) × I) :=
    Real.exp (12 * b * firstSourceTupleSize p.2) * ‖value n q p‖
  have hroot (α : Fin 4) : (∑' S : Finset FieldOccurrence,
      if (α, 0) ∈ S then budget S else 0) ≤ δ := by
    apply lastMode_movingSignedGlobal_rootedReserve_le_of_windows Q L M D member r sites b (12 * b) hb.le
    intro n root
    have hout : (fun j => ((firstTreeWindowOutput sites n j).1,
        firstTreeOutputCoordinate (firstTreeWindowSite sites n) j)) = firstTreeWindowOutput sites n :=
      funext fun j => Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
    simpa only [hout, δ] using hmark hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member n (firstTreeWindowSite sites n)
      (sites.injective.comp Fin.val_injective) (fun j => (firstTreeWindowOutput sites n j).1) root
  have hmass : (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' p, ENNReal.ofReal (m n q p)) ≤
      4 * δ := by
    have h := lastMode_movingBulkRow_degreeMass_le Q L M D member r sites T y (12 * b) (fun _ => 1)
    simp only [one_mul] at h
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · refine tsum_congr fun n => congrArg (((n + 2).factorial : ℝ≥0∞)⁻¹ * ·) ?_
      refine tsum_congr fun q => ?_
      exact ENNReal.tsum_prod'
    · change (∑' S : Finset FieldOccurrence, ∑' α : Fin 4, if (α, 0) ∈ S then budget S else 0) ≤ 4 * δ
      rw [ENNReal.tsum_comm]
      exact (ENNReal.tsum_le_tsum hroot).trans_eq (by simp [tsum_fintype, nsmul_eq_mul])
  constructor
  · intro n q
    have hdegree : ((n + 2).factorial : ℝ≥0∞)⁻¹ *
        (∑' q, ∑' p, ENNReal.ofReal (m n q p)) ≤ 4 * δ := (ENNReal.le_tsum (f := fun n =>
          ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' p, ENNReal.ofReal (m n q p)) n).trans hmass
    have hinv : ((n + 2).factorial : ℝ≥0∞)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hrows : (∑' q, ∑' p, ENNReal.ofReal (m n q p)) ≠ ⊤ := by
      intro ht
      rw [ht, ENNReal.mul_top hinv] at hdegree
      exact (not_le_of_gt (lt_top_iff_ne_top.mpr
        (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top))) hdegree
    have hs : Summable (m n q) := by
      have hq := ne_top_of_le_ne_top hrows (ENNReal.le_tsum (f := fun q => ∑' p, ENNReal.ofReal (m n q p)) q)
      have heq : (fun p => (ENNReal.ofReal (m n q p)).toReal) = m n q :=
        funext fun p => ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      rw [← heq]
      exact ENNReal.summable_toReal hq
    have hvalue : Summable (fun p => ‖value n q p‖) :=
      hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun p =>
        le_mul_of_one_le_left (norm_nonneg _)
          (Real.one_le_exp (mul_nonneg (by positivity) (Nat.cast_nonneg _)))
    have hsplit := (lastMode_movingPhysicalBulkRow_split_of_sizeMoment Q L M D member r sites T y n q
      a (12 * b) (by positivity) hs).1
    have hfibre := (lastMode_movingPhysicalBulkRegular_eq_tsum_torusTuples_of_summable
      Q L M sites D member r T hT y n q a ha hvalue.of_norm).2
    exact hsplit.trans (congrArg (· + ∑' p, big n q p) hfibre)
  · let d := Real.exp (-(12 * b) * (a * (T.scale : ℝ)))
    have hpoint n q p : ‖big n q p‖ ≤ d * m n q p := by
      dsimp only [big, d, m]
      split_ifs with h
      · rw [← mul_assoc, ← Real.exp_add]
        exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by
          have hh := torusFirstStep_exceptionalBulk_size p.2 (a * (T.scale : ℝ)) h
          linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 12 * b by positivity)]))
      · rw [norm_zero]
        positivity
    calc
      _ ≤ ∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' p,
          ENNReal.ofReal d * ENNReal.ofReal (m n q p) := by
        apply ENNReal.tsum_le_tsum
        intro n
        apply mul_le_mul_of_nonneg_left _ bot_le
        apply ENNReal.tsum_le_tsum
        intro q
        apply ENNReal.tsum_le_tsum
        intro p
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hpoint n q p)
      _ = ENNReal.ofReal d * (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ *
          ∑' q, ∑' p, ENNReal.ofReal (m n q p)) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun n => ?_
        simp only [ENNReal.tsum_mul_left]
        rw [mul_left_comm]
      _ ≤ ENNReal.ofReal d * (4 * δ) := mul_le_mul_of_nonneg_left hmass bot_le
      _ = _ := by
        dsimp only [δ, d]
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        congr 1
        ring

/-- The actual periodized moving kernel splits into regular torus fibres
and a tail at the common initial size threshold.
The absolute exceptional mass, summed over relative output words with their
ordering factorials, retains both the temperature rate and the finite-size
rate (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPhysicalBulkRow_tail_uniform_of_pressureFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤
      pressure / 32)
    (a : ℝ) (ha : a ≤ (18 * A.shapeConstant)⁻¹) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (c B rate : ℝ),
      0 < c ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        {ι : Type*} (D : FirstStepFamilyData ι C), pressure ≤ freeDimerPressure D.weights →
      ∀ (member : ι) (sites : ℕ ≃ HexCoord)
        (T : RGTorusShape) (hT : T ∈ A.tori) (y : Fin 3 → ℂ),
      let Γ := rgPeriodLattice T.basis
      let value n (q : TorusFirstStepImageRow Γ n) :=
        lastMode_movingBulkRowTerm Q L (matching D.weights) D member r sites T y n q
      let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
      let J := FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
      let fibre n q (p : J) := ∑' x : (Fin (n + 1) → Γ) ×
          {i : I // ∃ hi, torusFirstStepCanonicalTupleProject T i hi = p},
        value n q (x.1, x.2.val)
      let big n q p := if torusFirstStepImageBulkLarge T a p then value n q p else 0
      (∀ n q, torusFirstStepImagePhysicalBulkRow T y
        (movingFirstStepSignedKernel Q D L (matching D.weights) r sites member) n q =
          (∑' p : J, if torusFirstStepImageTorusLarge T a p then 0 else fibre n q p) +
            ∑' p, big n q p) ∧
      (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' p, ENNReal.ofReal ‖big n q p‖) ≤
        ENNReal.ofReal (Real.exp (-c * (a * (T.scale : ℝ))) *
          (B * Real.exp (-rate * Real.rpow β (2 / 5)))) := by
  obtain ⟨L, matching, c, B, rate, hc, hB, hrate, H⟩ :=
    lastMode_movingPhysicalBulkRow_tail_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C r hr a ha
  refine ⟨L, matching, c, B, rate, hc, hB, hrate, ?_⟩
  filter_upwards [H] with β H
  intro hβ ξ hξ Q ι D hpressure
  exact H hβ ξ hξ Q D hpressure le_rfl rfl rfl rfl rfl rfl hsmall

/-- The actual periodized moving kernel splits into regular torus fibres
and a tail at the common initial size threshold.
The absolute exceptional mass, summed over relative output words with their
ordering factorials, retains both the temperature rate and the finite-size
rate (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPhysicalBulkRow_tail_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (r : ℝ) (hr : 0 ≤ r)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤
      freeDimerPressure D.weights / 32)
    (a : ℝ) (ha : a ≤ (18 * A.shapeConstant)⁻¹) :
    ∃ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c B rate : ℝ),
      0 < c ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) (member : ι) (sites : ℕ ≃ HexCoord)
        (T : RGTorusShape) (hT : T ∈ A.tori) (y : Fin 3 → ℂ),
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
  obtain ⟨L, matching, c, B, rate, hc, hB, hrate, hbound⟩ :=
    lastMode_movingPhysicalBulkRow_tail_uniform_of_pressureFloor A hexistence hparity
      (freeDimerPressure D.weights) (fatPatternPositivePressure D.weights).2 C r hr hsmall a ha
  exact ⟨L, matching D.weights, c, B, rate, hc, hB, hrate,
    hbound.mono fun _ h hβ ξ hξ Q => h hβ ξ hξ Q D le_rfl⟩

end TiltedIsing.Impl.Transfer
