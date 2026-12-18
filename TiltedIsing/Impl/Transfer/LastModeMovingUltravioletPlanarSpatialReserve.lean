-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalPlanarChart
public import TiltedIsing.Impl.Transfer.LastModeF54SampledTrimSpatialReserve
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalPlanarChart
import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseProduct
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointDiameter
import TiltedIsing.Impl.RG.InfraredExternalCutoffProfile
import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
import TiltedIsing.Impl.RG.TorusFirstStepImageMIAssembly
import Mathlib.Tactic

/-! # The spatial reserve on the physical planar image -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal Topology

/-- The exceptional moving planar bulk row with both the spatial output
weight and the initial-size reserve (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The constants are uniform for the recorded cutoff above the fixed positive
floor with shared row and exterior bounds. -/
theorem lastMode_movingPhysicalBulkRow_spatialTail_with_spatialReserve
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (a : ℝ) :
    ∃ (a₀ c B rate : ℝ),
      0 < a₀ ∧ 0 < c ∧ 0 < B ∧ 0 < rate ∧ a₀ = lastMode_planarSpatialReserve pressure C₀ ∧ ∀ᶠ β : ℝ in atTop,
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
        (T : RGTorusShape) (hT : T ∈ A.tori) (y : Fin 3 → ℂ),
      let Γ := rgPeriodLattice T.basis
      let value n (q : TorusFirstStepImageRow Γ n) :=
        lastMode_movingBulkRowTerm Q L' M' D member r sites T y n q
      let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
      let row (n : ℕ) (q : TorusFirstStepImageRow Γ n) (γ : Fin (n + 1) → Γ) :=
        let x : Fin (n + 2) → HexCoord :=
          Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, γ))
        fun j => torusFirstStepImageOutputOccurrence (x j, q.1 j)
      let weight n q γ := Real.exp (a₀ * anchoredTreeLength (Finset.univ.image (row n q γ)))
      let big n q (p : (Fin (n + 1) → Γ) × I) :=
        if torusFirstStepImageBulkLarge T a p then value n q p else 0
      (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' p,
        ENNReal.ofReal (weight n q p.1 * ‖big n q p‖)) ≤
        ENNReal.ofReal (Real.exp (-c * (a * (T.scale : ℝ))) *
          (B * Real.exp (-rate * Real.rpow β (2 / 5)))) := by
  obtain ⟨L, matching, b, B, rate, hb, hB, hrate, hReserve, hmark⟩ :=
    lastMode_movingPlanarMarked_sizeMoment_with_spatialReserve A hexistence hparity pressure hp C₀ r hr
  refine ⟨b, 12 * b, 4 * B, rate, hb, by positivity, by positivity, hrate, hReserve, ?_⟩
  filter_upwards [hmark] with β hmark
  intro L' M' hβ ξ hξ Q ι C D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y Γ value I row weight big
  let M := matching D.weights
  have hvalue n q : value n q = lastMode_movingBulkRowTerm Q L M D member r sites T y n q := by
    exact lastMode_movingBulkRowTerm_eq_of_patchChoice Q L' L M' M D member r sites T y n q
  let δ := ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5)))
  let budget (S : Finset FieldOccurrence) := ∑' i : I, ENNReal.ofReal
    (Real.exp (12 * b * firstSourceTupleSize i) *
      (‖movingFirstStepSignedGlobalCoefficient Q L M D member r sites i S‖ *
        Real.exp (b * anchoredTreeLength S)))
  let m n q (p : (Fin (n + 1) → Γ) × I) :=
    weight n q p.1 * Real.exp (12 * b * firstSourceTupleSize p.2) * ‖value n q p‖
  have hroot (α : Fin 4) : (∑' S : Finset FieldOccurrence,
      if (α, 0) ∈ S then budget S else 0) ≤ δ := by
    apply lastMode_movingSignedGlobal_rootedSpatialReserve_le_of_windows Q L M D member r sites b (12 * b)
    intro n root
    have hout : (fun j => ((firstTreeWindowOutput sites n j).1,
        firstTreeOutputCoordinate (firstTreeWindowSite sites n) j)) = firstTreeWindowOutput sites n :=
      funext fun j => Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
    simpa only [hout, δ] using hmark hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member n (firstTreeWindowSite sites n)
      (sites.injective.comp Fin.val_injective) (fun j => (firstTreeWindowOutput sites n j).1) root
  have hmass : (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' p, ENNReal.ofReal (m n q p)) ≤
      4 * δ := by
    have h := lastMode_movingBulkRow_degreeMass_le Q L M D member r sites T y (12 * b)
      (fun S => Real.exp (b * anchoredTreeLength S))
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · refine tsum_congr fun n => congrArg (((n + 2).factorial : ℝ≥0∞)⁻¹ * ·) ?_
      refine tsum_congr fun q => ?_
      rw [ENNReal.tsum_prod']
      simp only [m, hvalue, weight]
      rfl
    · have hbudget (S : Finset FieldOccurrence) :
          (∑' i : I, ENNReal.ofReal (Real.exp (b * anchoredTreeLength S) *
            Real.exp (12 * b * firstSourceTupleSize i) *
            ‖movingFirstStepSignedGlobalCoefficient Q L M D member r sites i S‖)) = budget S := by
        apply tsum_congr
        intro i
        congr 1
        ring
      rw [ENNReal.tsum_comm]
      calc
        _ ≤ ∑' _α : Fin 4, δ := by
          apply ENNReal.tsum_le_tsum
          intro α
          refine le_trans ?_ (hroot α)
          apply ENNReal.tsum_le_tsum
          intro S
          split_ifs
          · exact (hbudget S).le
          · exact le_rfl
        _ = _ := by simp [tsum_fintype, nsmul_eq_mul]
  let d := Real.exp (-(12 * b) * (a * (T.scale : ℝ)))
  have hpoint n q p : weight n q p.1 * ‖big n q p‖ ≤ d * m n q p := by
    dsimp only [big, d, m]
    split_ifs with h
    · have he : 1 ≤ Real.exp (-(12 * b) * (a * (T.scale : ℝ))) *
          Real.exp (12 * b * firstSourceTupleSize p.2) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        have hh := torusFirstStep_exceptionalBulk_size p.2 (a * (T.scale : ℝ)) h
        linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 12 * b by positivity)]
      calc
        _ ≤ weight n q p.1 * ((_ * _) * ‖value n q p‖) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) he) (Real.exp_nonneg _)
        _ = _ := by ring
    · rw [norm_zero, mul_zero]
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

/-- The exceptional planar part of the physical bulk row has a single
diameter weight in the reflected reciprocal coordinates. The same bound
covers every packing and every lifted representative (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The constants are uniform for the recorded cutoff above the fixed positive
floor with shared row and exterior bounds. -/
theorem lastMode_movingPhysicalBulkRow_diameterTail_with_spatialReserve
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (a : ℝ) :
    ∃ (a₀ c B rate : ℝ),
      0 < a₀ ∧ 0 < c ∧ 0 < B ∧ 0 < rate ∧ a₀ = lastMode_planarSpatialReserve pressure C₀ ∧ ∀ᶠ β : ℝ in atTop,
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
        (T : RGTorusShape) (hT : T ∈ A.tori) (y : Fin 3 → ℂ),
      let Γ := rgPeriodLattice T.basis
      let value n (q : TorusFirstStepImageRow Γ n) :=
        lastMode_movingBulkRowTerm Q L' M' D member r sites T y n q
      let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
      let position n (q : TorusFirstStepImageRow Γ n) (j : Fin (n + 2)) :=
        -torusFirstStepModeQuotientEquiv T
          (Fin.cons (α := fun _ => HexCoord ⧸ Γ) 0 q.2 j)
      let weight n q := Real.exp (a₀ * Real.sqrt
        (finiteVolumeJetDiameter (torusFirstStepModePeriodLattice T) (position n q)))
      let big n q (p : (Fin (n + 1) → Γ) × I) :=
        if torusFirstStepImageBulkLarge T a p then value n q p else 0
      (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' p,
        ENNReal.ofReal (weight n q * ‖big n q p‖)) ≤
        ENNReal.ofReal (Real.exp (-c * (a * (T.scale : ℝ))) *
          (B * Real.exp (-rate * Real.rpow β (2 / 5)))) := by
  obtain ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, hReserve, htail⟩ :=
    lastMode_movingPhysicalBulkRow_spatialTail_with_spatialReserve
      A hexistence hparity pressure hp C₀ r hr a
  refine ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, hReserve, ?_⟩
  filter_upwards [htail] with β htail
  intro L M hβ ξ hξ Q ι C D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y Γ value I position weight big
  refine le_trans ?_ (htail L M hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y)
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply ENNReal.tsum_le_tsum
  intro q
  apply ENNReal.tsum_le_tsum
  intro p
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  let x : Fin (n + 2) → HexCoord :=
    Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, p.1))
  let v j := torusFirstStepImageOutputOccurrence (x j, q.1 j)
  have hv : (fun j => ((v j).2 : HexCoord ⧸ torusFirstStepModePeriodLattice T)) = position n q := by
    funext j
    have hquot := torusFirstStep_legLift_quotient T n q p.1 j
    change (x j : HexCoord ⧸ Γ) = _ at hquot
    dsimp only [position]
    rw [← hquot]
    change QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)
      (torusFirstStepModeCoordinates (-(x j))) =
        -QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)
          (torusFirstStepModeCoordinates (x j))
    rw [map_neg, map_neg]
  have h := lastMode_liftedOutputDiameter_weight_le (torusFirstStepModePeriodLattice T) v a₀ ha₀.le
  rw [hv] at h
  exact h

/-- Omitting the exceptional input tuples from the signed periodized bulk
row gives a diameter-weighted error on the regular torus tuple carrier
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The constants are uniform for the recorded cutoff above the fixed positive
floor with shared row and exterior bounds. -/
theorem lastMode_movingPhysicalBulkRow_diameterError_with_spatialReserve
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (a : ℝ) (ha : a ≤ (18 * A.shapeConstant)⁻¹) :
    ∃ (a₀ c B rate : ℝ),
      0 < a₀ ∧ 0 < c ∧ 0 < B ∧ 0 < rate ∧ a₀ = lastMode_planarSpatialReserve pressure C₀ ∧ ∀ᶠ β : ℝ in atTop,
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
        (T : RGTorusShape) (hT : T ∈ A.tori) (y : Fin 3 → ℂ),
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
          (movingFirstStepSignedKernel Q D L' M' r sites member) n q - regular n q‖)) ≤
        ENNReal.ofReal (Real.exp (-c * (a * (T.scale : ℝ))) *
          (B * Real.exp (-rate * Real.rpow β (2 / 5)))) := by
  obtain ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, hReserve, htail⟩ :=
    lastMode_movingPhysicalBulkRow_diameterTail_with_spatialReserve
      A hexistence hparity pressure hp C₀ r hr a
  obtain ⟨_, _, _, _, _, _, hsplit⟩ :=
    lastMode_movingPhysicalBulkRow_tail_for_any_packing_uniform_of_cutoffFloor A hexistence hparity pressure hp C₀ r hr a ha
  refine ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, hReserve, ?_⟩
  filter_upwards [htail, hsplit] with β htail hsplit
  intro L M hβ ξ hξ Q ι C D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y Γ value I J fibre regular position weight
  refine le_trans ?_ (htail L M hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y)
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply ENNReal.tsum_le_tsum
  intro q
  let big (p : (Fin (n + 1) → Γ) × I) := if torusFirstStepImageBulkLarge T a p then value n q p else 0
  have he : torusFirstStepImagePhysicalBulkRow T y
        (movingFirstStepSignedKernel Q D L M r sites member) n q =
      regular n q + ∑' p, big p :=
    (hsplit L M hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y).1 n q
  rw [he, add_sub_cancel_left]
  dsimp only [weight]
  simp only [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.tsum_mul_left, ofReal_norm]
  exact mul_le_mul_of_nonneg_left (enorm_tsum_le_tsum_enorm (f := big)) bot_le

set_option backward.isDefEq.respectTransparency false in
/-- Sum the full physical bulk row over noninjective projected outputs. Half
of the planar spatial reserve pays for the diameter weight and the other
half pays for the period crossed by a surviving lift. The bound covers
every input tuple. Its rate and threshold are shared over all first-step
data above the given pressure floor (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The constants are uniform for the recorded cutoff above the fixed positive
floor with shared row and exterior bounds. -/
theorem lastMode_movingPhysicalBulkRow_outputCollisionTail_with_spatialReserve
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ (a B rate : ℝ), 0 < a ∧ 0 < B ∧ 0 < rate ∧ a = lastMode_planarSpatialReserve pressure C₀ / 2 ∧ ∀ᶠ β : ℝ in atTop,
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
      let weight n (q : TorusFirstStepImageRow Γ n) := Real.exp (a * Real.sqrt
        (finiteVolumeJetDiameter (torusFirstStepModePeriodLattice T)
          (fun j => -torusFirstStepModeQuotientEquiv T
            (Fin.cons (α := fun _ => HexCoord ⧸ Γ) 0 q.2 j))))
      let colliding n (q : TorusFirstStepImageRow Γ n) (p : (Fin (n + 1) → Γ) × I) :=
        if Function.Injective (torusFirstStepImageRowGenerator T n q) then 0
        else value n q p
      (∀ n q, Summable fun p => ‖value n q p‖) ∧
      (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' p,
        ENNReal.ofReal (weight n q * ‖colliding n q p‖)) ≤
        ENNReal.ofReal (Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          (B * Real.exp (-rate * Real.rpow β (2 / 5)))) := by
  obtain ⟨L, matching, b, B, rate, hb, hB, hrate, hReserve, hmark⟩ :=
    lastMode_movingPlanarMarked_sizeMoment_with_spatialReserve A hexistence hparity
      pressure hp C₀ r hr
  refine ⟨b / 2, 4 * B, rate, by positivity, by positivity, hrate, by rw [hReserve], ?_⟩
  filter_upwards [hmark] with β hmark
  intro L' M' hβ ξ hξ Q ι C D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y Γ value I weight colliding
  let M := matching D.weights
  let row (n : ℕ) (q : TorusFirstStepImageRow Γ n) (γ : Fin (n + 1) → Γ) :=
    let x : Fin (n + 2) → HexCoord :=
      Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, γ))
    fun j => torusFirstStepImageOutputOccurrence (x j, q.1 j)
  have hvalue n q : value n q = lastMode_movingBulkRowTerm Q L M D member r sites T y n q := by
    exact lastMode_movingBulkRowTerm_eq_of_patchChoice Q L' L M' M D member r sites T y n q
  let δ := ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5)))
  let budget (S : Finset FieldOccurrence) := ∑' i : I, ENNReal.ofReal
    (Real.exp (12 * b * firstSourceTupleSize i) *
      (‖movingFirstStepSignedGlobalCoefficient Q L M D member r sites i S‖ *
        Real.exp (b * anchoredTreeLength S)))
  let m n q (p : (Fin (n + 1) → Γ) × I) :=
    Real.exp (b * anchoredTreeLength (Finset.univ.image (row n q p.1))) * Real.exp (12 * b * firstSourceTupleSize p.2) * ‖value n q p‖
  have hroot (α : Fin 4) : (∑' S : Finset FieldOccurrence,
      if (α, 0) ∈ S then budget S else 0) ≤ δ := by
    apply lastMode_movingSignedGlobal_rootedSpatialReserve_le_of_windows Q L M D member r sites b (12 * b)
    intro n root
    have hout : (fun j => ((firstTreeWindowOutput sites n j).1,
        firstTreeOutputCoordinate (firstTreeWindowSite sites n) j)) = firstTreeWindowOutput sites n :=
      funext fun j => Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
    simpa only [hout, δ] using hmark hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member n (firstTreeWindowSite sites n)
      (sites.injective.comp Fin.val_injective) (fun j => (firstTreeWindowOutput sites n j).1) root
  have hmass : (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' p, ENNReal.ofReal (m n q p)) ≤
      4 * δ := by
    have h := lastMode_movingBulkRow_degreeMass_le Q L M D member r sites T y (12 * b)
      (fun S => Real.exp (b * anchoredTreeLength S))
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · refine tsum_congr fun n => congrArg (((n + 2).factorial : ℝ≥0∞)⁻¹ * ·) ?_
      refine tsum_congr fun q => ?_
      rw [ENNReal.tsum_prod']
      simp only [m, hvalue]
      rfl
    · have hbudget (S : Finset FieldOccurrence) :
          (∑' i : I, ENNReal.ofReal (Real.exp (b * anchoredTreeLength S) *
            Real.exp (12 * b * firstSourceTupleSize i) *
            ‖movingFirstStepSignedGlobalCoefficient Q L M D member r sites i S‖)) = budget S := by
        apply tsum_congr
        intro i
        congr 1
        ring
      rw [ENNReal.tsum_comm]
      calc
        _ ≤ ∑' _α : Fin 4, δ := by
          apply ENNReal.tsum_le_tsum
          intro α
          refine le_trans ?_ (hroot α)
          apply ENNReal.tsum_le_tsum
          intro S
          split_ifs
          · exact (hbudget S).le
          · exact le_rfl
        _ = _ := by simp [tsum_fintype, nsmul_eq_mul]
  constructor
  · intro n q
    have hdegree : ((n + 2).factorial : ℝ≥0∞)⁻¹ *
        (∑' q, ∑' p, ENNReal.ofReal (m n q p)) ≤ 4 * δ :=
      (ENNReal.le_tsum (f := fun n =>
        ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' p, ENNReal.ofReal (m n q p)) n).trans hmass
    have hinv : ((n + 2).factorial : ℝ≥0∞)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hrows : (∑' q, ∑' p, ENNReal.ofReal (m n q p)) ≠ ⊤ := by
      intro ht
      rw [ht, ENNReal.mul_top hinv] at hdegree
      exact (not_le_of_gt (lt_top_iff_ne_top.mpr
        (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top))) hdegree
    have hq := ne_top_of_le_ne_top hrows (ENNReal.le_tsum (f := fun q => ∑' p, ENNReal.ofReal (m n q p)) q)
    have hnonneg (p) : 0 ≤ m n q p := by unfold m; positivity
    have hs : Summable (m n q) := by
      rw [← show (fun p => (ENNReal.ofReal (m n q p)).toReal) = m n q from
        funext fun p => ENNReal.toReal_ofReal (hnonneg p)]
      exact ENNReal.summable_toReal hq
    apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    have hℓ : 0 ≤ anchoredTreeLength (Finset.univ.image (row n q p.1)) := by
      let v := row n q p.1
      have hmem : v 0 ∈ Finset.univ.image v := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      simpa only [initialEndpoint_stretchedDistance, sub_self, norm_zero, Real.sqrt_zero] using
        initialEndpoint_stretchedDistance_le_support _ _ _ hmem hmem
    unfold m
    apply le_mul_of_one_le_left (norm_nonneg _)
    rw [← Real.exp_add]
    exact Real.one_le_exp (by positivity)
  · let a := b / 2
    let d := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    have hpoint n q p : weight n q * ‖colliding n q p‖ ≤ d * m n q p := by
      dsimp only [colliding]
      split_ifs with hq
      · unfold d m
        simp only [norm_zero, mul_zero]
        positivity
      let v := row n q p.1
      by_cases hv : Function.Injective v
      · have hper := lastMode_movingOutputCollision_period_le_treeLength A hT n q p.1 hq hv
        let ℓ := anchoredTreeLength (Finset.univ.image v)
        let pos j := -torusFirstStepModeQuotientEquiv T
          (Fin.cons (α := fun _ => HexCoord ⧸ Γ) 0 q.2 j)
        have hpos : (fun j => ((v j).2 : HexCoord ⧸ torusFirstStepModePeriodLattice T)) = pos := by
          funext j
          let x : Fin (n + 2) → HexCoord :=
            Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, p.1))
          have hx := torusFirstStep_legLift_quotient T n q p.1 j
          change (x j : HexCoord ⧸ Γ) = _ at hx
          dsimp only [pos]
          rw [← hx]
          change QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)
            (torusFirstStepModeCoordinates (-(x j))) =
              -QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)
                (torusFirstStepModeCoordinates (x j))
          rw [map_neg, map_neg]
        have hweight := lastMode_liftedOutputDiameter_weight_le
          (torusFirstStepModePeriodLattice T) v a ha
        rw [hpos] at hweight
        have hd : Real.exp (a * ℓ) ≤ d * Real.exp (b * ℓ) := by
          rw [show d = Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) from rfl,
            ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          change Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)) ≤ ℓ at hper
          linarith [mul_le_mul_of_nonneg_left hper ha, show b * ℓ = 2 * (a * ℓ) by
            dsimp only [a]; ring]
        have hsize : 1 ≤ Real.exp (12 * b * firstSourceTupleSize p.2) :=
          Real.one_le_exp (by positivity)
        calc
          _ ≤ (d * Real.exp (b * ℓ)) * ‖value n q p‖ :=
            mul_le_mul_of_nonneg_right (hweight.trans hd) (norm_nonneg _)
          _ ≤ (d * Real.exp (b * ℓ)) * (Real.exp (12 * b * firstSourceTupleSize p.2) * ‖value n q p‖) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) hsize) (by positivity)
          _ = _ := by simp only [m, ℓ, v]; ring
      · have hz : initialEndpoint_orderingSign v = 0 := by
          unfold initialEndpoint_orderingSign
          rw [show initialEndpoint_word v = 0 from
            AlternatingMap.map_eq_zero_of_not_injective _ _
              (fun h => hv (Function.Injective.of_comp h))]
          simp
        have hzero : value n q p = 0 := by
          change _ * (initialEndpoint_orderingSign v * _) = 0
          rw [hz, zero_mul, mul_zero]
        simp only [hzero, norm_zero, mul_zero, m, le_refl]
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

/-- Restrict the periodized bulk interaction to regular input tuples and
injective quotient output words. The discarded large patterns and
colliding output words cost a single diameter-weighted finite-size error
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The constants are uniform for the recorded cutoff above the fixed positive
floor with shared row and exterior bounds. -/
theorem lastMode_movingPhysicalBulkRow_regularInjectiveError_with_spatialReserve
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (a : ℝ) (ha : 0 < a) (haMax : a ≤ (18 * A.shapeConstant)⁻¹) :
    ∃ (a₀ c B rate : ℝ),
      0 < a₀ ∧ 0 < c ∧ 0 < B ∧ 0 < rate ∧ a₀ = lastMode_planarSpatialReserve pressure C₀ / 2 ∧ ∀ᶠ β : ℝ in atTop,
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
  obtain ⟨u, v, B₁, b₁, hu, hv, hB₁, hb₁, hU, hlarge⟩ :=
    lastMode_movingPhysicalBulkRow_diameterError_with_spatialReserve
      A hexistence hparity pressure hp C₀ r hr a haMax
  obtain ⟨w, B₂, b₂, hw, hB₂, hb₂, hW, hcollision⟩ :=
    lastMode_movingPhysicalBulkRow_outputCollisionTail_with_spatialReserve
      A hexistence hparity pressure hp C₀ r hr
  let a₀ := min u w
  let K := (6 * A.shapeConstant)⁻¹
  let L₀ := Real.exp (w ^ 2 * K / (4 * (v * a)))
  refine ⟨a₀, w, L₀ * B₁ + B₂, min b₁ b₂, lt_min hu hw, hw, by positivity,
    lt_min hb₁ hb₂, ?_, ?_⟩
  · dsimp only [a₀]
    rw [hU, hW, min_eq_right (half_le_self (hU ▸ hu).le)]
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

set_option backward.isDefEq.respectTransparency false in
/-- Compare the full periodized planar image, expressed with the original
physical field normalization, to the regular projected bulk chart.
The image and the projection use the same quotient lifts, external
weights and leg gauges (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The constants are uniform for the recorded cutoff above the fixed positive
floor with shared row and exterior bounds. -/
theorem lastMode_movingUltraviolet_physicalPlanarChartError_with_spatialReserve
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : {x : ℝ // 0 < x}) :
    ∃ (aB cB B rate : ℝ), 0 < aB ∧ 0 < cB ∧ 0 < B ∧ 0 < rate ∧
    aB = lastMode_planarSpatialReserve pressure C₀ / 2 ∧
    ∀ᶠ β : ℝ in atTop,
    ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
      (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C),
        pressure ≤ freeDimerPressure D.weights →
        C₀.scale ≤ C.scale →
        C.ordinaryMass = C₀.ordinaryMass → C.rowExponent = C₀.rowExponent →
        C.rowMass = C₀.rowMass → C.externalExponent = C₀.externalExponent →
        C.externalMass = C₀.externalMass →
        firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r.val) * Real.sqrt C.scale ≤ pressure / 32 →
    ∀ (member : ι) (sites : ℕ ≃ HexCoord)
      (T : RGTorusShape) (hT : T ∈ A.tori) (y : Fin 3 → ℂ),
    ∀ (p₀ : Fin 2 → ℝ × ℝ)
      (cut : TorusFirstStepCutoff) {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let Γ := rgPeriodLattice T.basis
    let Λ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p₀ (torusFirstStepOrientationCharacter y)⁻¹
    let Regular (m : ℕ) := {P : Fin (m + 1) → TorusFirstTreesSmallPattern A T //
      ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)}
    let p {m : ℕ} (P : Regular m) (j : Fin (m + 1)) :=
      A.planarLift T hT (P.val j).val (P.val j).property
    let hi {m : ℕ} (P : Regular m) (j : Fin (m + 1)) :=
      torusFirstTrees_canonicalLift_injective A T hT (P.val j)
    let c U := ∑' m : ℕ, ∑' P : Regular m,
      lastMode_regularBulkFibreCoordinate Q L M (p P) (hi P) y D member r.val out sites U /
        ((m + 1).factorial : ℂ)
    let b j := (out j).2
    let pos j := -torusFirstStepModeQuotientEquiv T (out j).1
    let v : ℂ := Fintype.card (HexCoord ⧸ Λ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let fourier := lastModeFourierNormalization T
    let rB := r.val / Real.sqrt cut.cutoff.d.1
    let rW := r.val * Real.sqrt cut.cutoff.d.1
    let weight (b : Bool) := if b then v * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else v⁻¹ * (fourier⁻¹ * (v * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let coeff (U : Finset (Fin (2 * d))) :=
      (if (U.filter (fun j => b j = true)).card = (U.filter (fun j => b j = false)).card
        then c U else 0) * ∏ i, weight (b (U.orderEmbOfFin rfl i))
    let K := lastMode_ultravioletGroupedSiteRows b pos coeff
    (∀ n (q : TorusFirstStepImageRow Γ n),
      Summable (fun z => ‖lastMode_movingBulkRowTerm Q L M D member r.val sites T y n q z‖)) →
    ∀ (κ ρ s : ℝ), 0 < ρ → 0 < s → 2 * ρ * Real.sqrt s ≤ r.val → κ * Real.sqrt s ≤ aB →
    let planar := lastMode_ultravioletPhysicalPlanarRows T y cut r.val p₀
      (movingFirstStepSignedKernel Q D L M r.val sites member)
    finiteVolumeJetRowNorm Λ (fun n α x => planar n α x -
      finiteVolumeBBFAlternatingRow Λ τ
        (lastModeUltravioletRelativeRows Λ τ (lastModeUltravioletMeanRows Λ K) n) α x) κ ρ s ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ *
        (Real.exp (-cB * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          (B * Real.exp (-rate * Real.rpow β (2 / 5))))) := by
  let cutoff := min A.cstar (18 * A.shapeConstant)⁻¹
  have hcut : 0 < cutoff :=
    lt_min A.cstar_pos (inv_pos.mpr (mul_pos (by norm_num) A.shapeConstant_pos))
  obtain ⟨aB, cB, B, rate, haB, hcB, hB, hrate, hReserve, hbulk⟩ :=
    lastMode_movingPhysicalBulkRow_regularInjectiveError_with_spatialReserve
      A hexistence hparity pressure hp C₀ r.val r.property.le cutoff hcut (min_le_right _ _)
  refine ⟨aB, cB, B, rate, haB, hcB, hB, hrate, hReserve, ?_⟩
  filter_upwards [hbulk] with β hbulk
  intro L M hβ ξ hξ Q ι C D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y p₀ cut d out Γ Λ τ Regular p hi c b pos
    v nsite fourier rB rW weight coeff K hsum κ ρ s hρ hs hradius ha planar
  let bulk n := torusFirstStepImagePhysicalBulkRow T y
    (movingFirstStepSignedKernel Q D L M r.val sites member) n
  let regular n (q : TorusFirstStepImageRow Γ n) :=
    if Function.Injective (torusFirstStepImageRowGenerator T n q) then
      ∑' j : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))),
        if torusFirstStepImageTorusLarge T cutoff j then 0 else
          ∑' u : (Fin (n + 1) → Γ) × {i : FirstTreeInputTupleIndex FirstTreeCanonicalInput //
            ∃ hi, torusFirstStepCanonicalTupleProject T i hi = j},
          lastMode_movingBulkRowTerm Q L M D member r.val sites T y n q (u.1, u.2.val)
    else 0
  let mass n q := ‖bulk n q - regular n q‖
  let row n α x := planar n α x - finiteVolumeBBFAlternatingRow Λ τ
    (lastModeUltravioletRelativeRows Λ τ (lastModeUltravioletMeanRows Λ K) n) α x
  have hτ (w : Fin 2) (z : HexCoord) : ‖τ w z‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p₀ w) z *
      (torusFirstStepOrientationCharacter y)⁻¹ z‖ = 1
    rw [norm_mul, AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one,
      mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hzero (n : ℕ) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → HexCoord ⧸ Λ)
      (hn : jetWordOrder α ≠ 0) : row n α x = 0 := by
    have hz := ultravioletGroupedAlternatingRow_eq_zero_of_order_ne_zero Λ τ b pos coeff n α x hn
    change planar n α x - _ = 0
    rw [hz]
    simp [planar, lastMode_ultravioletPhysicalPlanarRows, hn]
  have hrow (n : ℕ) (q : TorusFirstStepImageRow Γ n) (w : Fin (n + 2) → Fin 2) :
      ‖row n (ultravioletWordLabels id q.1 w) (fun j => -torusFirstStepModeQuotientEquiv T (q.2 j))‖ ≤
        r.val⁻¹ ^ (n + 2) * mass n q := by
    let α := ultravioletWordLabels id q.1 w
    let x j := -torusFirstStepModeQuotientEquiv T (q.2 j)
    let G := ∏ j, finiteVolumeBBFLegGauge Λ τ (α j.succ).1 (x j)
    let gauge := ∏ j, torusFirstStepImageVertexPhase y (torusFirstStepImageLift Γ n q j, q.1 j)
    let bal := (Finset.univ.filter (fun j => q.1 j = true)).card =
      (Finset.univ.filter (fun j => q.1 j = false)).card
    have hα : jetWordOrder α = 0 := by
      simp [α, jetWordOrder, ultravioletWordLabels, JetMultiIndex.order, JetMultiIndex.zero]
    have hq : ((fun j => decide ((α j).1.val % 2 = 0)),
        fun j => (torusFirstStepModeQuotientEquiv T).symm (-x j)) = q := by
      apply Prod.ext
      · funext j
        have hblack (u : Fin 2) : (jetBlackLabel u).val % 2 = 0 := by simp [jetBlackLabel]
        have hwhite (u : Fin 2) : (jetWhiteLabel u).val % 2 ≠ 0 := by simp [jetWhiteLabel]
        cases h : q.1 j <;> simp [α, h, ultravioletWordLabels, hblack, hwhite]
      · funext j
        simp [x]
    have hf := lastMode_movingRegularBulk_physicalChart_eq_projectedFibre_of_summable
      Q hT L M y D member r.val sites out cut τ n q w (hsum n)
    change finiteVolumeBBFAlternatingRow Λ τ
      (lastModeUltravioletRelativeRows Λ τ (lastModeUltravioletMeanRows Λ K) n) α x =
        G⁻¹ * (∏ j, weight (q.1 j)) * gauge⁻¹ * regular n q at hf
    have hplanar : planar n α x =
        if bal then G⁻¹ * (∏ j, weight (q.1 j)) * gauge⁻¹ * bulk n q else 0 := by
      let normalize (q₀ : TorusFirstStepImageRow Γ n) :=
        if jetWordOrder α = 0 ∧
            (Finset.univ.filter (fun j => q₀.1 j = true)).card =
              (Finset.univ.filter (fun j => q₀.1 j = false)).card then
          G⁻¹ * (∏ j, weight (q₀.1 j)) *
            (∏ j, torusFirstStepImageVertexPhase y (torusFirstStepImageLift Γ n q₀ j, q₀.1 j))⁻¹ *
            bulk n q₀
        else 0
      change normalize ((fun j => decide ((α j).1.val % 2 = 0)),
        fun j => (torusFirstStepModeQuotientEquiv T).symm (-x j)) = _
      rw [hq]
      simp only [normalize, hα, true_and, bal, gauge]
    change ‖row n α x‖ ≤ _
    by_cases hb : bal
    · unfold row
      rw [hplanar, ite_eq_left hb, hf, ← mul_sub, norm_mul]
      have hG : ‖G‖ = 1 := by simp [G, norm_prod, finiteVolumeBBFLegGauge_norm Λ τ hτ]
      have hg : ‖gauge‖ = 1 := by
        simp only [gauge, norm_prod, torusFirstStepImageVertexPhase, norm_mul,
          torusFirstStepLocalGauge_norm, mul_one]
        apply Finset.prod_eq_one
        intro j _
        unfold torusFirstStepImageColourSign
        split <;> norm_num
      rw [norm_mul, norm_mul, norm_inv, norm_inv, hG, hg, inv_one, one_mul, mul_one, norm_prod]
      have hw := physicalPlanar_weight_norm (T := T) y cut r.val q.1 hb
      change (∏ j, ‖weight (q.1 j)‖) = |r.val|⁻¹ ^ (n + 2) at hw
      rw [hw, abs_of_pos r.property]
    · have hz : regular n q = 0 := by
        have hf (u) := lastMode_movingBulkRowTerm_unbalanced Q L M D member r.val sites T y n q u hb
        unfold regular
        split_ifs
        · simp only [hf, tsum_zero, ite_self]
        · rfl
      change ‖planar n α x - _‖ ≤ _
      rw [hplanar, ite_eq_right hb, hf, hz, mul_zero, sub_zero, norm_zero]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr r.property.le) _) (norm_nonneg _)
  refine (lastMode_ultravioletReflectedRowNorm_le_physicalMass T row mass r.val κ ρ s aB
    r.property hρ hs hradius ha hzero hrow).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left (hbulk L M hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y) bot_le

end TiltedIsing.Impl.Transfer
