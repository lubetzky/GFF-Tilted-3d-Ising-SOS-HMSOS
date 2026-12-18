-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkPacking
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkExceptional
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeMarkedNorm
public import TiltedIsing.Impl.RG.TorusFirstStepSiteMode
import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseProduct
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointDiameter
import TiltedIsing.Impl.RG.InfraredExternalCutoffProfile
import Mathlib.Tactic

/-! # Spatially weighted exceptional moving planar rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal Topology

/-- A relative output row retains the diameter bound of each of its
planar lifts, including lifts with coincident occurrences. -/
theorem lastMode_liftedOutputDiameter_weight_le
    (Γ : AddSubgroup HexCoord) {n : ℕ} (v : Fin (n + 1) → FieldOccurrence)
    (a : ℝ) (ha : 0 ≤ a) :
    Real.exp (a * Real.sqrt (finiteVolumeJetDiameter Γ (fun i => ((v i).2 : HexCoord ⧸ Γ)))) ≤
      Real.exp (a * anchoredTreeLength (Finset.univ.image v)) := by
  let S := Finset.univ.image v
  have hm (i : Fin (n + 1)) : v i ∈ S := Finset.mem_image_of_mem v (Finset.mem_univ i)
  have hnonneg : 0 ≤ anchoredTreeLength S := by
    simpa only [initialEndpoint_stretchedDistance, sub_self, norm_zero, Real.sqrt_zero] using
      initialEndpoint_stretchedDistance_le_support S (v 0) (v 0) (hm 0) (hm 0)
  let d := conditionalRGTupleDiameter (fun i => (v i).2)
  have hd : 0 ≤ d := by
    unfold d conditionalRGTupleDiameter
    apply le_csSup (Set.finite_range _).bddAbove
    refine ⟨((0 : Fin (n + 1)), (0 : Fin (n + 1))), ?_⟩
    norm_num [momentumNorm]
  have hdiam : (jetPositionDiameter (fun i => (v i).2) : ℝ) ≤ d := by
    unfold jetPositionDiameter
    rw [← Real.coe_toNNReal d hd]
    apply NNReal.coe_le_coe.mpr
    apply Finset.sup_le
    intro ij _
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal d hd]
    refine (infraredExternal_productNorm_le_momentumNorm _).trans ?_
    apply le_csSup (Set.finite_range _).bddAbove
    exact ⟨ij, by simp [rgIntegerDisplacement]⟩
  have h := (finiteVolumeJetDiameter_le_lift Γ (fun i => (v i).2)).trans
    (hdiam.trans (initialEndpoint_positionDiameter_le_support (by omega) v))
  have hsqrt := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq hnonneg] at hsqrt
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsqrt ha)

/-- The exceptional moving planar bulk row with both the spatial output
weight and the initial-size reserve (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The constants are uniform for the recorded cutoff above the fixed positive
floor with shared row and exterior bounds. -/
theorem lastMode_movingPhysicalBulkRow_spatialTail_uniform_of_cutoffFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (a : ℝ) :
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
  obtain ⟨L, matching, b, B, rate, hb, hB, hrate, hmark⟩ :=
    lastMode_movingPlanarMarked_sizeMoment_uniform_of_cutoffFloor A hexistence hparity pressure hp C₀ r hr
  refine ⟨b, 12 * b, 4 * B, rate, hb, by positivity, by positivity, hrate, ?_⟩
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

/-- The exceptional moving planar bulk row with both the spatial output
weight and the initial-size reserve (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPhysicalBulkRow_spatialTail_uniform_of_pressureFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤
      pressure / 32)
    (a : ℝ) :
    ∃ (a₀ c B rate : ℝ),
      0 < a₀ ∧ 0 < c ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (L' : ℕ+) (M' : Dimers.PlaneHoneycombMatching),
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        {ι : Type*} (D : FirstStepFamilyData ι C), pressure ≤ freeDimerPressure D.weights →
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
  obtain ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, H⟩ :=
    lastMode_movingPhysicalBulkRow_spatialTail_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C r hr a
  refine ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, ?_⟩
  filter_upwards [H] with β H
  intro L M hβ ξ hξ Q ι D hpressure
  exact H L M hβ ξ hξ Q D hpressure le_rfl rfl rfl rfl rfl rfl hsmall

/-- The exceptional moving planar bulk row with both the spatial output
weight and the initial-size reserve (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPhysicalBulkRow_spatialTail_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (r : ℝ) (hr : 0 ≤ r)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤
      freeDimerPressure D.weights / 32)
    (a : ℝ) :
    ∃ (a₀ c B rate : ℝ),
      0 < a₀ ∧ 0 < c ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (L' : ℕ+) (M' : Dimers.PlaneHoneycombMatching),
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) (member : ι) (sites : ℕ ≃ HexCoord)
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
  obtain ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, hbound⟩ :=
    lastMode_movingPhysicalBulkRow_spatialTail_uniform_of_pressureFloor A hexistence hparity
      (freeDimerPressure D.weights) (fatPatternPositivePressure D.weights).2 C r hr hsmall a
  exact ⟨a₀, c, B, rate, ha₀, hc, hB, hrate,
    hbound.mono fun _ h L M hβ ξ hξ Q => h L M hβ ξ hξ Q D le_rfl⟩

/-- The exceptional planar part of the physical bulk row has a single
diameter weight in the reflected reciprocal coordinates. The same bound
covers every packing and every lifted representative (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The constants are uniform for the recorded cutoff above the fixed positive
floor with shared row and exterior bounds. -/
theorem lastMode_movingPhysicalBulkRow_diameterTail_uniform_of_cutoffFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (a : ℝ) :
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
  obtain ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, htail⟩ :=
    lastMode_movingPhysicalBulkRow_spatialTail_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C₀ r hr a
  refine ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, ?_⟩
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

/-- The exceptional planar part of the physical bulk row has a single
diameter weight in the reflected reciprocal coordinates. The same bound
covers every packing and every lifted representative (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPhysicalBulkRow_diameterTail_uniform_of_pressureFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤
      pressure / 32)
    (a : ℝ) :
    ∃ (a₀ c B rate : ℝ),
      0 < a₀ ∧ 0 < c ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (L' : ℕ+) (M' : Dimers.PlaneHoneycombMatching),
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        {ι : Type*} (D : FirstStepFamilyData ι C), pressure ≤ freeDimerPressure D.weights →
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
  obtain ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, H⟩ :=
    lastMode_movingPhysicalBulkRow_diameterTail_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C r hr a
  refine ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, ?_⟩
  filter_upwards [H] with β H
  intro L M hβ ξ hξ Q ι D hpressure
  exact H L M hβ ξ hξ Q D hpressure le_rfl rfl rfl rfl rfl rfl hsmall

/-- The exceptional planar part of the physical bulk row has a single
diameter weight in the reflected reciprocal coordinates. The same bound
covers every packing and every lifted representative (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPhysicalBulkRow_diameterTail_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (r : ℝ) (hr : 0 ≤ r)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤
      freeDimerPressure D.weights / 32)
    (a : ℝ) :
    ∃ (a₀ c B rate : ℝ),
      0 < a₀ ∧ 0 < c ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (L' : ℕ+) (M' : Dimers.PlaneHoneycombMatching),
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) (member : ι) (sites : ℕ ≃ HexCoord)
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
  obtain ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, hbound⟩ :=
    lastMode_movingPhysicalBulkRow_diameterTail_uniform_of_pressureFloor A hexistence hparity
      (freeDimerPressure D.weights) (fatPatternPositivePressure D.weights).2 C r hr hsmall a
  exact ⟨a₀, c, B, rate, ha₀, hc, hB, hrate,
    hbound.mono fun _ h L M hβ ξ hξ Q => h L M hβ ξ hξ Q D le_rfl⟩

/-- Omitting the exceptional input tuples from the signed periodized bulk
row gives a diameter-weighted error on the regular torus tuple carrier
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The constants are uniform for the recorded cutoff above the fixed positive
floor with shared row and exterior bounds. -/
theorem lastMode_movingPhysicalBulkRow_diameterError_uniform_of_cutoffFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (a : ℝ) (ha : a ≤ (18 * A.shapeConstant)⁻¹) :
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
  obtain ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, htail⟩ :=
    lastMode_movingPhysicalBulkRow_diameterTail_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C₀ r hr a
  obtain ⟨_, _, _, _, _, _, hsplit⟩ :=
    lastMode_movingPhysicalBulkRow_tail_for_any_packing_uniform_of_cutoffFloor A hexistence hparity pressure hp C₀ r hr a ha
  refine ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, ?_⟩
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

/-- Omitting the exceptional input tuples from the signed periodized bulk
row gives a diameter-weighted error on the regular torus tuple carrier
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPhysicalBulkRow_diameterError_uniform_of_pressureFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤
      pressure / 32)
    (a : ℝ) (ha : a ≤ (18 * A.shapeConstant)⁻¹) :
    ∃ (a₀ c B rate : ℝ),
      0 < a₀ ∧ 0 < c ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (L' : ℕ+) (M' : Dimers.PlaneHoneycombMatching),
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        {ι : Type*} (D : FirstStepFamilyData ι C), pressure ≤ freeDimerPressure D.weights →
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
  obtain ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, H⟩ :=
    lastMode_movingPhysicalBulkRow_diameterError_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C r hr a ha
  refine ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, ?_⟩
  filter_upwards [H] with β H
  intro L M hβ ξ hξ Q ι D hpressure
  exact H L M hβ ξ hξ Q D hpressure le_rfl rfl rfl rfl rfl rfl hsmall

/-- Omitting the exceptional input tuples from the signed periodized bulk
row gives a diameter-weighted error on the regular torus tuple carrier
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPhysicalBulkRow_diameterError_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (r : ℝ) (hr : 0 ≤ r)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤
      freeDimerPressure D.weights / 32)
    (a : ℝ) (ha : a ≤ (18 * A.shapeConstant)⁻¹) :
    ∃ (a₀ c B rate : ℝ),
      0 < a₀ ∧ 0 < c ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (L' : ℕ+) (M' : Dimers.PlaneHoneycombMatching),
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) (member : ι) (sites : ℕ ≃ HexCoord)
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
  obtain ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, hbound⟩ :=
    lastMode_movingPhysicalBulkRow_diameterError_uniform_of_pressureFloor A hexistence hparity
      (freeDimerPressure D.weights) (fatPatternPositivePressure D.weights).2 C r hr hsmall a ha
  exact ⟨a₀, c, B, rate, ha₀, hc, hB, hrate,
    hbound.mono fun _ h L M hβ ξ hξ Q => h L M hβ ξ hξ Q D le_rfl⟩

end TiltedIsing.Impl.Transfer
