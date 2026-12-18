-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarSpatialReserve
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalPlanarChart
public import TiltedIsing.Impl.Transfer.LastModeF54SampledTrimSpatialReserve
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalPlanarChart
public import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseProduct
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointDiameter
public import TiltedIsing.Impl.RG.InfraredExternalCutoffProfile
public import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
public import TiltedIsing.Impl.RG.TorusFirstStepImageMIAssembly
public import TiltedIsing.Impl.RG.WitnessMovingDiagSpatialReserve
public import TiltedIsing.Impl.RG.WitnessMovingDiagBulkRowTail
import Mathlib.Tactic

/-! # The cutoff-uniform (monotone) forms of the bulk-row tails

The slice threshold `a` is quantified after `β` (`a \le (18 slice shape)^-1`); the constants do not depend on it. -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach
open RG Lozenge Grassmann Dimers Filter

noncomputable section

theorem lastMode_movingPhysicalBulkRow_tail_uniform_of_cutoffFloor_mono_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (c B rate : ℝ),
      0 < c ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop, ∀ (a : ℝ), 0 < a → a ≤ (18 * (F.slice β).shapeConstant)⁻¹ →
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C),
        pressure ≤ freeDimerPressure D.weights →
        C₀.scale ≤ C.scale →
        C.ordinaryMass = C₀.ordinaryMass → C.rowExponent = C₀.rowExponent →
        C.rowMass = C₀.rowMass → C.externalExponent = C₀.externalExponent →
        C.externalMass = C₀.externalMass →
        firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤ pressure / 32 →
      ∀ (member : ι) (sites : ℕ ≃ HexCoord)
        (T : RGTorusShape) (hT : T ∈ (F.slice β).tori) (y : Fin 3 → ℂ),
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
    lastMode_movingPlanarMarked_sizeMoment_uniform_of_cutoffFloor_diag F hexistence hparity pressure hp C₀ r hr
  refine ⟨L, matching, 12 * b, 4 * B, rate, by positivity, by positivity, hrate, ?_⟩
  filter_upwards [hmark] with β hmark
  intro a ha0 ha hβ ξ hξ Q ι C D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y Γ value I J fibre big
  let Aβ := F.slice β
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

theorem lastMode_movingPhysicalBulkRow_tail_for_any_packing_uniform_of_cutoffFloor_mono_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    :
    ∃ c B rate : ℝ,
      0 < c ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop, ∀ (a : ℝ), 0 < a → a ≤ (18 * (F.slice β).shapeConstant)⁻¹ →
      ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching),
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C),
        pressure ≤ freeDimerPressure D.weights →
        C₀.scale ≤ C.scale →
        C.ordinaryMass = C₀.ordinaryMass → C.rowExponent = C₀.rowExponent →
        C.rowMass = C₀.rowMass → C.externalExponent = C₀.externalExponent →
        C.externalMass = C₀.externalMass →
        firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤ pressure / 32 →
      ∀ (member : ι) (sites : ℕ ≃ HexCoord)
        (T : RGTorusShape) (_hT : T ∈ (F.slice β).tori) (y : Fin 3 → ℂ),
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
    lastMode_movingPhysicalBulkRow_tail_uniform_of_cutoffFloor_mono_diag F hexistence hparity pressure hp C₀ r hr
  refine ⟨c, B, rate, hc, hB, hrate, ?_⟩
  filter_upwards [htail] with β htail
  intro a ha0 ha L' M' hβ ξ hξ Q ι C D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y
  let Aβ := F.slice β
  have h := htail a ha0 ha hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y
  change _ at h
  dsimp only at h ⊢
  rw [lastMode_movingSignedKernel_eq_of_patchChoice Q L L' (matching D.weights) M' D member r sites] at h
  simp only [lastMode_movingBulkRowTerm_eq_of_patchChoice Q L L' (matching D.weights) M' D member r sites T y] at h
  exact h

theorem lastMode_movingPhysicalBulkRow_spatialTail_with_spatialReserve_mono_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    :
    ∃ (a₀ c B rate : ℝ),
      0 < a₀ ∧ 0 < c ∧ 0 < B ∧ 0 < rate ∧ a₀ = lastMode_planarSpatialReserve pressure C₀ ∧ ∀ᶠ β : ℝ in atTop, ∀ (a : ℝ),
      ∀ (L' : ℕ+) (M' : Dimers.PlaneHoneycombMatching),
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C),
        pressure ≤ freeDimerPressure D.weights →
        C₀.scale ≤ C.scale →
        C.ordinaryMass = C₀.ordinaryMass → C.rowExponent = C₀.rowExponent →
        C.rowMass = C₀.rowMass → C.externalExponent = C₀.externalExponent →
        C.externalMass = C₀.externalMass →
        firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤ pressure / 32 →
      ∀ (member : ι) (sites : ℕ ≃ HexCoord)
        (T : RGTorusShape) (hT : T ∈ (F.slice β).tori) (y : Fin 3 → ℂ),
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
    lastMode_movingPlanarMarked_sizeMoment_with_spatialReserve_diag F hexistence hparity pressure hp C₀ r hr
  refine ⟨b, 12 * b, 4 * B, rate, hb, by positivity, by positivity, hrate, hReserve, ?_⟩
  filter_upwards [hmark] with β hmark
  intro a L' M' hβ ξ hξ Q ι C D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y Γ value I row weight big
  let Aβ := F.slice β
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

theorem lastMode_movingPhysicalBulkRow_diameterTail_with_spatialReserve_mono_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    :
    ∃ (a₀ c B rate : ℝ),
      0 < a₀ ∧ 0 < c ∧ 0 < B ∧ 0 < rate ∧ a₀ = lastMode_planarSpatialReserve pressure C₀ ∧ ∀ᶠ β : ℝ in atTop, ∀ (a : ℝ),
      ∀ (L' : ℕ+) (M' : Dimers.PlaneHoneycombMatching),
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C),
        pressure ≤ freeDimerPressure D.weights →
        C₀.scale ≤ C.scale →
        C.ordinaryMass = C₀.ordinaryMass → C.rowExponent = C₀.rowExponent →
        C.rowMass = C₀.rowMass → C.externalExponent = C₀.externalExponent →
        C.externalMass = C₀.externalMass →
        firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤ pressure / 32 →
      ∀ (member : ι) (sites : ℕ ≃ HexCoord)
        (T : RGTorusShape) (hT : T ∈ (F.slice β).tori) (y : Fin 3 → ℂ),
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
    lastMode_movingPhysicalBulkRow_spatialTail_with_spatialReserve_mono_diag F hexistence hparity pressure hp C₀ r hr
  refine ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, hReserve, ?_⟩
  filter_upwards [htail] with β htail
  intro a L M hβ ξ hξ Q ι C D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y Γ value I position weight big
  let Aβ := F.slice β
  refine le_trans ?_ (htail a L M hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y)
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

theorem lastMode_movingPhysicalBulkRow_diameterError_with_spatialReserve_mono_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    :
    ∃ (a₀ c B rate : ℝ),
      0 < a₀ ∧ 0 < c ∧ 0 < B ∧ 0 < rate ∧ a₀ = lastMode_planarSpatialReserve pressure C₀ ∧ ∀ᶠ β : ℝ in atTop, ∀ (a : ℝ), 0 < a → a ≤ (18 * (F.slice β).shapeConstant)⁻¹ →
      ∀ (L' : ℕ+) (M' : Dimers.PlaneHoneycombMatching),
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C),
        pressure ≤ freeDimerPressure D.weights →
        C₀.scale ≤ C.scale →
        C.ordinaryMass = C₀.ordinaryMass → C.rowExponent = C₀.rowExponent →
        C.rowMass = C₀.rowMass → C.externalExponent = C₀.externalExponent →
        C.externalMass = C₀.externalMass →
        firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤ pressure / 32 →
      ∀ (member : ι) (sites : ℕ ≃ HexCoord)
        (T : RGTorusShape) (hT : T ∈ (F.slice β).tori) (y : Fin 3 → ℂ),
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
    lastMode_movingPhysicalBulkRow_diameterTail_with_spatialReserve_mono_diag F hexistence hparity pressure hp C₀ r hr
  obtain ⟨_, _, _, _, _, _, hsplit⟩ :=
    lastMode_movingPhysicalBulkRow_tail_for_any_packing_uniform_of_cutoffFloor_mono_diag F hexistence hparity pressure hp C₀ r hr
  refine ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, hReserve, ?_⟩
  filter_upwards [htail, hsplit] with β htail hsplit
  intro a ha0 ha L M hβ ξ hξ Q ι C D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y Γ value I J fibre regular position weight
  let Aβ := F.slice β
  refine le_trans ?_ (htail a L M hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y)
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply ENNReal.tsum_le_tsum
  intro q
  let big (p : (Fin (n + 1) → Γ) × I) := if torusFirstStepImageBulkLarge T a p then value n q p else 0
  have he : torusFirstStepImagePhysicalBulkRow T y
        (movingFirstStepSignedKernel Q D L M r sites member) n q =
      regular n q + ∑' p, big p :=
    (hsplit a ha0 ha L M hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y).1 n q
  rw [he, add_sub_cancel_left]
  dsimp only [weight]
  simp only [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.tsum_mul_left, ofReal_norm]
  exact mul_le_mul_of_nonneg_left (enorm_tsum_le_tsum_enorm (f := big)) bot_le

theorem lastMode_movingPhysicalBulkRow_regularInjectiveError_with_spatialReserve_mono_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (a : ℝ) (ha : 0 < a) :
    ∃ (a₀ c B rate : ℝ),
      0 < a₀ ∧ 0 < c ∧ 0 < B ∧ 0 < rate ∧ a₀ = lastMode_planarSpatialReserve pressure C₀ / 2 ∧ ∀ᶠ β : ℝ in atTop, ∀ (a' : ℝ), a ≤ a' → a' ≤ (18 * (F.slice β).shapeConstant)⁻¹ →
      ∀ (L' : ℕ+) (M' : Dimers.PlaneHoneycombMatching),
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C),
        pressure ≤ freeDimerPressure D.weights →
        C₀.scale ≤ C.scale →
        C.ordinaryMass = C₀.ordinaryMass → C.rowExponent = C₀.rowExponent →
        C.rowMass = C₀.rowMass → C.externalExponent = C₀.externalExponent →
        C.externalMass = C₀.externalMass →
        firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤ pressure / 32 →
      ∀ (member : ι) (sites : ℕ ≃ HexCoord)
        (T : RGTorusShape) (_hT : T ∈ (F.slice β).tori) (y : Fin 3 → ℂ),
      let Γ := rgPeriodLattice T.basis
      let value n (q : TorusFirstStepImageRow Γ n) :=
        lastMode_movingBulkRowTerm Q L' M' D member r sites T y n q
      let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
      let J := FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
      let fibre n q (p : J) := ∑' x : (Fin (n + 1) → Γ) ×
          {i : I // ∃ hi, torusFirstStepCanonicalTupleProject T i hi = p},
        value n q (x.1, x.2.val)
      let regular n q := ∑' p : J, if torusFirstStepImageTorusLarge T a' p then 0 else fibre n q p
      let position n (q : TorusFirstStepImageRow Γ n) (j : Fin (n + 2)) :=
        -torusFirstStepModeQuotientEquiv T
          (Fin.cons (α := fun _ => HexCoord ⧸ Γ) 0 q.2 j)
      let weight n q := Real.exp (a₀ * Real.sqrt
        (finiteVolumeJetDiameter (torusFirstStepModePeriodLattice T) (position n q)))
      (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ENNReal.ofReal (weight n q *
        ‖torusFirstStepImagePhysicalBulkRow T y
          (movingFirstStepSignedKernel Q D L' M' r sites member) n q -
            (if Function.Injective (torusFirstStepImageRowGenerator T n q) then regular n q else 0)‖)) ≤
        ENNReal.ofReal (Real.exp (-c * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant))) *
          (B * Real.exp (-rate * Real.rpow β (2 / 5)))) := by
  obtain ⟨u, v, B₁, b₁, hu, hv, hB₁, hb₁, hU, hlarge⟩ :=
    lastMode_movingPhysicalBulkRow_diameterError_with_spatialReserve_mono_diag F hexistence hparity pressure hp C₀ r hr
  obtain ⟨w, B₂, b₂, hw, hB₂, hb₂, hW, hcollision⟩ :=
    lastMode_movingPhysicalBulkRow_outputCollisionTail_with_spatialReserve_diag F hexistence hparity pressure hp C₀ r hr
  let a₀ := min u w
  let K := (6 * F.shapeConstant)⁻¹
  let L₀ := Real.exp (w ^ 2 * K / (4 * (v * a)))
  refine ⟨a₀, w, L₀ * B₁ + B₂, min b₁ b₂, lt_min hu hw, hw, by positivity,
    lt_min hb₁ hb₂, ?_, ?_⟩
  · dsimp only [a₀]
    rw [hU, hW, min_eq_right (half_le_self (hU ▸ hu).le)]
  filter_upwards [hlarge, hcollision, eventually_ge_atTop (0 : ℝ)] with β hlarge hcollision hβ₀
  intro a' haLow haUp L M hβ ξ hξ Q ι C D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y Γ value I J fibre regular position weight
  let Aβ := F.slice β
  have hFshape : 0 < F.shapeConstant := lt_of_lt_of_le Aβ.shapeConstant_pos (F.shapeConstant_bound β hβ)
  obtain ⟨hsum, hcollision⟩ := hcollision L M hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y
  specialize hlarge a' (ha.trans_le haLow) haUp L M hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y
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
  have hshape := Aβ.shapeConstant_pos
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let decay := Real.exp (-w * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant)))
  have hdecay : Real.exp (-v * (a' * (T.scale : ℝ))) ≤ L₀ * decay := by
    refine le_trans (Real.exp_le_exp.mpr (show -v * (a' * (T.scale : ℝ)) ≤ -v * (a * (T.scale : ℝ)) by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right haLow hN) hv.le
      linarith)) ?_
    have h := torusFirstStep_windingRate_mul_sizeReserve_le w (v * a) K
      ((T.scale : ℝ) / (6 * F.shapeConstant)) T.scale hw.le (mul_pos hv ha) hK hN
      (by positivity) (by dsimp [K]; rw [div_eq_mul_inv, mul_comm])
    rw [show -v * (a * (T.scale : ℝ)) = -(v * a * (T.scale : ℝ)) by ring]
    calc
      _ ≤ L₀ / Real.exp (w * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant))) := by
        apply (le_div_iff₀ (Real.exp_pos _)).mpr
        rw [mul_comm]
        exact h
      _ = L₀ * decay := by simp only [div_eq_mul_inv, ← Real.exp_neg, decay, neg_mul]
  have hdecβ : Real.exp (-w * Real.sqrt ((T.scale : ℝ) / (6 * Aβ.shapeConstant))) ≤ decay := by
    apply Real.exp_le_exp.mpr
    have hsq : Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant)) ≤
        Real.sqrt ((T.scale : ℝ) / (6 * Aβ.shapeConstant)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hN (mul_pos (by norm_num) Aβ.shapeConstant_pos)
        (by have := F.shapeConstant_bound β hβ; linarith))
    nlinarith [mul_le_mul_of_nonneg_left hsq hw.le]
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
        (mul_le_mul hdecβ (mul_le_mul_of_nonneg_left (hδ (min_le_right _ _)) hB₂.le)
          (by positivity) (by positivity))
    _ = _ := by ring

end

end TiltedIsing.Impl.RG.Weak51

