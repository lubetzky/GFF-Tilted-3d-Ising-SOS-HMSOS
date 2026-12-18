-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkSpatialTail
import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseProduct
import Mathlib.Tactic

/-! # Noninjective output rows of the physical periodized bulk series -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal Topology

/-- A row with repeated torus generators either vanishes by exterior
alternation at its planar lift or uses at least one nonzero period of
the torus in its lifted output support (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingOutputCollision_period_le_treeLength
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ A.tori)
    (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (γ : Fin (n + 1) → rgPeriodLattice T.basis)
    (hcollision : ¬ Function.Injective (torusFirstStepImageRowGenerator T n q)) :
    let x : Fin (n + 2) → HexCoord :=
      Fin.cons 0 (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, γ))
    let v j := torusFirstStepImageOutputOccurrence (x j, q.1 j)
    Function.Injective v →
      Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)) ≤
        anchoredTreeLength (Finset.univ.image v) := by
  intro x v hinj
  obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp hcollision
  rw [torusFirstStepImageRowGenerator_eq_symm, torusFirstStepImageRowGenerator_eq_symm] at he
  have h := (torusFirstStepImageSiteEquiv T).symm.injective he
  have hc : q.1 i = q.1 j := congrArg Prod.snd h
  have hq : (x i : HexCoord ⧸ rgPeriodLattice T.basis) = (x j : HexCoord ⧸ rgPeriodLattice T.basis) :=
    (torusFirstStep_legLift_quotient T n q γ i).trans <|
      (congrArg Prod.fst h).trans (torusFirstStep_legLift_quotient T n q γ j).symm
  have hn : x i - x j ≠ 0 := by
    intro hz
    have heq : x i = x j := sub_eq_zero.mp hz
    exact hij (hinj (by dsimp only [v]; rw [heq, hc]))
  have hperiod := torusFirstStep_period_jetShellSite_lower A hT (x i - x j)
    (QuotientAddGroup.eq_iff_sub_mem.mp hq) hn
  have hnorm : ‖firstTreeOccurrencePosition (v i) - firstTreeOccurrencePosition (v j)‖ =
      ‖jetShellSite (x i - x j)‖ := by
    simp only [v, torusFirstStepImageOutputOccurrence, firstTreePlanarOccurrence,
      firstTreeOccurrencePosition, selectedPatchFourierCoord, Prod.fst_neg, Prod.snd_neg, neg_neg,
      Int.cast_neg, jetShellSite, Complex.norm_def, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
    congr 1
    ring
  have hdist := initialEndpoint_stretchedDistance_le_support (Finset.univ.image v)
    (v i) (v j) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw [initialEndpoint_stretchedDistance, hnorm] at hdist
  exact (Real.sqrt_le_sqrt hperiod).trans hdist

set_option backward.isDefEq.respectTransparency false in
/-- Sum the full physical bulk row over noninjective projected outputs. Half
of the planar spatial reserve pays for the diameter weight and the other
half pays for the period crossed by a surviving lift. The bound covers
every input tuple. Its rate and threshold are shared over all first-step
data above the given pressure floor (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The constants are uniform for the recorded cutoff above the fixed positive
floor with shared row and exterior bounds. -/
theorem lastMode_movingPhysicalBulkRow_outputCollisionTail_uniform_of_cutoffFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ (a B rate : ℝ), 0 < a ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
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
  obtain ⟨L, matching, b, B, rate, hb, hB, hrate, hmark⟩ :=
    lastMode_movingPlanarMarked_sizeMoment_uniform_of_cutoffFloor A hexistence hparity
      pressure hp C₀ r hr
  refine ⟨b / 2, 4 * B, rate, by positivity, by positivity, hrate, ?_⟩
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

set_option backward.isDefEq.respectTransparency false in
/-- Sum the full physical bulk row over noninjective projected outputs. Half
of the planar spatial reserve pays for the diameter weight and the other
half pays for the period crossed by a surviving lift. The bound covers
every input tuple. Its rate and threshold are shared over all first-step
data above the given pressure floor (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPhysicalBulkRow_outputCollisionTail_uniform_of_pressureFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤
      pressure / 32) :
    ∃ (a B rate : ℝ), 0 < a ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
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
  obtain ⟨a, B, rate, ha, hB, hrate, H⟩ :=
    lastMode_movingPhysicalBulkRow_outputCollisionTail_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C r hr
  refine ⟨a, B, rate, ha, hB, hrate, ?_⟩
  filter_upwards [H] with β H
  intro L M hβ ξ hξ Q ι D hpressure
  exact H L M hβ ξ hξ Q D hpressure le_rfl rfl rfl rfl rfl rfl hsmall

/-- Specialize the uniform collision estimate to the given planar weight. -/
theorem lastMode_movingPhysicalBulkRow_outputCollisionTail_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (r : ℝ) (hr : 0 ≤ r)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤
      freeDimerPressure D.weights / 32) :
    ∃ (a B rate : ℝ), 0 < a ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (L' : ℕ+) (M' : Dimers.PlaneHoneycombMatching),
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) (member : ι) (sites : ℕ ≃ HexCoord)
        (T : RGTorusShape) (hT : T ∈ A.tori) (y : Fin 3 → ℂ),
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
  obtain ⟨a, B, rate, ha, hB, hrate, hbound⟩ :=
    lastMode_movingPhysicalBulkRow_outputCollisionTail_uniform_of_pressureFloor A hexistence hparity
      (freeDimerPressure D.weights) (fatPatternPositivePressure D.weights).2 C r hr hsmall
  exact ⟨a, B, rate, ha, hB, hrate,
    hbound.mono fun _ h L M hβ ξ hξ Q => h L M hβ ξ hξ Q D le_rfl⟩

end TiltedIsing.Impl.Transfer
