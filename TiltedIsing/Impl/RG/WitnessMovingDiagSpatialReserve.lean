-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarSpatialReserve
public import TiltedIsing.Impl.Transfer.LastModeF54SampledMemberTrim
public import TiltedIsing.Impl.Transfer.HmsosTunedLastModeTailRate
public import TiltedIsing.Impl.Transfer.LastModeF54SampledEndpointDegree
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkPacking
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarUniform
public import TiltedIsing.Impl.RG.MovingFirstIntegrationEffectiveNorm
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkNorm
public import TiltedIsing.Impl.RG.JetKernelInitialEndpointBound
public import TiltedIsing.Impl.RG.CoefficientRgStatementsFirstIntegration
public import TiltedIsing.Impl.RG.FirstStepFamilyDomination
public import TiltedIsing.Impl.RG.FirstSourcesSizeReserve
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalPlanarChart
public import TiltedIsing.Impl.Transfer.LastModeF54SampledTrimSpatialReserve
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalPlanarChart
public import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseProduct
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointDiameter
public import TiltedIsing.Impl.RG.InfraredExternalCutoffProfile
public import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
public import TiltedIsing.Impl.RG.TorusFirstStepImageMIAssembly
public import TiltedIsing.Impl.RG.WitnessMovingDiagBulkRowTail
import Mathlib.Tactic

/-! # Planar spatial reserve estimates on the diagonal slices (port of `LastModeF54SampledTrimSpatialReserve` and `LastModeMovingUltravioletPlanarSpatialReserve`) -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach
open RG Lozenge Grassmann Dimers Filter

noncomputable section

/-- The planar signed marked series has a spatial size moment and a
capped temperature weight at every input vertex, uniformly over a
cutoff interval. The floor controls the exceptional and thin constants. Each
actual first step pays the pressure margin at its own radius
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarMarked_sizeMomentWithCappedSize_with_spatialReserve_diag
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (C₀ : FirstStepFamilyConstants) (r : ℝ) (hr : 0 ≤ r) (m : ℕ) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (a B rate : ℝ),
      0 < a ∧ 0 < B ∧ 0 < rate ∧ a = lastMode_planarSpatialReserve p C₀ ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C),
        p ≤ freeDimerPressure D.weights → C₀.scale ≤ C.scale →
        C.ordinaryMass = C₀.ordinaryMass → C.rowExponent = C₀.rowExponent →
        C.rowMass = C₀.rowMass → C.externalExponent = C₀.externalExponent →
        C.externalMass = C₀.externalMass →
        firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤ p / 32 →
      ∀ (member : ι)
        (d : ℕ) (site : Fin d → HexCoord), Function.Injective site →
      ∀ (colour : Fin (2*d) → Fin 4) (root : Fin (2*d)),
      (∀ P : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) P ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L (matching D.weights) P).2.2
          D.weights).det ≠ 0) ∧
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        ENNReal.ofReal (Real.exp (12 * a * firstSourceTupleSize i +
          (F.slice β).c₀ / 2 * Real.rpow β (2 / 5) * (∑ j, min m (rgPlanarPatternSize (i.2 j).1) : ℕ))) *
          firstTreeMarkedPolynomialNorm
            (firstStepFamilyCanonicalSourceSeriesTerm Q L (matching D.weights) D member (fun _ => 1) r site i)
            (fun j => (colour j, firstTreeOutputCoordinate site j)) a root) ≤
        ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5))) := by
  let radius := 2 * Real.exp 1 * r
  have hrad : 0 ≤ radius := by dsimp [radius]; positivity
  let u := Real.sqrt (p / 16)
  have hu : 0 < u := Real.sqrt_pos.2 (by positivity)
  let E := firstStepFamilyExternalCostConstant C₀ radius
  have hE : 0 ≤ E :=
    mul_nonneg hrad (by positivity [C₀.externalMass_pos])
  let Amax := 1 + 3 * C₀.ordinaryMass / u + E / Real.sqrt C₀.scale
  let Bmax := 1 + |Real.log Amax|
  have hBmax : 0 < Bmax := by dsimp only [Bmax]; positivity
  let η := p / (16 * Bmax)
  let ε₀ := p / 16
  have hη : 0 < η := by dsimp only [η, Bmax]; positivity
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; positivity
  obtain ⟨ε, R, L, hgain⟩ := planarVacuum_uniformFatGain hexistence
    (freeLiquidEntropyPressure_discharge_of_paritySignInput hparity) η hη
  choose matching hgain using hgain
  let edge := min C₀.rowExponent (min C₀.externalExponent 1)
  let b := min (edge / 2) (min (p / 48) 1)
  have hedge : 0 < edge := lt_min C₀.rowExponent_pos (lt_min C₀.externalExponent_pos one_pos)
  have hb : 0 < b := lt_min (half_pos hedge) (lt_min (by positivity) one_pos)
  have hbedge : 2 * b ≤ edge := by
    have h := min_le_left (edge / 2) (min (p / 48) 1)
    linarith only [show b ≤ edge / 2 from h]
  have hreserve : 12 * b ≤ p / 4 := by
    have h : b ≤ p / 48 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h]
  have hbrow := hbedge.trans (min_le_left C₀.rowExponent (min C₀.externalExponent 1))
  have hbe := hbedge.trans ((min_le_right C₀.rowExponent _).trans (min_le_left C₀.externalExponent 1))
  have hb₁ := hbedge.trans ((min_le_right C₀.rowExponent _).trans (min_le_right C₀.externalExponent 1))
  let K := firstStepFamilyThinConstant C₀ radius u + radius * C₀.externalMass
  have hK : 0 ≤ K := by
    dsimp only [K, firstStepFamilyThinConstant]
    positivity [C₀.ordinaryMass_pos, C₀.externalMass_pos]
  obtain ⟨B, rate, hB, hrate, hbound⟩ :=
    lastMode_cappedInputSize_patternSeries_rate_diag F (K * Real.exp (6 * b)) (p / 2)
      (8 * C₀.rowMass) (mul_nonneg hK (Real.exp_nonneg _)) (half_pos hp)
      (by positivity [C₀.rowMass_pos]) m
  have heps : ∀ᶠ β in atTop, (F.slice β).epsilon β < min ε.val ε₀ :=
    (tendsto_order.1 F.epsilon_tendsto_zero).2 _ (lt_min ε.property hε₀)
  have hR : ∀ᶠ β in atTop, 2 * R.val ≤ (F.slice β).fatRadius β :=
    (tendsto_atTop.1 F.fatRadius_tendsto_top) _
  let a := b / 2
  have ha : 0 < a := half_pos hb
  have hab : 2 * a ≤ 2 * b := by dsimp [a]; linarith
  refine ⟨L, matching, a, 36 * Real.exp (2 * a) * B, rate, ha, by positivity, hrate, rfl, ?_⟩
  filter_upwards [heps, hR, hbound] with β heps hR hbound
  intro hβ ξ hξ Q ι C D hpD hscale hOrd hRowExp hRowMass hExtExp hExtMass hsmall
    member d site hinj colour root
  let Aβ := F.slice β
  have hsmall' : firstStepFamilyExternalCostConstant C radius * Real.sqrt C.scale ≤ p / 32 :=
    hsmall
  have hCost : firstStepFamilyExternalCostConstant C radius = E := by
    simp only [E, firstStepFamilyExternalCostConstant, hExtExp, hExtMass]
  have hsqrt : Real.sqrt C₀.scale ≤ Real.sqrt C.scale := Real.sqrt_le_sqrt hscale
  have hsqrt₁ : Real.sqrt C.scale ≤ 1 := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (C.scale_le_half.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hmargin :
      firstNodeExponent p η (Aβ.epsilon β) u (firstStepFamilyExternalCostConstant C radius)
        C.scale (1 + 3 * C.ordinaryMass / u +
          firstStepFamilyExternalCostConstant C radius / Real.sqrt C.scale) ≤ -p / 4 := by
    let a := 1 + 3 * C.ordinaryMass / u +
      firstStepFamilyExternalCostConstant C radius / Real.sqrt C.scale
    have ha : 0 < a := by dsimp only [a]; rw [hOrd, hCost]; positivity [C₀.ordinaryMass_pos, hE]
    have hamax : a ≤ Amax := by
      dsimp only [a, Amax]
      rw [hOrd, hCost]
      exact add_le_add le_rfl (div_le_div_of_nonneg_left hE (Real.sqrt_pos.2 C₀.scale_pos) hsqrt)
    have hlog : (1 / 2 : ℝ) + Real.log a ≤ Bmax := by
      have h := (Real.log_le_log ha hamax).trans (le_abs_self _)
      dsimp only [Bmax]
      linarith only [h]
    have heta : η * ((1 / 2 : ℝ) + Real.log a) ≤ p / 16 := by
      refine (mul_le_mul_of_nonneg_left hlog hη.le).trans_eq ?_
      dsimp only [η]
      field_simp [hBmax.ne']
    have hu₂ : u ^ 2 = p / 16 := Real.sq_sqrt (by positivity)
    have hε : Aβ.epsilon β ≤ p / 16 := heps.le.trans (min_le_right _ _)
    change -(p - η) / 2 + Aβ.epsilon β +
      (u ^ 2 / 2 + firstStepFamilyExternalCostConstant C radius * Real.sqrt C.scale) +
      η * Real.log a ≤ -p / 4
    rw [hu₂]
    calc
      _ = -p / 2 + Aβ.epsilon β + p / 16 / 2 +
          firstStepFamilyExternalCostConstant C radius * Real.sqrt C.scale +
          η * (1 / 2 + Real.log a) := by ring
      _ ≤ -p / 2 + p / 16 + p / 16 / 2 + p / 32 + p / 16 :=
        add_le_add (add_le_add (add_le_add (add_le_add le_rfl hε) le_rfl) hsmall') heta
      _ ≤ -p / 4 := by linarith only [hp]
  have hthinK : firstStepFamilyThinConstant C radius u ≤ K := by
    have hM : 0 ≤ radius * C₀.externalMass := mul_nonneg hrad C₀.externalMass_pos.le
    have hmain := mul_le_of_le_one_right hM hsqrt₁
    have hrest := div_le_div_of_nonneg_left hM (Real.sqrt_pos.2 C₀.scale_pos) hsqrt
    dsimp only [K, firstStepFamilyThinConstant]
    rw [hExtMass, hOrd]
    nlinarith only [hmain, hrest, mul_nonneg hM (Real.sqrt_nonneg C₀.scale)]
  let M := matching D.weights
  let k := firstStepFamilyEndpointEdges D (2 * b)
  obtain ⟨W, V, hgram, _⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu member
  let twist : Fin 3 → ℂ := fun _ => 1
  have htwist : ∀ i, ‖twist i‖ = 1 := by simp [twist]
  have hfatEnvelope (P : RGPlanarPattern) (hactive : Q.planarFatPart P ≠ 0) :
      (selectedPatchMatrix (firstTreeCanonicalInputData L M (P, true)).2.2 D.weights).det ≠ 0 ∧
      firstStepFamilyPaddedPatchEnvelope D member (firstTreeCanonicalInputData L M (P, true)).2.2
        radius (firstTreeCanonicalInputCoefficient Q D.weights twist (P, true)) W V ≤
        Real.exp ((-p / 2) * (rgPlanarPatternSize P : ℝ)) := by
    obtain ⟨Q₀, hQ₀⟩ := rgPlanarLabelledCoefficient_bounds Aβ β hβ ξ hξ
    have hcoeff := (hQ₀ D.weights twist htwist P).2
    rw [← (firstTreeSplitCertificate_planar_eq Q Q₀ P).2] at hcoeff
    have hfat := firstNodePattern_isFat_of_fat Aβ β hβ ξ hξ P
      (Q.planar_fat_support P hactive) ε R (heps.le.trans (min_le_left _ _)) (by linarith)
    obtain ⟨n, t, S, heq, hn, hdet, hcount⟩ := hgain D.weights (firstNodePattern P) hfat
    have hsize : n = rgPlanarPatternSize P := hn.trans (firstNodePattern_card P)
    rw [← hn] at hcount hdet
    have hcount' : (Fintype.card S.dual.Residual : ℝ) ≤ η * (2 * n) := by
      linarith [mul_nonneg hη.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hdet' : Real.exp ((p - η) * n) ≤ ‖(selectedPatchMatrix S D.weights).det‖ :=
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (sub_le_sub_right hpD η) (Nat.cast_nonneg n))).trans hdet
    have hnonzero : (selectedPatchMatrix S D.weights).det ≠ 0 :=
      norm_pos_iff.mp ((Real.exp_pos _).trans_le hdet')
    constructor
    · let det := fun data : Σ n t, SelectedPatchSupport n t =>
          (selectedPatchMatrix data.2.2 D.weights).det
      change det ⟨n, t, S⟩ ≠ 0 at hnonzero
      rw [heq] at hnonzero
      exact hnonzero
    · apply firstStepFamilyCanonicalFatEnvelope_of_packed_bound Q L M D member twist radius p W V P
      refine ⟨n, t, S, heq, hsize, ?_⟩
      have h := firstStepFamilyPaddedPatchEnvelope_le_of_gram_and_gain D radius hrad u hu member W V
        hgram n t S p η (Aβ.epsilon β)
        (firstTreeCanonicalInputCoefficient Q D.weights twist (P, true)) hcount' (by
          simpa only [firstTreeCanonicalInputCoefficient, ite_true, rgPlanarPatternSupportFinset_card,
            ← hsize, Nat.cast_mul, Nat.cast_ofNat] using hcoeff) hdet'
      exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        hmargin (by positivity)))
  have hdet (q : FirstTreeCanonicalInput) (hq : firstTreeCanonicalInputCoefficient Q D.weights twist q ≠ 0) :
      (selectedPatchMatrix (firstTreeCanonicalInputData L M q).2.2 D.weights).det ≠ 0 := by
    rcases q with ⟨P, label⟩
    cases label
    · rw [firstTreeCanonicalInputData_thin_matrix]; simp
    · exact (hfatEnvelope P (fun h => hq (by simp [firstTreeCanonicalInputCoefficient, h]))).1
  refine ⟨hdet, ?_⟩
  have hthin (P : RGPlanarPattern) :
      firstStepFamilyCanonicalNodeActivity Q L M D member twist b r W V (P, false) ≤
        firstTreeThinPatternActivity Aβ β (K * Real.exp (6 * b)) P :=
    (firstStepFamilyCanonicalThinActivity_le_of_envelope Q L M D member twist b r
      (firstStepFamilyThinConstant C radius u) W V P
      (firstStepFamilyCanonicalThinEnvelope D Aβ L M radius u hrad hu member W V hgram β hβ ξ hξ Q
        twist htwist P)).trans (by
      unfold firstTreeThinPatternActivity
      apply ENNReal.ofReal_le_ofReal
      have hK₀ : 0 ≤ firstStepFamilyThinConstant C radius u := by
        unfold firstStepFamilyThinConstant
        positivity [C.externalMass_pos, C.ordinaryMass_pos]
      have hrβ : 0 ≤ rgFermionThinRate Aβ β := by unfold rgFermionThinRate; positivity
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hthinK (Real.exp_nonneg _)) hrβ)
  have hfat (P : RGPlanarPattern) :
      firstStepFamilyCanonicalNodeActivity Q L M D member twist b r W V (P, true) ≤
        firstTreeFatPatternActivity Aβ β ξ (p / 2) P :=
    firstStepFamilyCanonicalFatActivity_le_of_envelope Q L M D member twist b r p W V hreserve P
      (fun h => (hfatEnvelope P h).2)
  have hedge (x y : HexVertex) : firstStepFamilyEndpointEdges D (2 * a) x y ≤ k x y := by
    have hw (z : HexCoord) :
        firstIntegrationTreeSpatialWeight (2 * a) z ≤ firstIntegrationTreeSpatialWeight (2 * b) z := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _)
    have h (z : HexCoord) :
        ENNReal.ofReal (firstIntegrationTreeSpatialWeight (2 * a) z * D.envelope z) ≤
          ENNReal.ofReal (firstIntegrationTreeSpatialWeight (2 * b) z * D.envelope z) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hw z) (D.envelope_nonneg z))
    exact mul_le_mul_of_nonneg_left (add_le_add (h _) (h _)) bot_le
  let δ := ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5)))
  let support (p : FirstTreeCanonicalInput) :=
    (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv
  let activity (s : ℝ) := firstStepFamilyCanonicalNodeActivity Q L M D member (fun _ => 1) s r W V
  let w := Aβ.c₀ / 2 * Real.rpow β (2 / 5)
  let charge (P : FirstTreeCanonicalInput) := w * ((min m (rgPlanarPatternSize P.1) : ℕ) : ℝ)
  let reserve (P : FirstTreeCanonicalInput) := ENNReal.ofReal
    (Real.exp (12 * a * (rgPlanarPatternSize P.1 : ℝ) + charge P))
  let weightedActivity (P : FirstTreeCanonicalInput) := ENNReal.ofReal (Real.exp (charge P)) * activity b P
  let mark := firstStepFamilyCommonRootLeg D.weights (D.externalKernel member) C.externalExponent
    (2 * a) (colour root, firstTreeOutputCoordinate site root)
  let k' := firstStepFamilyEndpointEdges D (2 * a)
  have hsizeReserve (p : FirstTreeCanonicalInput) : reserve p * activity a p = weightedActivity p := by
    dsimp only [reserve, weightedActivity, activity, firstStepFamilyCanonicalNodeActivity]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    let n := (rgPlanarPatternSize p.1 : ℝ)
    let E := firstStepFamilyPaddedPatchEnvelope D member
      (firstTreeCanonicalInputData L M p).2.2 (2 * Real.exp 1 * r)
      (firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) p) W V
    change Real.exp (12 * a * n + charge p) * (E * Real.exp (12 * a * n)) =
      Real.exp (charge p) * (E * Real.exp (12 * b * n))
    calc
      _ = E * Real.exp (12 * a * n + charge p + 12 * a * n) := by
        rw [mul_left_comm, ← Real.exp_add]
      _ = E * Real.exp (charge p + 12 * b * n) := by
        congr 2
        dsimp only [a]
        ring
      _ = _ := by rw [Real.exp_add, mul_left_comm]
  have hroot (x : HexVertex) : firstTreePatternSeries support weightedActivity k x ≤ δ :=
    hbound hβ ξ hξ (activity b) hthin hfat k (by
      rw [← hRowMass]
      exact firstStepFamilyEndpointEdges_row_le D (2 * b) (by simpa only [hRowExp] using hbrow)) x
  have hroot' (x : HexVertex) : firstTreePatternSeries support weightedActivity k' x ≤ δ := by
    refine le_trans ?_ (hroot x)
    unfold firstTreePatternSeries
    apply ENNReal.tsum_le_tsum
    intro m
    apply ENNReal.div_le_div_right _ _
    apply ENNReal.tsum_le_tsum
    intro S
    apply ENNReal.tsum_le_tsum
    intro p
    unfold firstTreePatternParentTerm
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply Finset.prod_le_prod'
    intro j _
    unfold firstTreeSupportEdge
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hedge x y
  let weighted {j : ℕ} (p : Fin (j + 1) → FirstTreeCanonicalInput) :=
    firstTreePatternTupleWeight support weightedActivity k' p * ∑ v, ∑ x ∈ support (p v), mark x
  have hfinite (j : ℕ) (p : Fin (j + 1) → FirstTreeCanonicalInput) :
      ENNReal.ofReal (Real.exp (12 * a * firstSourceTupleSize ⟨j, p⟩ +
        w * (∑ v, min m (rgPlanarPatternSize (p v).1) : ℕ))) *
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) r site ⟨j, p⟩)
          (fun j => (colour j, firstTreeOutputCoordinate site j)) a root ≤
        2 * (weighted p / ((j + 1).factorial : ℝ≥0∞)) := by
    have he := firstStepFamilySourceSeries_markedNorm_eq Q L M D member (fun _ => 1) a r site
      (fun j => (colour j, firstTreeOutputCoordinate site j)) root hdet ⟨j, p⟩
    rw [he, firstStepFamilyCanonicalSeriesTerm, firstTreeMarkedPolynomialNorm_factorial]
    have h := firstStepFamilyCanonicalCumulant_spatial_bound Q L M D member (fun _ => 1) a r
      ha.le C.externalExponent_pos.le (hab.trans (by simpa only [hExtExp] using hbe)) (hab.trans hb₁) hr
      (D.external_summable member) site hinj colour root (3 * C.ordinaryMass) u W V hgram p
    have hprod : ENNReal.ofReal (Real.exp (12 * a * firstSourceTupleSize ⟨j, p⟩ +
        w * (∑ v, min m (rgPlanarPatternSize (p v).1) : ℕ))) =
        ∏ j, reserve (p j) := by
      unfold firstSourceTupleSize
      push_cast
      simp only [reserve, charge, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), Nat.cast_min]
    refine (mul_le_mul_of_nonneg_left (ENNReal.div_le_div_right h _) bot_le).trans_eq ?_
    rw [hprod]
    dsimp only [weighted, support, activity, k', mark] at *
    simp only [div_eq_mul_inv]
    rw [show weightedActivity =
      (fun v => reserve v * firstStepFamilyCanonicalNodeActivity
        Q L M D member (fun _ => 1) a r W V v) from funext fun v => (hsizeReserve v).symm,
      ← firstSourceTupleWeight_mul]
    ring
  rw [ENNReal.tsum_sigma']
  calc
    _ ≤ ∑' m : ℕ, ∑' p : Fin (m + 1) → FirstTreeCanonicalInput,
        2 * (weighted p / ((m + 1).factorial : ℝ≥0∞)) :=
      ENNReal.tsum_le_tsum fun m => ENNReal.tsum_le_tsum (hfinite m)
    _ = 2 * (∑' m : ℕ, (∑' p : Fin (m + 1) → FirstTreeCanonicalInput, weighted p) /
        ((m + 1).factorial : ℝ≥0∞)) := by
      simp_rw [ENNReal.tsum_mul_left, div_eq_mul_inv, ENNReal.tsum_mul_right]
    _ ≤ 2 * (δ * (18 * ENNReal.ofReal (Real.exp (2 * a)))) :=
      mul_le_mul_of_nonneg_left
        (firstStepFamilyCommonOutputRootSeries_bound support weightedActivity k'
          (firstStepFamilyEndpointEdges_symm D (2 * a)) D.weights (D.externalKernel member)
          C.externalExponent (2 * a) C.externalExponent_pos.le (D.external_summable member)
          _ δ hroot') bot_le
    _ = _ := by
      dsimp only [δ]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        show (18 : ℝ≥0∞) = ENNReal.ofReal 18 by norm_num,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- The planar signed marked series has one size moment for a whole cutoff
interval. The floor controls the exceptional and thin constants. Each
actual first step pays the pressure margin at its own radius
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarMarked_sizeMoment_with_spatialReserve_diag
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (C₀ : FirstStepFamilyConstants) (r : ℝ) (hr : 0 ≤ r) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (a B rate : ℝ),
      0 < a ∧ 0 < B ∧ 0 < rate ∧ a = lastMode_planarSpatialReserve p C₀ ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C),
        p ≤ freeDimerPressure D.weights → C₀.scale ≤ C.scale →
        C.ordinaryMass = C₀.ordinaryMass → C.rowExponent = C₀.rowExponent →
        C.rowMass = C₀.rowMass → C.externalExponent = C₀.externalExponent →
        C.externalMass = C₀.externalMass →
        firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤ p / 32 →
      ∀ (member : ι)
        (d : ℕ) (site : Fin d → HexCoord), Function.Injective site →
      ∀ (colour : Fin (2*d) → Fin 4) (root : Fin (2*d)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        ENNReal.ofReal (Real.exp (12 * a * firstSourceTupleSize i)) *
          firstTreeMarkedPolynomialNorm
            (firstStepFamilyCanonicalSourceSeriesTerm Q L (matching D.weights) D member (fun _ => 1) r site i)
            (fun j => (colour j, firstTreeOutputCoordinate site j)) a root) ≤
        ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5))) := by
  obtain ⟨L, matching, a, B, rate, ha, hB, hrate, hReserve, h⟩ :=
    lastMode_movingPlanarMarked_sizeMomentWithCappedSize_with_spatialReserve_diag F hexistence hparity p hp C₀ r hr 0
  refine ⟨L, matching, a, B, rate, ha, hB, hrate, hReserve, ?_⟩
  filter_upwards [h] with β h
  intro hβ ξ hξ Q ι C D hpD hlo hOrd hRow hMass hExt hExtMass hsmall member d site hinj colour root
  let Aβ := F.slice β
  simpa only [zero_min, Finset.sum_const_zero, Nat.cast_zero, mul_zero, add_zero] using
    (h hβ ξ hξ Q D hpD hlo hOrd hRow hMass hExt hExtMass hsmall member d site hinj colour root).2

/-- The exceptional moving planar bulk row with both the spatial output
weight and the initial-size reserve (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The constants are uniform for the recorded cutoff above the fixed positive
floor with shared row and exterior bounds. -/
theorem lastMode_movingPhysicalBulkRow_spatialTail_with_spatialReserve_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (a : ℝ) :
    ∃ (a₀ c B rate : ℝ),
      0 < a₀ ∧ 0 < c ∧ 0 < B ∧ 0 < rate ∧ a₀ = lastMode_planarSpatialReserve pressure C₀ ∧ ∀ᶠ β : ℝ in atTop,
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
  intro L' M' hβ ξ hξ Q ι C D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y Γ value I row weight big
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

/-- The exceptional planar part of the physical bulk row has a single
diameter weight in the reflected reciprocal coordinates. The same bound
covers every packing and every lifted representative (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The constants are uniform for the recorded cutoff above the fixed positive
floor with shared row and exterior bounds. -/
theorem lastMode_movingPhysicalBulkRow_diameterTail_with_spatialReserve_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (a : ℝ) :
    ∃ (a₀ c B rate : ℝ),
      0 < a₀ ∧ 0 < c ∧ 0 < B ∧ 0 < rate ∧ a₀ = lastMode_planarSpatialReserve pressure C₀ ∧ ∀ᶠ β : ℝ in atTop,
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
    lastMode_movingPhysicalBulkRow_spatialTail_with_spatialReserve_diag F hexistence hparity pressure hp C₀ r hr a
  refine ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, hReserve, ?_⟩
  filter_upwards [htail] with β htail
  intro L M hβ ξ hξ Q ι C D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y Γ value I position weight big
  let Aβ := F.slice β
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
theorem lastMode_movingPhysicalBulkRow_diameterError_with_spatialReserve_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (a : ℝ) (ha : a ≤ (18 * F.shapeConstant)⁻¹) :
    ∃ (a₀ c B rate : ℝ),
      0 < a₀ ∧ 0 < c ∧ 0 < B ∧ 0 < rate ∧ a₀ = lastMode_planarSpatialReserve pressure C₀ ∧ ∀ᶠ β : ℝ in atTop,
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
    lastMode_movingPhysicalBulkRow_diameterTail_with_spatialReserve_diag F hexistence hparity pressure hp C₀ r hr a
  obtain ⟨_, _, _, _, _, _, hsplit⟩ :=
    lastMode_movingPhysicalBulkRow_tail_for_any_packing_uniform_of_cutoffFloor_diag F hexistence hparity pressure hp C₀ r hr a ha
  refine ⟨a₀, c, B, rate, ha₀, hc, hB, hrate, hReserve, ?_⟩
  filter_upwards [htail, hsplit] with β htail hsplit
  intro L M hβ ξ hξ Q ι C D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y Γ value I J fibre regular position weight
  let Aβ := F.slice β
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

theorem lastMode_movingPhysicalBulkRow_outputCollisionTail_with_spatialReserve_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ (a B rate : ℝ), 0 < a ∧ 0 < B ∧ 0 < rate ∧ a = lastMode_planarSpatialReserve pressure C₀ / 2 ∧ ∀ᶠ β : ℝ in atTop,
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
        ENNReal.ofReal (Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * (F.slice β).shapeConstant))) *
          (B * Real.exp (-rate * Real.rpow β (2 / 5)))) := by
  obtain ⟨L, matching, b, B, rate, hb, hB, hrate, hReserve, hmark⟩ :=
    lastMode_movingPlanarMarked_sizeMoment_with_spatialReserve_diag F hexistence hparity
      pressure hp C₀ r hr
  refine ⟨b / 2, 4 * B, rate, by positivity, by positivity, hrate, by rw [hReserve], ?_⟩
  filter_upwards [hmark] with β hmark
  intro L' M' hβ ξ hξ Q ι C D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y Γ value I weight colliding
  let Aβ := F.slice β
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
    let d := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * Aβ.shapeConstant)))
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    have hpoint n q p : weight n q * ‖colliding n q p‖ ≤ d * m n q p := by
      dsimp only [colliding]
      split_ifs with hq
      · unfold d m
        simp only [norm_zero, mul_zero]
        positivity
      let v := row n q p.1
      by_cases hv : Function.Injective v
      · have hper := lastMode_movingOutputCollision_period_le_treeLength Aβ hT n q p.1 hq hv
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
          rw [show d = Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * Aβ.shapeConstant))) from rfl,
            ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          change Real.sqrt ((T.scale : ℝ) / (6 * Aβ.shapeConstant)) ≤ ℓ at hper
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

end

end TiltedIsing.Impl.RG.Weak51

