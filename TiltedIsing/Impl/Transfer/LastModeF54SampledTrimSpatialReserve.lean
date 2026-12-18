-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledMemberTrim
import TiltedIsing.Impl.Transfer.HmsosTunedLastModeTailRate
import TiltedIsing.Impl.Transfer.LastModeF54SampledEndpointDegree
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkPacking
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarUniform
import TiltedIsing.Impl.RG.MovingFirstIntegrationEffectiveNorm
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkNorm
import TiltedIsing.Impl.RG.JetKernelInitialEndpointBound
import TiltedIsing.Impl.RG.CoefficientRgStatementsFirstIntegration
import TiltedIsing.Impl.RG.FirstStepFamilyDomination
import TiltedIsing.Impl.RG.FirstSourcesSizeReserve
import Mathlib.Tactic

/-! # The shared planar spatial reserve for the sampled initial trims -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal Topology BigOperators

/-- The spatial rate used in the planar marked series. It divides the
edge and pressure reserves between internal traversal and output
diameter (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def lastMode_planarSpatialReserve
    (p : ℝ) (C : FirstStepFamilyConstants) : ℝ :=
  min (min C.rowExponent (min C.externalExponent 1) / 2) (min (p / 48) 1) / 2

/-- The planar signed marked series has a spatial size moment and a
capped temperature weight at every input vertex, uniformly over a
cutoff interval. The floor controls the exceptional and thin constants. Each
actual first step pays the pressure margin at its own radius
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarMarked_sizeMomentWithCappedSize_with_spatialReserve
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (C₀ : FirstStepFamilyConstants) (r : ℝ) (hr : 0 ≤ r) (m : ℕ) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (a B rate : ℝ),
      0 < a ∧ 0 < B ∧ 0 < rate ∧ a = lastMode_planarSpatialReserve p C₀ ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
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
          A.c₀ / 2 * Real.rpow β (2 / 5) * (∑ j, min m (rgPlanarPatternSize (i.2 j).1) : ℕ))) *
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
    lastMode_cappedInputSize_patternSeries_rate A (K * Real.exp (6 * b)) (p / 2)
      (8 * C₀.rowMass) (mul_nonneg hK (Real.exp_nonneg _)) (half_pos hp)
      (by positivity [C₀.rowMass_pos]) m
  have heps : ∀ᶠ β in atTop, A.epsilon β < min ε.val ε₀ :=
    (tendsto_order.1 A.epsilon_tendsto_zero).2 _ (lt_min ε.property hε₀)
  have hR : ∀ᶠ β in atTop, 2 * R.val ≤ A.fatRadius β :=
    (tendsto_atTop.1 A.fatRadius_tendsto_top) _
  let a := b / 2
  have ha : 0 < a := half_pos hb
  have hab : 2 * a ≤ 2 * b := by dsimp [a]; linarith
  refine ⟨L, matching, a, 36 * Real.exp (2 * a) * B, rate, ha, by positivity, hrate, rfl, ?_⟩
  filter_upwards [heps, hR, hbound] with β heps hR hbound
  intro hβ ξ hξ Q ι C D hpD hscale hOrd hRowExp hRowMass hExtExp hExtMass hsmall
    member d site hinj colour root
  have hsmall' : firstStepFamilyExternalCostConstant C radius * Real.sqrt C.scale ≤ p / 32 :=
    hsmall
  have hCost : firstStepFamilyExternalCostConstant C radius = E := by
    simp only [E, firstStepFamilyExternalCostConstant, hExtExp, hExtMass]
  have hsqrt : Real.sqrt C₀.scale ≤ Real.sqrt C.scale := Real.sqrt_le_sqrt hscale
  have hsqrt₁ : Real.sqrt C.scale ≤ 1 := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (C.scale_le_half.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hmargin :
      firstNodeExponent p η (A.epsilon β) u (firstStepFamilyExternalCostConstant C radius)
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
    have hε : A.epsilon β ≤ p / 16 := heps.le.trans (min_le_right _ _)
    change -(p - η) / 2 + A.epsilon β +
      (u ^ 2 / 2 + firstStepFamilyExternalCostConstant C radius * Real.sqrt C.scale) +
      η * Real.log a ≤ -p / 4
    rw [hu₂]
    calc
      _ = -p / 2 + A.epsilon β + p / 16 / 2 +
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
    obtain ⟨Q₀, hQ₀⟩ := rgPlanarLabelledCoefficient_bounds A β hβ ξ hξ
    have hcoeff := (hQ₀ D.weights twist htwist P).2
    rw [← (firstTreeSplitCertificate_planar_eq Q Q₀ P).2] at hcoeff
    have hfat := firstNodePattern_isFat_of_fat A β hβ ξ hξ P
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
        hgram n t S p η (A.epsilon β)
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
        firstTreeThinPatternActivity A β (K * Real.exp (6 * b)) P :=
    (firstStepFamilyCanonicalThinActivity_le_of_envelope Q L M D member twist b r
      (firstStepFamilyThinConstant C radius u) W V P
      (firstStepFamilyCanonicalThinEnvelope D A L M radius u hrad hu member W V hgram β hβ ξ hξ Q
        twist htwist P)).trans (by
      unfold firstTreeThinPatternActivity
      apply ENNReal.ofReal_le_ofReal
      have hK₀ : 0 ≤ firstStepFamilyThinConstant C radius u := by
        unfold firstStepFamilyThinConstant
        positivity [C.externalMass_pos, C.ordinaryMass_pos]
      have hrβ : 0 ≤ rgFermionThinRate A β := by unfold rgFermionThinRate; positivity
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hthinK (Real.exp_nonneg _)) hrβ)
  have hfat (P : RGPlanarPattern) :
      firstStepFamilyCanonicalNodeActivity Q L M D member twist b r W V (P, true) ≤
        firstTreeFatPatternActivity A β ξ (p / 2) P :=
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
  let w := A.c₀ / 2 * Real.rpow β (2 / 5)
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
theorem lastMode_movingPlanarMarked_sizeMoment_with_spatialReserve
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (C₀ : FirstStepFamilyConstants) (r : ℝ) (hr : 0 ≤ r) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (a B rate : ℝ),
      0 < a ∧ 0 < B ∧ 0 < rate ∧ a = lastMode_planarSpatialReserve p C₀ ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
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
    lastMode_movingPlanarMarked_sizeMomentWithCappedSize_with_spatialReserve
      A hexistence hparity p hp C₀ r hr 0
  refine ⟨L, matching, a, B, rate, ha, hB, hrate, hReserve, ?_⟩
  filter_upwards [h] with β h
  intro hβ ξ hξ Q ι C D hpD hlo hOrd hRow hMass hExt hExtMass hsmall member d site hinj colour root
  simpa only [zero_min, Finset.sum_const_zero, Nat.cast_zero, mul_zero, add_zero] using
    (h hβ ξ hξ Q D hpD hlo hOrd hRow hMass hExt hExtMass hsmall member d site hinj colour root).2

/-- Uniform anchored bound for the signed first-integration kernel when
only the exterior cutoff radius varies in the numerical class. Its
spatial exponent and temperature threshold precede the radius and
weight (Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem lastMode_movingSignedAnchor_with_spatialReserve
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    (A : RGAdmissible Ξ) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (C : FirstStepFamilyConstants)
    (c : {x : ℝ // 0 < x}) :
    ∃ (a : {x : ℝ // 0 < x}) (B rate : ℝ), 0 < B ∧ 0 < rate ∧ a.val = lastMode_planarSpatialReserve p C ∧
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        {ι : Type*} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf),
        p ≤ freeDimerPressure D.weights → C.scale ≤ Cf.scale →
        Cf.ordinaryMass = C.ordinaryMass → Cf.rowExponent = C.rowExponent →
        Cf.rowMass = C.rowMass → Cf.externalExponent = C.externalExponent →
        Cf.externalMass = C.externalMass →
        firstStepFamilyExternalCostConstant Cf (2 * Real.exp 1 * c.val) *
          Real.sqrt Cf.scale ≤ p / 32 →
      ∀ (member : ι) (sites : ℕ ≃ HexCoord) (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching),
      anchoredKernelNorm (movingFirstStepSignedKernel Q D L packing 1 sites member) a c ≤
        ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5))) := by
  obtain ⟨L, matching, a, B, rate, ha, hB, hrate, hReserve, hmark⟩ :=
    lastMode_movingPlanarMarked_sizeMoment_with_spatialReserve A hexistence hparity
      p hp C c.val c.property.le
  refine ⟨⟨a, ha⟩, B, rate, hB, hrate, hReserve, ?_⟩
  filter_upwards [hmark] with β hmark
  intro hβ ξ hξ Q ι Cf D hpD hscale hOrd hRowExp hRowMass hExtExp hExtMass hcost member sites L' packing
  let M := matching D.weights
  rw [← lastMode_movingSignedKernel_eq_of_patchChoice Q L L' M packing D member 1 sites]
  refine movingFirstStepSignedKernel_anchoredNorm_le_of_marked Q L M D member sites
    ⟨a, ha⟩ c _ ENNReal.ofReal_ne_top ?_
  intro n root
  let site := firstTreeWindowSite sites n
  let colour (j : Fin (2 * n)) := (firstTreeWindowOutput sites n j).1
  have hout : (fun j => (colour j, firstTreeOutputCoordinate site j)) = firstTreeWindowOutput sites n :=
    funext fun j => Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
  let f (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
    firstTreeMarkedPolynomialNorm
      (firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) c.val site i)
      (fun j => (colour j, firstTreeOutputCoordinate site j)) a root
  have hf : (fun i => firstTreeMarkedPolynomialNorm
      (firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) c.val
        (firstTreeWindowSite sites n) i) (firstTreeWindowOutput sites n) a root) = f := by
    funext i
    dsimp only [f, site]
    rw [hout]
  change (∑' i, _) ≤ _
  rw [show (∑' i, firstTreeMarkedPolynomialNorm
      (firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) c.val
        (firstTreeWindowSite sites n) i) (firstTreeWindowOutput sites n) a root) = _ from congrArg tsum hf]
  calc
    _ ≤ ∑' i, ENNReal.ofReal (Real.exp (12 * a * firstSourceTupleSize i)) * f i := by
      apply ENNReal.tsum_le_tsum
      intro i
      apply le_mul_of_one_le_left bot_le
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
    _ ≤ _ := hmark hβ ξ hξ Q D hpD hscale hOrd hRowExp hRowMass hExtExp hExtMass hcost member n site
      (sites.injective.comp Fin.val_injective) colour root

set_option backward.isDefEq.respectTransparency false in
/-- The compensated initial trim at a whole exterior cutoff interval.
The degree and spatial reserves and temperature threshold are fixed before
the member. The local compensation is that of the signed first step.
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem lastMode_sampledInitialTrim_with_spatialReserve
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    (A : RGAdmissible Ξ) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (C₀ : FirstStepFamilyConstants) (c : {x : ℝ // 0 < x}) :
    ∃ (a : {x : ℝ // 0 < x}) (rate : ℝ), 0 < rate ∧ a.val = lastMode_planarSpatialReserve p C₀ ∧
    ∀ (C : JetFlowConstants), @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C →
      ∀ (ε : ConditionalRGDegreeParameter), C.ρ ≤ ε.val⁻¹ →
      ∀ (lo hi η Cd b : ℝ), 0 < lo → hi ≤ 1 → 0 < η → 0 < Cd → 0 < b → b < rate →
        4 / ε.val * Real.sqrt hi ≤ c.val →
        2 * C.κ * Real.sqrt hi + η ≤ a.val →
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        {ι : Type*} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf),
        p ≤ freeDimerPressure D.weights → C₀.scale ≤ Cf.scale →
        Cf.ordinaryMass = C₀.ordinaryMass → Cf.rowExponent = C₀.rowExponent →
        Cf.rowMass = C₀.rowMass → Cf.externalExponent = C₀.externalExponent →
        Cf.externalMass = C₀.externalMass →
        firstStepFamilyExternalCostConstant Cf (2 * Real.exp 1 * c.val) *
          Real.sqrt Cf.scale ≤ p / 32 →
      ∀ (member : ι) (sites : ℕ ≃ HexCoord) (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
        (P : AdaptedInfraredCutoffData) (y : PhysicalChartParameter),
      let s := infraredScale P.shell 0
      lo ≤ s → s ≤ hi →
      ∀ (a₁ c₁ radius : {x : ℝ // 0 < x})
        (hsep : ∀ ν ν', ν ≠ ν' → 2 * radius.val < momentumTorusDistance (P.shell.p ν) (P.shell.p ν'))
        (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D L packing 1 sites member) a₁ c₁ ≠ ⊤),
      let W := movingFirstStepPhysicalInteraction Q L packing D member sites a₁ c₁ radius P.shell.p hsep hK
      let V := coefficientRgCompensatedInitialInteraction W.toJetKernel s y
      let δ := Cd * Real.exp (-b * Real.rpow β (2 / 5))
      W.toJetKernel.FiniteAt C.κ C.ρ s ∧ V.FiniteAt C.κ C.ρ s ∧
        (@JetKernel.trim lastMode_commonF54SamplingKernel _ V P.shell 0).normAt C.κ C.ρ s ≤
          ENNReal.ofReal (3 * C.cS * δ) := by
  obtain ⟨a, B, rate, hB, hrate, hReserve, hanchor⟩ :=
    lastMode_movingSignedAnchor_with_spatialReserve A hexistence hparity p hp C₀ c
  refine ⟨a, rate, hrate, hReserve, ?_⟩
  intro C hcalc ε hρε lo hi η Cd b hlo hhi hη hCd _hb hbrate hdegree hmargin
  let K := 16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (lo ^ 2)⁻¹
  have hK₀ : 0 ≤ K := by dsimp [K]; positivity
  have hsmall : ∀ᶠ β : ℝ in atTop,
      K * B * Real.exp (-(rate - b) * Real.rpow β (2 / 5)) < Cd :=
    (firstBulkRate_tendsto_zero (K * B) (rate - b) (sub_pos.mpr hbrate)).eventually (gt_mem_nhds hCd)
  filter_upwards [hanchor, hsmall] with β hanchor hsmall
  intro hβ ξ hξ Q ι Cf D hpD hcutoffFloor hOrd hRowExp hRowMass hExtExp hExtMass hcost
    member sites L packing P y s hslo hshi a₁ c₁ radius hsep hK W V δ
  have hs := hlo.trans_le hslo
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hκs : 2 * C.κ * Real.sqrt s + η ≤ a.val := by
    have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hshi)
      (show 0 ≤ 2 * C.κ by positivity [C.κ_pos])
    linarith only [h, hmargin]
  have hdegrees := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hshi)
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) ε.property.1.le)).trans hdegree
  have hcoeff := lastMode_sampledEndpointNorm_le_of_scaledDegree
    (movingFirstStepSignedKernel Q D L packing 1 sites member)
    P.shell.p ε ⟨s, hs⟩ ⟨C.κ, C.κ_pos⟩ η a c (hshi.trans hhi) hη hκs hdegrees
  have hscale : (s ^ 2)⁻¹ ≤ (lo ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hlo.le hslo 2)
  have hfactor : 16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s ^ 2)⁻¹ ≤ K :=
    mul_le_mul_of_nonneg_left hscale (by positivity)
  have hδ : K * (B * Real.exp (-rate * Real.rpow β (2 / 5))) ≤ δ := by
    rw [show -rate * Real.rpow β (2 / 5) =
      -(rate - b) * Real.rpow β (2 / 5) + -b * Real.rpow β (2 / 5) by ring, Real.exp_add]
    change K * (B * (_ * _)) ≤ Cd * _
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall.le (Real.exp_pos _).le
  have hw : conditionalRGInfraredEndpointNorm ε ⟨s, hs⟩ ⟨C.κ, C.κ_pos⟩ W.kernel ≤
      ENNReal.ofReal δ := by
    change conditionalRGInfraredEndpointNorm ε ⟨s, hs⟩ ⟨C.κ, C.κ_pos⟩
      (coefficientRgTorusFirstStepOrderedBulkKernel
        (movingFirstStepSignedKernel Q D L packing 1 sites member) P.shell.p) ≤ ENNReal.ofReal δ
    rw [coefficientRgTorusFirstStepOrderedBulkKernel_endpointNorm]
    refine hcoeff.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal hfactor)
      (hanchor hβ ξ hξ Q D hpD hcutoffFloor hOrd hRowExp hRowMass hExtExp hExtMass hcost
        member sites L packing)).trans ?_)
    rw [← ENNReal.ofReal_mul hK₀]
    exact ENNReal.ofReal_le_ofReal hδ
  have hfin : W.toJetKernel.FiniteAt C.κ C.ρ s :=
    ((normAt_le_initialMomentNorm W.toJetKernel C.κ C.ρ s hs.le).trans
      ((W.initialMomentNorm_le_endpointNorm ε ⟨s, hs⟩ ⟨C.κ, C.κ_pos⟩ C.ρ hρ.le hρε).trans
        hw)).trans_lt ENNReal.ofReal_lt_top
  exact ⟨hfin, hfin.add (JetKernel.localize_finiteAt P.shell.p C.κ C.ρ s
    (coefficientRgCompensatingJet y)) hs.le,
    lastMode_compensatedInitialTrim_le_of_endpoint C hcalc P W
      (coefficientRgCompensatingJet y) ε δ hρε hfin hw⟩

set_option backward.isDefEq.respectTransparency false in
/-- Both trims at the same compensated member are uniform over the
exterior cutoff interval. The calculus reserves and temperature threshold
precede the physical radius and member (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem lastMode_sampledMemberInitialTrims_with_spatialReserve
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    (A : RGAdmissible Ξ) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (Cf : FirstStepFamilyConstants)
    (c : {x : ℝ // 0 < x}) :
    ∃ (a : {x : ℝ // 0 < x}) (rate : ℝ), 0 < rate ∧ a.val = lastMode_planarSpatialReserve p Cf ∧
    ∀ (C Cvac : JetFlowConstants),
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C →
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac →
      Cvac.κ = C.κ →
      ∀ (ε : ConditionalRGDegreeParameter), C.ρ ≤ ε.val⁻¹ → Cvac.ρ ≤ ε.val⁻¹ →
      ∀ (MP : CoefficientRgMatchedFlowParameters) (lo hi η : ℝ),
        0 < lo → hi ≤ 1 → 0 < η → MP.cd < rate →
        4 / ε.val * Real.sqrt hi ≤ c.val →
        2 * C.κ * Real.sqrt hi + η ≤ a.val →
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁),
        p ≤ freeDimerPressure D.weights → Cf.scale ≤ C₁.scale →
        C₁.ordinaryMass = Cf.ordinaryMass → C₁.rowExponent = Cf.rowExponent →
        C₁.rowMass = Cf.rowMass → C₁.externalExponent = Cf.externalExponent →
        C₁.externalMass = Cf.externalMass →
        firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * c.val) *
          Real.sqrt C₁.scale ≤ p / 32 →
      ∀ (member : ι) (sites : ℕ ≃ HexCoord) (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
        (P : AdaptedInfraredCutoffData) (y : PhysicalChartParameter),
      let s := infraredScale P.shell 0
      lo ≤ s → s ≤ hi →
      ∀ (hsep : ∀ ν ν', ν ≠ ν' →
        2 * MP.r.val < momentumTorusDistance (P.shell.p ν) (P.shell.p ν'))
        (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D L packing 1 sites member)
          MP.a MP.c ≠ ⊤),
      let W := movingFirstStepPhysicalInteraction Q L packing D member sites
        MP.a MP.c MP.r P.shell.p hsep hK
      ∀ (V : JetKernel P.shell.p), V = coefficientRgCompensatedInitialInteraction W.toJetKernel s y →
      let δ := coefficientRgMovingScale MP.Cd MP.cd β
      W.toJetKernel.FiniteAt C.κ C.ρ s ∧ V.FiniteAt C.κ C.ρ s ∧
        (@JetKernel.trim lastMode_commonF54SamplingKernel _ V P.shell 0).normAt C.κ C.ρ s ≤
          ENNReal.ofReal (3 * C.cS * δ) ∧
        (@JetKernel.trim lastMode_commonF54SamplingKernel _ V P.shell 0).normAt Cvac.κ Cvac.ρ s ≤
          ENNReal.ofReal (3 * Cvac.cS * δ) := by
  obtain ⟨a, rate, hrate, hReserve, htrim⟩ :=
    lastMode_sampledInitialTrim_with_spatialReserve A hexistence hparity p hp Cf c
  refine ⟨a, rate, hrate, hReserve, ?_⟩
  intro C Cvac hC hCvac hκ ε hρε hρvac MP lo hi η hlo hhi hη hrate' hdegree hmargin
  have hmarginVac : 2 * Cvac.κ * Real.sqrt hi + η ≤ a.val := by rwa [hκ]
  filter_upwards [htrim C hC ε hρε lo hi η MP.Cd MP.cd
      hlo hhi hη MP.Cd_pos MP.cd_pos hrate' hdegree hmargin,
    htrim Cvac hCvac ε hρvac lo hi η MP.Cd MP.cd
      hlo hhi hη MP.Cd_pos MP.cd_pos hrate' hdegree hmarginVac] with β htrim htrimVac
  intro hβ ξ hξ Q ι C₁ D hpD hscale hOrd hRowExp hRowMass hExtExp hExtMass hcost
    member sites L packing P y s hslo hshi hsep hK W V hV δ
  have h := htrim hβ ξ hξ Q D hpD hscale hOrd hRowExp hRowMass hExtExp hExtMass hcost
    member sites L packing P y hslo hshi MP.a MP.c MP.r hsep hK
  have hv := htrimVac hβ ξ hξ Q D hpD hscale hOrd hRowExp hRowMass hExtExp hExtMass hcost
    member sites L packing P y hslo hshi MP.a MP.c MP.r hsep hK
  subst V
  exact ⟨h.1, h.2.1, h.2.2, hv.2.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Both input trims use the same first-step data, packing, exact
compensation and moving scale of the common matched-flow parameter
record. The temperature threshold precedes the physical member
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem lastMode_sampledMemberInitialTrims_with_spatialReserve_atCutoff
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    (A : RGAdmissible Ξ) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (Cf : FirstStepFamilyConstants)
    (c : {x : ℝ // 0 < x})
    (hcost : firstStepFamilyExternalCostConstant Cf (2 * Real.exp 1 * c.val) *
      Real.sqrt Cf.scale ≤ p / 32) :
    ∃ (a : {x : ℝ // 0 < x}) (rate : ℝ), 0 < rate ∧ a.val = lastMode_planarSpatialReserve p Cf ∧
    ∀ (C Cvac : JetFlowConstants),
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C →
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac →
      Cvac.κ = C.κ →
      ∀ (ε : ConditionalRGDegreeParameter), C.ρ ≤ ε.val⁻¹ → Cvac.ρ ≤ ε.val⁻¹ →
      ∀ (MP : CoefficientRgMatchedFlowParameters) (lo hi η : ℝ),
        0 < lo → hi ≤ 1 → 0 < η → MP.cd < rate →
        4 / ε.val * Real.sqrt hi ≤ c.val →
        2 * C.κ * Real.sqrt hi + η ≤ a.val →
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        {ι : Type*} (D : FirstStepFamilyData ι Cf), p ≤ freeDimerPressure D.weights →
      ∀ (member : ι) (sites : ℕ ≃ HexCoord) (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
        (P : AdaptedInfraredCutoffData) (y : PhysicalChartParameter),
      let s := infraredScale P.shell 0
      lo ≤ s → s ≤ hi →
      ∀ (hsep : ∀ ν ν', ν ≠ ν' →
        2 * MP.r.val < momentumTorusDistance (P.shell.p ν) (P.shell.p ν'))
        (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D L packing 1 sites member)
          MP.a MP.c ≠ ⊤),
      let W := movingFirstStepPhysicalInteraction Q L packing D member sites
        MP.a MP.c MP.r P.shell.p hsep hK
      ∀ (V : JetKernel P.shell.p), V = coefficientRgCompensatedInitialInteraction W.toJetKernel s y →
      let δ := coefficientRgMovingScale MP.Cd MP.cd β
      W.toJetKernel.FiniteAt C.κ C.ρ s ∧ V.FiniteAt C.κ C.ρ s ∧
        (@JetKernel.trim lastMode_commonF54SamplingKernel _ V P.shell 0).normAt C.κ C.ρ s ≤
          ENNReal.ofReal (3 * C.cS * δ) ∧
        (@JetKernel.trim lastMode_commonF54SamplingKernel _ V P.shell 0).normAt Cvac.κ Cvac.ρ s ≤
          ENNReal.ofReal (3 * Cvac.cS * δ) := by
  obtain ⟨a, rate, hrate, hReserve, h⟩ :=
    lastMode_sampledMemberInitialTrims_with_spatialReserve A hexistence hparity p hp Cf c
  refine ⟨a, rate, hrate, hReserve, ?_⟩
  intro C Cvac hC hCvac hκ ε hρε hρvac MP lo hi η hlo hhi hη hrate' hdegree hmargin
  filter_upwards [h C Cvac hC hCvac hκ ε hρε hρvac MP lo hi η hlo hhi hη hrate' hdegree hmargin]
    with β h
  intro hβ ξ hξ Q ι D hpD
  exact h hβ ξ hξ Q D hpD le_rfl rfl rfl rfl rfl rfl hcost

end TiltedIsing.Impl.Transfer
