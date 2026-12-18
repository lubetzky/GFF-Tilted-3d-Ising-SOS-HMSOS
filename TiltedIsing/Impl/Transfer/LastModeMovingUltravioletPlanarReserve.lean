-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkRow
public import TiltedIsing.Impl.RG.MovingFirstIntegrationCoefficientBounds
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarUniform
import TiltedIsing.Impl.Transfer.HmsosTunedLastModeTailRate
import TiltedIsing.Impl.RG.FirstStepFamilyDomination
import TiltedIsing.Impl.RG.FirstSourcesSizeReserve
import Mathlib.Tactic

/-! # The size reserve in the moving planar marked series -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal Topology

/-- The planar signed marked series has a spatial size moment and a
capped temperature weight at every input vertex, uniformly over a
cutoff interval. The floor controls the exceptional and thin constants. Each
actual first step pays the pressure margin at its own radius
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarMarked_sizeMomentWithCappedSize_uniform_of_cutoffFloor
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (C₀ : FirstStepFamilyConstants) (r : ℝ) (hr : 0 ≤ r) (m : ℕ) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (a B rate : ℝ),
      0 < a ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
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
  obtain ⟨b, hb, hbedge, hreserve, _⟩ := firstTreeSpatialExponent_exists
    (min C₀.rowExponent (min C₀.externalExponent 1)) (p / 4)
    (lt_min C₀.rowExponent_pos (lt_min C₀.externalExponent_pos zero_lt_one)) (by positivity)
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
  refine ⟨L, matching, a, 36 * Real.exp (2 * a) * B, rate, ha, by positivity, hrate, ?_⟩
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
theorem lastMode_movingPlanarMarked_sizeMoment_uniform_of_cutoffFloor
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (C₀ : FirstStepFamilyConstants) (r : ℝ) (hr : 0 ≤ r) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (a B rate : ℝ),
      0 < a ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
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
  obtain ⟨L, matching, a, B, rate, ha, hB, hrate, h⟩ :=
    lastMode_movingPlanarMarked_sizeMomentWithCappedSize_uniform_of_cutoffFloor
      A hexistence hparity p hp C₀ r hr 0
  refine ⟨L, matching, a, B, rate, ha, hB, hrate, ?_⟩
  filter_upwards [h] with β h
  intro hβ ξ hξ Q ι C D hpD hlo hOrd hRow hMass hExt hExtMass hsmall member d site hinj colour root
  simpa only [zero_min, Finset.sum_const_zero, Nat.cast_zero, mul_zero, add_zero] using
    (h hβ ξ hξ Q D hpD hlo hOrd hRow hMass hExt hExtMass hsmall member d site hinj colour root).2

/-- The moving planar marked logarithmic coefficients retain an exponential
moment in the total initial size. Half of the spatial exponent remains
available for the exterior support. The packing scale, rates and
temperature threshold precede the weight and fast member
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarMarked_sizeMoment_uniform_of_pressureFloor
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (C : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 ≤ r)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤
      p / 32) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (a B rate : ℝ),
      0 < a ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        {ι : Type*} (D : FirstStepFamilyData ι C), p ≤ freeDimerPressure D.weights →
      ∀ (member : ι)
        (d : ℕ) (site : Fin d → HexCoord), Function.Injective site →
      ∀ (colour : Fin (2*d) → Fin 4) (root : Fin (2*d)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        ENNReal.ofReal (Real.exp (12 * a * firstSourceTupleSize i)) *
          firstTreeMarkedPolynomialNorm
            (firstStepFamilyCanonicalSourceSeriesTerm Q L (matching D.weights) D member (fun _ => 1) r site i)
            (fun j => (colour j, firstTreeOutputCoordinate site j)) a root) ≤
        ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5))) := by
  obtain ⟨L, matching, a, B, rate, ha, hB, hrate, h⟩ :=
    lastMode_movingPlanarMarked_sizeMoment_uniform_of_cutoffFloor A hexistence hparity p hp C r hr
  refine ⟨L, matching, a, B, rate, ha, hB, hrate, ?_⟩
  filter_upwards [h] with β h
  intro hβ ξ hξ Q ι D hpD
  exact h hβ ξ hξ Q D hpD le_rfl rfl rfl rfl rfl rfl hsmall

/-- The moving planar marked logarithmic coefficients retain an exponential
moment in the total initial size. Half of the spatial exponent remains
available for the exterior support (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarMarked_sizeMoment_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (r : ℝ) (hr : 0 ≤ r)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤
      freeDimerPressure D.weights / 32) :
    ∃ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (a B rate : ℝ),
      0 < a ∧ 0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) (member : ι)
        (d : ℕ) (site : Fin d → HexCoord), Function.Injective site →
      ∀ (colour : Fin (2*d) → Fin 4) (root : Fin (2*d)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        ENNReal.ofReal (Real.exp (12 * a * firstSourceTupleSize i)) *
          firstTreeMarkedPolynomialNorm
            (firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) r site i)
            (fun j => (colour j, firstTreeOutputCoordinate site j)) a root) ≤
        ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5))) := by
  obtain ⟨L, matching, a, B, rate, ha, hB, hrate, hbound⟩ :=
    lastMode_movingPlanarMarked_sizeMoment_uniform_of_pressureFloor A hexistence hparity
      (freeDimerPressure D.weights) (fatPatternPositivePressure D.weights).2 C r hr hsmall
  exact ⟨L, matching D.weights, a, B, rate, ha, hB, hrate,
    hbound.mono fun _ h hβ ξ hξ Q => h hβ ξ hξ Q D le_rfl⟩

end TiltedIsing.Impl.Transfer
