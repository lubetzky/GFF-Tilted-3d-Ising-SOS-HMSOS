-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBShortLagSelectedH3
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryTransfer
public import TiltedIsing.Impl.RG.RouteBKeptTrajectory
public import TiltedIsing.Impl.RG.RouteBSelectedScalarProfileMatching
public import TiltedIsing.Impl.RG.RouteBReferencePlaneSeed
import TiltedIsing.Impl.RG.RouteBSelectedExitOfColourOrderSums
import TiltedIsing.Impl.RG.RouteBReferencePhysicalPeriodicExit
import TiltedIsing.Impl.RG.FiniteWindowMarkedSectorJoin
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedVacuumGuard
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedScalarEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsOccurrences
import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrencePricedCutoff
import all TiltedIsing.Impl.RG.SelectedWindowEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowTestedExterior
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim
import all TiltedIsing.Impl.RG.FiniteWindowMarkedModeBlocks
import all TiltedIsing.Impl.RG.FiniteWindowModeSum
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import all TiltedIsing.Impl.RG.ReferenceUVTorusProjectionNorm

/-! # The physical scalar exit on the coupled kept words -/

public section

open Filter MeasureTheory Set TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann
open scoped BigOperators ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3 TiltedIsing.Impl.Height

private theorem transferWord_coord_sum
    (w : Window) {f n : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (q : Fin n → ℤ × ℤ) {I : Type*} (s : Finset I)
    (A : I → VM f n) (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    (basis _).coord u (finiteWindowTransferWord w β dirs q (∑ i ∈ s, A i)) =
      ∑ i ∈ s, (basis _).coord u (finiteWindowTransferWord w β dirs q (A i)) := by
  classical
  let c := packet7InitialRadius w.D
  let T := c / 2 * w.L
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
  let d (l : Fin f) : List (ℝ × ℝ) := (dirs l).map ![(1,0),(0,1)]
  let F (y : (Fin f ⊕ Fin n) → ℝ × ℝ) :=
    nativeOrdinaryLabelledRetainedRead c w.L T a ((basis _).coord u) β d (y ∘ Sum.inl) *
      ∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q l))⁻¹
  obtain ⟨hF, M, hM⟩ := finiteWindowTransferTest_measurable_bounded c w.L T a u β d q
  have hInt (μ : VM f n) : (referenceUV_restoreCoefficient T μ).Integrable F := by
    let : IsFiniteMeasure (referenceUV_restoreCoefficient T μ).variation :=
      complexMeasure_isFiniteMeasure_variation _
    exact Integrable.of_bound hF.aestronglyMeasurable M (Eventually.of_forall hM)
  simp_rw [finiteWindowTransferWord_coord]
  change (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ;
    referenceUV_restoreCoefficient T (∑ i ∈ s, A i)]) =
      ∑ i ∈ s, ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (A i)]
  rw [referenceUV_restoreCoefficient_finsetSum T s A
    (fun i _ => complexMeasure_isFiniteMeasure_variation (A i)),
    VectorMeasure.integral_finsetSum_vectorMeasure (fun i _ => hInt (A i))]

private theorem mixedDerivative_sum_directions
    {n : ℕ} {E : Type*} [Fintype E]
    (f : (Fin n → E → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0)
    (A : Fin n → Bool → E → ℂ) (c : Fin n → Bool → ℂ) :
    gmt20MixedDerivative (fun t => f (fun i e => t i * ∑ χ, c i χ * A i χ e)) =
      ∑ ω : Fin n → Bool, (∏ i, c i (ω i)) *
        gmt20MixedDerivative (fun t => f (fun i e => t i * A i (ω i) e)) := by
  classical
  let L (a : Fin n → E → ℂ) := modeAmplitudeAllLinearMap a
  let d (i : Fin n) (χ : Bool) (k : Fin n) (e : E) :=
    if k = i then A k χ e else 0
  let M := iteratedFDeriv ℂ n f 0
  have hL (a : Fin n → E → ℂ) (i k : Fin n) (e : E) :
      L a (Pi.single i 1) k e = if k = i then a k e else 0 := by
    by_cases h : k = i <;> simp [L, modeAmplitudeAllLinearMap, h]
  have hSum (i : Fin n) :
      L (fun k e => ∑ χ, c k χ * A k χ e) (Pi.single i 1) =
        ∑ χ, c i χ • d i χ := by
    ext k e
    rw [hL]
    by_cases h : k = i
    · subst k
      simp [d]
    · simp [d, h]
  have hDir (ω : Fin n → Bool) (i : Fin n) :
      L (fun k => A k (ω k)) (Pi.single i 1) = d i (ω i) := by
    ext k e
    rw [hL]
    by_cases h : k = i
    · subst k
      simp [d]
    · simp [d, h]
  change gmt20MixedDerivative (fun t => f (L _ t)) =
    ∑ ω : Fin n → Bool, (∏ i, c i (ω i)) * gmt20MixedDerivative (fun t => f (L _ t))
  simp_rw [markedMixedDerivative_comp_linear _ f hf, hSum, hDir]
  change M (fun i => ∑ χ ∈ (Finset.univ : Finset Bool), c i χ • d i χ) = _
  rw [M.map_sum_finset]
  simp only [Fintype.piFinset_univ, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, M]

/-- Coupling each ordered slot sends the chirality-selected flat reads to
flat reads at the supplied physical coupling. -/
theorem P267FlatPreparedJetsUpTo.coupledWords
    {w : Window} {g : ℝ} {j cap : ℕ} {U : SelectedPlaneWords}
    (h : P267FlatPreparedJetsUpTo w g j cap U
      (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0))
    (c : Fin 3 → Bool → ℂ)
    (hVac : ∀ k ≤ j, scalarPart (packet9PilotAmplitudeHistory w g
      (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 k) ≠ 0) :
    P267FlatPreparedJetsUpTo w g j cap (routeBScalarCoupledWords U c) c := by
  classical
  unfold P267FlatPreparedJetsUpTo
  intro r T Q b prep K n hn B col q hB u hu he hPhi hQ hTransfer
  let J : Fin n → Bool → 𝓢(ReferenceSamplingPlane, ℂ) := fun _ _ => (w.L : ℂ) • B
  let F (A : Fin n → PilotEntry w → ℂ) :=
    b.coord u (Q (prep (logNormalized (packet9PilotAmplitudeHistory w g J A j))))
  let χ (e : PilotEntry w) : Bool := decide (e.2.2 = 1)
  let cut (i : Fin n) (e : PilotEntry w) :=
    if e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0
  let A (i : Fin n) (η : Bool) (e : PilotEntry w) := if χ e = η then cut i e else 0
  let probe (weight : Fin n → Bool → ℂ) (t : Fin n → ℂ) :=
    b.coord u (Q (prep (logNormalized (packet9PilotAmplitudeHistory w g
      (fun i η => weight i η • J i η) (fun i e => t i * cut i e) j))))
  have hProbe (weight : Fin n → Bool → ℂ) (t : Fin n → ℂ) :
      probe weight t = F (fun i e => t i * (weight i (χ e) * cut i e)) := by
    dsimp only [probe, F]
    have hSamples (i : Fin n) (e : PilotEntry w) :
        packet9AdaptedSpatialFourierAt w.D w.L (fun i η => weight i η • J i η)
          i e.2.2 e.1.val e.2.1.val =
        weight i (χ e) * packet9AdaptedSpatialFourierAt w.D w.L J i e.2.2 e.1.val e.2.1.val := by
      rw [packet9AdaptedSpatialFourierAt_eq_bare w.D w.pos,
        packet9AdaptedSpatialFourierAt_eq_bare w.D w.pos]
      let p := (packet7C3Parameters w.D).modeMomentum w.L e.2.1.val -
        (packet7C3Parameters w.D).modeMomentum w.L e.1.val
      change packet8ProfileBase (weight i (χ e) • J i (χ e)) (fun _ => 1) e.2.2 p =
        weight i (χ e) * packet8ProfileBase (J i (χ e)) (fun _ => 1) e.2.2 p
      exact packet8ProfileBase_smul _ _ _ _ _
    rw [packet9PilotAmplitudeHistory_eq_of_profileSamples w g _ J _ _ hSamples]
    have hA : (fun i e => (t i * cut i e) * weight i (χ e)) =
        fun i e => t i * (weight i (χ e) * cut i e) := by
      funext i e
      ring
    rw [hA]
  have hVacJ (k : ℕ) (hk : k ≤ j) : scalarPart (packet9PilotAmplitudeHistory w g J 0 k) ≠ 0 := by
    rw [finiteWindowAmplitudeHistory_zero_eq_ordinaryAmplitudeHistory]
    exact hVac k hk
  have hAna := packet9PilotAmplitudeShellInput_algCoordsAnalytic w g J j
    (packet9PilotAmplitudeHistory_algCoordsAnalytic_of_vacuumPrefix w g J j
      (fun k hk => hVacJ k hk.le)) (hVacJ j le_rfl)
  have hF : AnalyticAt ℂ F 0 := (packet9PilotCoordsLinearMap Q.toLinearMap hAna) u
  have hChirality : Function.Injective packet9MarkedChiralityColour := by
    intro x y hxy
    cases x <;> cases y <;> simp [packet9MarkedChiralityColour] at hxy ⊢
  have hWeighted : probe (fun i => c (col i)) =
      fun t => F (fun i e => t i * ∑ η, c (col i) η * A i η e) := by
    funext t
    rw [hProbe]
    congr 1
    funext i e
    cases hχ : χ e <;> simp [A, hχ]
  have hSelected (ω : Fin n → Bool) :
      probe (fun i η => if packet9MarkedChiralityColour (ω i) = packet9MarkedChiralityColour η
        then 1 else 0) = fun t => F (fun i e => t i * A i (ω i) e) := by
    funext t
    rw [hProbe]
    congr 1
    funext i e
    simp only [hChirality.eq_iff, A]
    by_cases hχ : χ e = ω i
    · simp [hχ]
    · simp [hχ, Ne.symm hχ]
  change HasSum _ (gmt20MixedDerivative (probe (fun i => c (col i))))
  rw [hWeighted, mixedDerivative_sum_directions F hF A (fun i => c (col i))]
  have hS (ω : Fin n → Bool) := h n hn B (packet9MarkedChiralityColour ∘ ω) q
    hB u hu he hPhi hQ hTransfer
  have hS' (ω : Fin n → Bool) : HasSum (fun p : SelectedScalarInputWord =>
      b.coord u (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
        q (U p.1.val n p.2 (packet9MarkedChiralityColour ∘ ω))))
      (gmt20MixedDerivative (fun t => F (fun i e => t i * A i (ω i) e))) := by
    rw [← hSelected]
    exact hS ω
  refine (hasSum_sum fun ω (_ : ω ∈ (Finset.univ : Finset (Fin n → Bool))) =>
    (hS' ω).mul_left (∏ i, c (col i) (ω i))).congr_fun ?_
  intro p
  change (basis _).coord u (finiteWindowTransferWord w (Prod.fst ∘ p.2)
    (selectedPlaneDirections ∘ p.2) q (routeBScalarCoupledWords U c p.1.val n p.2 col)) = _
  rw [routeBScalarCoupledWords, transferWord_coord_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  let : IsFiniteMeasure (U p.1.val n p.2 (packet9MarkedChiralityColour ∘ ω)).variation :=
    complexMeasure_isFiniteMeasure_variation _
  exact finiteWindowTransferWord_coord_smul w _ _ q _ _ u

/-- The coupled table reads the conserving two-slot sectors at the transported coupling. -/
theorem P267FlatPreparedJetsUpTo.conservingSectorJetsAt_coupledWords
    {w : Window} {g : ℝ} {j cap : ℕ} {U : SelectedPlaneWords}
    (h : P267FlatPreparedJetsUpTo w g j cap U
      (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0))
    (hCap : 2 ≤ cap) (hj : j ≤ jointStop w) (c : Fin 3 → Bool → ℂ)
    (hVac : ∀ k ≤ j, scalarPart (packet9PilotAmplitudeHistory w g
      (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 k) ≠ 0)
    (hCoupledReg : ∀ (B : 𝓢(ReferenceSamplingPlane, ℂ)) (col : Fin 2 → Fin 3),
      ScalarHistoryRegularity w g (packet9BareProfileFourier
        (fun i χ => c (col i) χ • ((w.L : ℂ) • B)) (packet9InitialDensity w.D g)) (jointStop w)) :
    P267ConservingSectorJetsAt w g j (routeBScalarCoupledWords U c) c :=
  (h.coupledWords c hVac).to_two_of_regularity hCap hj hCoupledReg

private theorem weightedVariation_sum_smul_le {X I : Type*} [MeasurableSpace X] [Fintype I]
    (F : X → ℝ≥0∞) (a : I → ℂ) (μ : I → VectorMeasure X ℂ) :
    (∫⁻ x, F x ∂(∑ i, a i • μ i).variation) ≤
      ∑ i, ‖a i‖ₑ * ∫⁻ x, F x ∂(μ i).variation := by
  refine (variation_sum_integral_le F Finset.univ (fun i => a i • μ i)).trans_eq ?_
  simp only [VectorMeasure.variation_smul, lintegral_smul_measure,
    ENNReal.smul_def, enorm_eq_nnnorm, smul_eq_mul]

private theorem tendsto_etvDist_sum_smul {X I A : Type*} [MeasurableSpace X] [Fintype I]
    {l : Filter A} (a : I → ℂ) (U : A → I → VectorMeasure X ℂ) (V : I → VectorMeasure X ℂ)
    (h : ∀ i, Tendsto (fun k => VectorMeasure.etvDist (U k i) (V i)) l (𝓝 0)) :
    Tendsto (fun k => VectorMeasure.etvDist (∑ i, a i • U k i) (∑ i, a i • V i)) l (𝓝 0) := by
  have hsum : Tendsto (fun k => ∑ i, ‖a i‖ₑ * VectorMeasure.etvDist (U k i) (V i)) l (𝓝 0) := by
    simpa only [mul_zero, Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ =>
        ENNReal.Tendsto.const_mul (h i) (Or.inr (by simp)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) fun k => ?_
  change ((∑ i, a i • U k i) - ∑ i, a i • V i).variation univ ≤ _
  rw [← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  simpa only [lintegral_one, VectorMeasure.etvDist] using weightedVariation_sum_smul_le (fun _ : X => 1) a
    (fun i => U k i - V i)

private noncomputable def colourPrice (K : ℝ) (M : PlaneInputIndex → ℝ≥0∞) :
    PlaneInputIndex → ℝ≥0∞ :=
  fun ⟨f,n,β,_⟩ => ENNReal.ofReal K ^ n * ∑ col : Fin n → Fin 3, M ⟨f,n,β,col⟩

private theorem coupled_wordMass_le_colourPrice {f n : ℕ}
    (K : ℝ) (c : Fin 3 → Bool → ℂ) (hc : ∀ i χ, ‖c i χ‖ ≤ K)
    (U : SelectedPlaneWords) (F : Pos f n → ℝ≥0∞)
    (β : Fin f → SelectedPlaneLeg) (col : Fin n → Fin 3) (M : PlaneInputIndex → ℝ≥0∞)
    (hM : ∀ x : Fin n → Fin 3, (∫⁻ y, F y ∂(U f n β x).variation) ≤ M ⟨f,n,β,x⟩) :
    (∫⁻ y, F y ∂(routeBScalarCoupledWords U c f n β col).variation) ≤
      colourPrice K M ⟨f,n,β,col⟩ := by
  classical
  have hInj : Function.Injective packet9MarkedChiralityColour := by
    intro x y hxy
    cases x <;> cases y <;> simp [packet9MarkedChiralityColour] at hxy ⊢
  have hEmb : Function.Injective (fun ω : Fin n → Bool => packet9MarkedChiralityColour ∘ ω) :=
    fun _ _ h => funext fun i => hInj (congrFun h i)
  unfold routeBScalarCoupledWords
  refine (weightedVariation_sum_smul_le F _ _).trans ?_
  calc
    _ ≤ ∑ ω : Fin n → Bool, ENNReal.ofReal K ^ n * M ⟨f,n,β,packet9MarkedChiralityColour ∘ ω⟩ := by
      apply Finset.sum_le_sum
      intro ω _
      apply mul_le_mul' _ (hM _)
      rw [← ofReal_norm, Complex.norm_prod,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
      calc
        _ ≤ ∏ _ : Fin n, ENNReal.ofReal K :=
          Finset.prod_le_prod (fun i _ => ENNReal.ofReal_le_ofReal (hc (col i) (ω i)))
        _ = _ := by simp
    _ ≤ _ := by
      simp only [colourPrice, ← Finset.mul_sum]
      apply mul_le_mul' le_rfl
      simpa only [tsum_fintype] using ENNReal.tsum_comp_le_tsum_of_injective hEmb
        (fun col => M ⟨f,n,β,col⟩)

private theorem envelopeActivity_colourPrice_le
    (A δ K : ℝ) (hA : 0 < A) (hδ : 0 < δ) (hK : 1 ≤ K)
    (j cap : ℕ) (hcap : 2 ≤ cap) (M : PlaneInputIndex → ℝ≥0∞) :
    (∑' p, envelopeActivity A (δ / (3 * K)) j (colourPrice K M) p) ≤
      ∑' p, packet9MarkedEnvelopeActivity cap A δ j M p := by
  classical
  simp only [ENNReal.tsum_sigma', ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum fun n =>
    ENNReal.tsum_le_tsum fun β => ?_
  let R := ((2 : ℝ)^j)⁻¹
  let b := (A * Real.sqrt R)^f * R^((∑ i, (selectedPlaneDirections (β i)).length) + n) / R^2
  have hb : 0 ≤ b := by dsimp [b, R]; positivity
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have h3K : 0 < 3 * K := by positivity
  by_cases h : Even f ∧ 0 < f ∧ n ≤ 2
  · have h' : Even f ∧ 0 < f ∧ n ≤ cap := ⟨h.1,h.2.1,h.2.2.trans hcap⟩
    simp only [envelopeActivity, packet9MarkedEnvelopeActivity, colourPrice, ite_eq_left h, ite_eq_left h']
    change (∑' _ : Fin n → Fin 3,
        ENNReal.ofReal (b * (δ / (3*K))^n / n.factorial) *
          (ENNReal.ofReal K ^ n * ∑ col : Fin n → Fin 3, M ⟨f,n,β,col⟩)) ≤ _
    simp only [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum, ← mul_assoc]
    have hCoeff :
        ((3 : ℝ≥0∞)^n * ENNReal.ofReal (b * (δ / (3*K))^n / n.factorial)) *
          ENNReal.ofReal K ^ n = ENNReal.ofReal (b * δ^n / n.factorial) := by
      rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3),
        ← ENNReal.ofReal_pow hK'.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [div_pow, mul_pow]
      have hc : (3 : ℝ)^n ≠ 0 := by positivity
      have hd : K^n ≠ 0 := by positivity
      field_simp
    change _ ≤ ENNReal.ofReal (b * δ^n / n.factorial) *
      ∑ col : Fin n → Fin 3, M ⟨f,n,β,col⟩
    exact mul_le_mul' hCoeff.le le_rfl
  · simp [envelopeActivity, h]

/-- The cutoff, period and plane tables stay coupled by the same source weights.
Only the source radius in the joint word price needs to shrink. -/
theorem RouteBKeptRowsAt.coupledWords_two
    {D : AdaptedInfraredCutoffData} {g κ κ' ρ B : ℝ} {j cap : ℕ}
    {U : Window → SelectedPlaneWords} {V : ℝ → SelectedPlaneWords} {Y : SelectedPlaneWords}
    (h : RouteBKeptRowsAt D g κ κ' ρ B j cap
      (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0) U V Y)
    (hCap : 2 ≤ cap) (c : Fin 3 → Bool → ℂ)
    (hReg : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      RouteBScalarWindowRegularity ⟨D,L,hL,N⟩ g j) :
    RouteBKeptRowsAt D g κ κ' ρ B j 2 c
      (fun w => routeBScalarCoupledWords (U w) c)
      (fun L => routeBScalarCoupledWords (V L) c) (routeBScalarCoupledWords Y c) := by
  classical
  obtain ⟨hκ,hκ',hρ,hB,δ,M,hδ,hM,hTotal,hSmall,hY,hWin,hPeriod⟩ := h
  let R := ((2 : ℝ)^j)⁻¹
  let T (L : ℝ) := packet7InitialRadius D / 2 * L
  let K : ℝ := 1 + ∑ col : Fin 3, ∑ χ : Bool, ‖c col χ‖
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hc (col : Fin 3) (χ : Bool) : ‖c col χ‖ ≤ K := by
    refine le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ χ)) ?_
    have h : (∑ χ : Bool, ‖c col χ‖) ≤ ∑ x : Fin 3, ∑ χ : Bool, ‖c x χ‖ :=
      Finset.single_le_sum (f := fun x : Fin 3 => ∑ χ : Bool, ‖c x χ‖)
        (fun _ _ => by positivity) (Finset.mem_univ col)
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  have hK' : 0 < K := zero_lt_one.trans_le hK
  let M' := colourPrice K M
  have hM' (p : PlaneInputIndex) : M' p < ⊤ := by
    rcases p with ⟨f,n,β,col⟩
    exact ENNReal.mul_lt_top (by simp) (ENNReal.sum_lt_top.mpr fun x _ => hM ⟨f,n,β,x⟩)
  have hAct := envelopeActivity_colourPrice_le ρ δ K hρ hδ hK j cap hCap M
  let C (A : SelectedPlaneWords) := routeBScalarCoupledWords A c
  have hMass (F : ∀ f n, Pos f n → ℝ≥0∞) (A : SelectedPlaneWords)
      (hA : ∀ p : PlaneInputIndex, Even p.1 → 0 < p.1 → p.2.1 ≤ cap →
        (∫⁻ x, F p.1 p.2.1 x ∂(A p.1 p.2.1 p.2.2.1 p.2.2.2).variation) ≤ M p) :
      ∀ p : PlaneInputIndex, Even p.1 → 0 < p.1 → p.2.1 ≤ 2 →
        (∫⁻ x, F p.1 p.2.1 x ∂(C A p.1 p.2.1 p.2.2.1 p.2.2.2).variation) ≤ M' p := by
    rintro ⟨f,n,β,col⟩ he hf hn
    exact coupled_wordMass_le_colourPrice K c hc A (F f n) β col M
      (fun x => hA ⟨f,n,β,x⟩ he hf (hn.trans hCap))
  refine ⟨hκ,hκ',hρ,hB,δ / (3*K),M',by positivity,hM',hAct.trans_lt hTotal,
    (mul_le_mul' le_rfl hAct).trans_lt hSmall,?_,?_,?_⟩
  · intro p hp
    exact hMass (fun f n (x : Pos f n) => referencePlanar_steinerWeight κ' (R • x)) Y
      (fun p he hf hn => hY p ⟨he,hf,hn⟩) p hp.1 hp.2.1 hp.2.2
  · filter_upwards [hWin,hReg,packet8_fixedShell_eventually_lt_jointStop D j] with L hWin hReg hStop hL
    let : Fact (0 < R*T L) := ⟨mul_pos (by positivity : 0 < ((2 : ℝ)^j)⁻¹)
      (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
    obtain ⟨hV,hU,hLim⟩ := hWin hL
    let F (f n : ℕ) (x : Pos f n) := referenceUV_torusSteinerWeight (R*T L) κ' (R • x)
    refine ⟨fun p hp => hMass F (V L) (fun q he hf hn => hV q ⟨he,hf,hn⟩) p hp.1 hp.2.1 hp.2.2,
      ?_,?_⟩
    · filter_upwards [hU,hReg hL] with N hN hRegN
      refine ⟨fun p hp => hMass F _ (fun q he hf hn => hN.1 q ⟨he,hf,hn⟩) p hp.1 hp.2.1 hp.2.2,?_⟩
      have hJets := hN.2.coupledWords c
        (fun k hk => by
          let J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ) := fun _ _ => 0
          rw [← finiteWindowAmplitudeHistory_zero_eq_ordinaryAmplitudeHistory _ _ J k]
          exact packet9PilotAmplitudeVacuum_ne_zero _ _ J (hRegN.2.1 J) k
            (hk.trans (hStop hL N).le))
      exact fun n hn => hJets n (hn.trans hCap)
    · rintro ⟨f,n,β,col⟩ hp
      exact tendsto_etvDist_sum_smul (fun ω : Fin n → Bool => ∏ i, c (col i) (ω i))
        (fun N ω => U ⟨D,L,hL,N⟩ f n β (packet9MarkedChiralityColour ∘ ω))
        (fun ω => V L f n β (packet9MarkedChiralityColour ∘ ω))
        (fun ω => hLim ⟨f,n,β,packet9MarkedChiralityColour ∘ ω⟩ ⟨hp.1,hp.2.1,hp.2.2.trans hCap⟩)
  · rintro ⟨f,n,β,col⟩ hp
    let b (ω : Fin n → Bool) := ∏ i, c (col i) (ω i)
    let diff (ω : Fin n → Bool) (L : ℝ) := if hL : 0 < L then
        letI : Fact (0 < R*T L) := ⟨mul_pos (by positivity : 0 < ((2 : ℝ)^j)⁻¹)
          (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
        torusReceivingWordMass (T L) κ j
          (fun f m β col => V L f m β col - Y f m β col)
            ⟨f,n,β,packet9MarkedChiralityColour ∘ ω⟩
      else 0
    have hd (ω : Fin n → Bool) : Tendsto (diff ω) atTop (𝓝 0) :=
      hPeriod ⟨f,n,β,packet9MarkedChiralityColour ∘ ω⟩ ⟨hp.1,hp.2.1,hp.2.2.trans hCap⟩
    have hs : Tendsto (fun L => ∑ ω, ‖b ω‖ₑ * diff ω L) atTop (𝓝 0) := by
      simpa only [mul_zero, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
        (fun ω _ => ENNReal.Tendsto.const_mul (hd ω) (Or.inr (by simp)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    let : Fact (0 < R*T L) := ⟨mul_pos (by positivity : 0 < ((2 : ℝ)^j)⁻¹)
      (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
    simp only [diff, dite_eq_left hL, torusReceivingWordMass, routeBScalarCoupledWords, ← Finset.sum_sub_distrib, ← smul_sub]
    exact weightedVariation_sum_smul_le _ b _

private theorem routeB_keptTwoMarkOccurrenceData_of_rows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ)
      (j : ℕ) (κ κ' ρ B : ℝ) (c : Fin 3 → Bool → ℂ) (Z : ℝ → ℂ),
      let D := packet7C3SelectedChart P i
      C ≤ B → 32 * Real.sqrt (384 / Real.pi^2) ≤ ρ →
      ‖nativeStepRatio D g j‖ < 1/4 → Tendsto Z atTop (𝓝 (nativeStepRatio D g j)) →
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g j) atTop (𝓝 (Z L))) →
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        RouteBScalarWindowRegularity ⟨D,L,hL,N⟩ g j) →
      ∀ (U : Window → SelectedPlaneWords) (V : ℝ → SelectedPlaneWords) (Y : SelectedPlaneWords),
      RouteBKeptRowsAt D g κ κ' ρ B j 2 c U V Y →
      ∃ (A : ℝ → SelectedP180ScalarOccurrence → VM 0 2)
        (p : SelectedP180ScalarOccurrence → ℝ≥0∞),
        (∑' o, p o) ≠ ⊤ ∧
        (∀ o, (selectedP180PlaneOccurrenceTerm D g j Y o.1 (.inr 1) o.2).variation univ ≤ p o) ∧
        (∀ o, Tendsto (fun L => VectorMeasure.etvDist (A L o)
          (selectedP180PlaneOccurrenceTerm D g j Y o.1 (.inr 1) o.2)) atTop (𝓝 0)) ∧
        RouteBColourWindowCutoff D g j c U A p := by
  classical
  obtain ⟨C,hC,hCutoff⟩ := packet9MarkedOccurrence_cutoff_of_pricedWords P
  refine ⟨C,hC,?_⟩
  intro i g j κ κ' ρ B c Z D hCB hWide hz hZ hCut hReg U V Y hRows
  obtain ⟨hκ,hκ',hρ,_,δ,M,hδ,hM,hAct,hSmall,hY,hWin,hDiff⟩ := hRows
  let R := ((2 : ℝ)^j)⁻¹
  let T (L : ℝ) := packet7InitialRadius D / 2 * L
  let active (p : PlaneInputIndex) := Even p.1 ∧ 0 < p.1 ∧ p.2.1 ≤ 2
  let mk (o : SelectedP180ScalarOccurrence) : Packet9MarkedOccurrence 2 := (fun _ => false, o.1, o.2)
  let p (o : SelectedP180ScalarOccurrence) := packet9MarkedOccurrenceEnvelope C j M o.1 o.2.1
  have hp : (∑' o, p o) ≠ ⊤ :=
    (occurrenceEnvelope_tsum_lt_top C ρ δ j M hC.le hρ hδ hWide
      (fun p => (hM p).ne) hAct ((mul_le_mul' (ENNReal.ofReal_le_ofReal hCB) le_rfl).trans_lt hSmall)).ne
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hT (L : ℝ) (hL : 0 < L) : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) hL
  have hMono (L η : ℝ) (hη : 0 ≤ η) [Fact (0 < R*T L)]
      (A : SelectedPlaneWords) (q : PlaneInputIndex) (hq : 0 < q.1) :
      torusReceivingWordMass (T L) 0 j A q ≤ torusReceivingWordMass (T L) η j A q := by
    obtain ⟨f,n,β,col⟩ := q
    let : Nonempty (Slots f n) := ⟨.inl ⟨0,hq⟩⟩
    exact lintegral_mono fun x => referenceTorus_torusSteinerWeight_mono (R*T L) hη (R • x)
  have hzEventually : ∀ᶠ L in atTop, ‖Z L‖ < 1 / 2 :=
    hZ.norm.eventually (Iio_mem_nhds (hz.trans (by norm_num)))
  have hSide : ∀ᶠ L in atTop, 1 ≤ R * L := by
    filter_upwards [eventually_ge_atTop (1/R)] with L h
    exact ((div_le_iff₀ hR).mp h).trans_eq (mul_comm _ _)
  let A (L : ℝ) (o : SelectedP180ScalarOccurrence) :=
    packet9MarkedPeriodOccurrence D (1 : Fin 2) j Z L (V L) (mk o)
  have hGood : RouteBColourWindowCutoff D g j c U A p := by
    unfold RouteBColourWindowCutoff
    filter_upwards [hWin,hCut,hReg,hzEventually,hSide,packet8_fixedShell_eventually_lt_jointStop D j]
      with L hWin hCut hReg hZ hSide hStop hL
    let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
    let : Fact (0 < R*T L) := ⟨mul_pos hR (hT L hL)⟩
    obtain ⟨hV,hU,hLim⟩ := hWin hL
    have hκ₀ : 0 ≤ κ' := (hκ.trans hκ').le
    have hU' := hU.mono fun N hN (_ : Fin 2 → Bool) (q : PlaneInputIndex) (hq : active q) =>
      (hMono L κ' hκ₀ (U (w N)) q hq.2.1).trans (hN.1 q hq)
    have hV' (_ : Fin 2 → Bool) (q : PlaneInputIndex) (hq : active q) :=
      (hMono L κ' hκ₀ (V L) q hq.2.1).trans (hV q hq)
    obtain ⟨hRows,hPeriod,hVar⟩ := hCutoff i g j L hL (1 : Fin 2)
      (fun _ N => U (w N)) (fun _ => V L) (fun _ => M) (Z L)
      hSide hZ (hCut hL) (fun _ => hM) hU' hV' (fun _ => hLim)
    refine ⟨?_, ?_, ?_⟩
    · intro o
      exact hPeriod (mk o)
    · filter_upwards [hRows,hU,hReg hL] with N hRow hN hRegN
      refine ⟨?_, hN.2.to_two_of_regularity le_rfl (hStop hL N).le
        (fun B col => hRegN.2.1 _), fun f n β col he hf hn => complexMeasure_isFiniteMeasure_variation _⟩
      intro o
      simpa only [packet9MarkedPeriodOccurrence, selectedP180FiniteWindowOccurrenceTerm,
        dite_eq_left hL, D, w, mk, p] using hRow (mk o)
    · intro o
      simp only [A, packet9MarkedPeriodOccurrence, dite_eq_left hL, mk]
      simpa only [packet9MarkedPeriodOccurrence, selectedP180FiniteWindowOccurrenceTerm,
        dite_eq_left hL, D, w, mk] using hVar (mk o)
  have hVar : ∀ o, Tendsto (fun L => VectorMeasure.etvDist (A L o)
      (selectedP180PlaneOccurrenceTerm D g j Y o.1 (.inr 1) o.2)) atTop (𝓝 0) :=
    selectedP267PhysicalOccurrencePeriod_of_preparedWordVariation P i g j V Y Z M hM hz hZ
      (by
        rintro ⟨f,m,β,col⟩ hp
        let : Nonempty (Slots f m) := ⟨.inl ⟨0,hp.2.1⟩⟩
        exact (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ' 0
          (hκ.le.trans hκ'.le) (R • x)).trans (hY _ hp))
      (hWin.mono fun L hL hPos p hp => by
        let : Fact (0 < R*T L) := ⟨mul_pos hR (hT L hPos)⟩
        exact (hMono L κ' (hκ.le.trans hκ'.le) _ p hp.2.1).trans ((hL hPos).1 p hp))
      (by
        intro q hq
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hDiff q hq)
          (fun _ => bot_le) fun L => ?_
        by_cases hL : 0 < L
        · let : Fact (0 < R*T L) := ⟨mul_pos hR (hT L hL)⟩
          rcases q with ⟨f,m,β,col⟩
          simpa only [dite_eq_left hL,torusReceivingWordMass,T] using
            hMono L κ hκ.le (fun f m β col => V L f m β col - Y f m β col) ⟨f,m,β,col⟩ hq.2.1
        · simp [hL])
  refine ⟨A,p,hp,?_,hVar,hGood⟩
  intro o
  exact variation_le_of_eventually_le_and_etvDist _ _ _ (by
    filter_upwards [hGood,eventually_gt_atTop (0 : ℝ)] with L hL hPos
    exact (hL hPos).1 o) (hVar o)

/-- The physical shell exit at the supplied coupled kept words, with the
ratio passages and regularity of their canonical window construction. -/
theorem routeB_keptCoupledScalarExit_of_windowGuards
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C₀ > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b)
      (g κ κ' ρword B ρ : ℝ) (cap : ℕ) (hCap : 2 ≤ cap)
      (cL : Fin 3 → Fin 2 → ℂ) (Z : ℕ → ℝ → ℂ),
      let D := packet7C3SelectedChart P i
      let c := packet9ChiralityTransport D cL
      C₀ ≤ B → 32 * Real.sqrt (384 / Real.pi^2) ≤ ρword →
      (∀ j, ‖nativeStepRatio D g j‖ < 1/4 ∧ Tendsto (Z j) atTop (𝓝 (nativeStepRatio D g j))) →
      (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g j) atTop (𝓝 (Z j L))) →
      (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        RouteBScalarWindowRegularity ⟨D,L,hL,N⟩ g j) →
      ∀ (Tk : RouteBKeptTrajectory D g κ κ' ρword B cap
        (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0)),
      (∀ j, RouteBPhysicalWitnessAt D g Z j 2 (by decide) (Tk.period j) (Tk.plane j)) →
      let Y j := routeBScalarCoupledWords (Tk.plane j) c
      (∀ j col, (∑' o : SelectedP180ShapeHistory,
        (selectedP180PlaneOccurrenceTerm D g j (Y j) col (.inr 1) o).variation univ) ≠ ⊤) ∧
      ∀ (V : RouteBReferenceOrders)
        (hfin : ∀ f m hf χ α, (∑' n, (((g : ℂ) /
          (packet7C3Parameters D).discriminant)^n • V f m hf χ α n).variation univ) ≠ ⊤),
        V.PinnedViaUV D →
        ∀ (T Uord : State) (k w C : ℝ),
          T 0 = packet9RouteBReferencePlaneSeed D g cL V hfin →
          (∀ j, RouteBReceiverLocalizedAt D g k w C 2 T Uord j) →
          ∀ κV : ℝ, 0 ≤ κV →
          let R j := receiverWords D g c j (T j)
          absoluteRowsTaylorLocalized D g κV R →
          (∀ j col, IsFiniteMeasure (T j 0 2 Fin.elim0 col).variation ∧
            ∀ E, MeasurableSet E → HasSum (fun o : SelectedP180ShapeHistory =>
              selectedP180PlaneOccurrenceTerm D g j (R j) col (.inr 1) o E)
              (T j 0 2 Fin.elim0 col E)) →
          RouteBColourOrderAgreement D g ρ Y R →
          ∀ a : Profiles 2, (∀ h, Packet9SourceBandTest ρ (a h)) →
            let J := coupled c a
            Packet9PlaneShellLimits D g J ∧
            ∀ j, let μ := T j 0 2 Fin.elim0
              (∀ col, IsFiniteMeasure (μ col).variation) ∧
              packet9PlaneShell D g J j = ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
                ∑ col : Colour, ∫ᵛ x,
                  (∫ z : ReferenceSamplingPlane,
                    a 0 (col 0) (z + displacement D x) * a 1 (col 1) z)
                    ∂[ContinuousLinearMap.mul ℝ ℂ; μ col] := by
  classical
  obtain ⟨C₀,hC₀,H⟩ := routeB_keptTwoMarkOccurrenceData_of_rows P
  refine ⟨C₀,hC₀,?_⟩
  intro i g κ κ' ρword B ρ cap hCap cL Z D c hB hρ hRatio hCut hGuard Tk hWitness Y
  let U (j : ℕ) (w : Window) := routeBScalarCoupledWords (Tk.cutoff j w) c
  let Vper (j : ℕ) (L : ℝ) := routeBScalarCoupledWords (Tk.period j L) c
  choose A p hp hY hVar hWindows using fun j =>
    H i g j κ κ' ρword B c (Z j) hB hρ (hRatio j).1 (hRatio j).2 (hCut j) (hGuard j)
      (U j) (Vper j) (Y j) ((Tk.rows j).coupledWords_two hCap c (hGuard j))
  refine ⟨fun j col => ?_,?_⟩
  · exact ne_top_of_le_ne_top (hp j)
      ((ENNReal.tsum_le_tsum (fun o => hY j ⟨col,o⟩)).trans
        (ENNReal.tsum_comp_le_tsum_of_injective
          (@sigma_mk_injective Colour (fun _ => SelectedP180ShapeHistory) col) (p j)))
  · intro V hfin hPinned T Uord k w C hSeed hLocal κV hκV R hLocalized hSums hAgreement
    refine routeB_receiverScalarExit_of_markedWindows_and_colourOrderSums D g ρ κV c Y T
      Z U A p hκV hp hY hVar hLocalized hSums hAgreement (fun j => (hRatio j).2)
      hWindows hGuard ?_
    intro a ha j J F
    obtain ⟨δ,C',hBall,_,_,hL,_⟩ := hWitness j J ρ
      (routeB_coupled_fourierSupported_of_sourceBand c a ha)
    exact ⟨hL.mono (fun L hL hPos => (hL hPos).2.2),δ,C',hBall⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
