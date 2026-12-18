-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredJoinedOrderAssembly
public import TiltedIsing.Impl.RG.DensityWardAnchoredJoinedTrackDivision
public import TiltedIsing.Impl.Reference.W4FirstShellQuarticInput12
import TiltedIsing.Impl.RG.DensityWardSelectedGroupedJoinedTrackLimit
import TiltedIsing.Impl.RG.DensityWardSelectedDividedSingletons
import TiltedIsing.Impl.RG.DensityWardEarlierJoinBirthOnPlaneLabels
import TiltedIsing.Impl.RG.DensityWardEarlierJoinBirthRadius
import TiltedIsing.Impl.RG.DensityWardEarlierJoinPrefixRead
import TiltedIsing.Impl.RG.DensityWardSelectedJointBirthLimit
import TiltedIsing.Impl.RG.DensityWardJointUVSymmetry
import TiltedIsing.Impl.Reference.SelectedUVStart
import TiltedIsing.Impl.Reference.ReceivingScalar
import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
import all TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthTrack

public section

open Filter MeasureTheory Set Metric
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem joinedActivity_le_half : ENNReal.ofReal (1/4096 : ℝ) ≤ (2 : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

private theorem joinedActivity_le_quarter : ENNReal.ofReal (1/4096 : ℝ) ≤ (1/4 : ℝ≥0∞) := by
  simp only [one_div]
  rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

private abbrev birthClose (D : AdaptedInfraredCutoffData) (κ : ℝ) {H : Type} (birth : H → NativeEarlierJoinWord 2)
      (start : ℕ) (A : (Ioi (0 : ℝ)) → ∀ a, VM (birth a).degree 2) : Prop :=
    ∀ a, Tendsto (fun L => earlierJoinBirthTorusMoment D κ ((((2 : ℝ)^start)⁻¹)) ((inv_pos.mpr (pow_pos zero_lt_two start)))
      L (A L a - (birth a).measure)) (comap Subtype.val atTop) (𝓝 0)
private abbrev birthMoments (R : ℕ → ℝ) (κ : ℝ) {H : Type} (birth : H → NativeEarlierJoinWord 2) (start : ℕ) : Prop :=
    ∀ a, (∫⁻ x, referencePlanar_steinerWeight κ (R start • x) ∂(birth a).measure.variation) < ⊤
private abbrev birthPrice (D : AdaptedInfraredCutoffData) (κ ρ : ℝ) {H J : Type} {K : J → Type} (e : (Σ a, K a) ≃ H)
      (birth : H → NativeEarlierJoinWord 2) (start : ℕ)
      (A : (Ioi (0 : ℝ)) → ∀ a, VM (birth a).degree 2) (B : J → ℝ≥0∞) : Prop :=
    ∀ᶠ L in comap Subtype.val atTop, ∀ a, (∑' k : K a, earlierJoinBirthOutgoingJetMass D κ ρ ((((2 : ℝ)^start)⁻¹)) ((inv_pos.mpr (pow_pos zero_lt_two start)))
      L (birth (e ⟨a,k⟩)).dirs (A L (e ⟨a,k⟩))) ≤ B a
private abbrev birthRead (D : AdaptedInfraredCutoffData) {H : Type} (birth : H → NativeEarlierJoinWord 2) (start : ℕ)
      (A : (Ioi (0 : ℝ)) → ∀ a, VM (birth a).degree 2)
      (X : (L : (Ioi (0 : ℝ))) → (ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L.val)) : Prop :=
    ∀ᶠ L in comap Subtype.val atTop, ∀ n, parityMap _ (X L n) = X L n ∧
      (∀ z, nativeOrdinaryTranslate (packet7InitialRadius D) L.val (packet7InitialRadius D/2*L.val) z (X L n) = X L n) ∧
      ∀ v, HasSum (fun a => (basis _).coord v (nativeReceivingLowModeProjection (packet7InitialRadius D) L.val start (earlierJoinEval (⟨D,L.val,L.property,0⟩ : Window)
        (fun k => if k = 0 then -n else n) {birth a with measure := A L a})))
        ((basis _).coord v (nativeReceivingLowModeProjection (packet7InitialRadius D) L.val start (X L n)))
private abbrev birthTerminalOrders {S : Type} (l : Filter S) {m : S → ℕ}
    (mode : S → ℤ × ℤ → Pos 0 2) (graph : (L : S) → ℕ → Alg (m L) → ℂ)
    (transfer : (L : S) → ℕ → Alg (m L) →ₗ[ℂ] Alg (m L)) (j start : ℕ)
    (X : (L : S) → ℤ × ℤ → Alg (m L)) : Prop :=
  ∃ (μ : S → ℕ → VectorMeasure (Pos 0 2) ℂ) (ν : ℕ → VectorMeasure (Pos 0 2) ℂ)
    (B : ℕ → ℝ≥0∞), (∑' r, B r) ≠ ⊤ ∧ (∀ L r, (μ L r).variation univ ≤ B r) ∧
    (∀ r, Tendsto (fun L => (μ L r).etvDist (ν r)) l (𝓝 0)) ∧
    ∀ᶠ L in l, ∀ n : ℤ × ℤ,
      let Y := sourceRemainderEvolution (E := Alg (m L)) (transfer L) start j (X L n)
      parityMap _ Y = Y ∧ ∀ r, p8IndexedFourierChildReadout (μ L r) (mode L n) = graph L r Y

/-- The selected grouped ordinary table propagates the UV joint seed
and each signed mixed birth. Their terminal anchored measures sum to
the joined Ward graph with one cutoff for every ordinary order. -/
theorem selectedWardAnchoredJoinedOrders_of_retainedCaps
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hR0 : s.val ≤
      (packet7C3SelectedR0WithIncrementRate_of_proposition10 support hsupport hPrinted).choose_spec.2.choose)
    (hVac : s.val ≤ (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose)
    (hRate : Packet7R0QuarticIncrementRate (packet7C3SelectedChart P)) :
    ∃ δ > 0, ∀ i, ∀ g ∈ ball (0 : ℂ) δ, ∀ (w : ℤˣ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let mode (L : ℝ) (n : ℤ × ℤ) : Pos 0 2 :=
        let p := packet7C3WardPeriodicMode (c/2*L) n
        Sum.elim Fin.elim0 (fun k => if k = 0 then -p else p)
      let joinedGraph (L : ℝ) (n : ℤ × ℤ) (r : ℕ) :=
        let M := packet7C3WardAbsorbedMarks D g L w w (Pi.single (-n) 1) (Pi.single n 1) j
        ((L : ℂ)^2)⁻¹ * p8Graph c L (nativeReceivingCovariance D g L j) r
          (Fin.lastCases (rescaleEven (nativeDivisor D g j)⁻¹ M.2.2)
            (fun _ : Fin r => p8Exponent D g L j)) scalarPart
      ∃ (μ : ℝ → ℕ → VectorMeasure (Pos 0 2) ℂ) (ν : ℕ → VectorMeasure (Pos 0 2) ℂ)
        (E : ℕ → ℝ≥0∞), (∑' r, E r) ≠ ⊤ ∧
      (∀ᶠ L in atTop, ∀ r, (μ L r).variation univ ≤ E r) ∧
      (∀ r, Tendsto (fun L => (μ L r).etvDist (ν r)) atTop (𝓝 0)) ∧
      ∀ᶠ L in atTop, ∀ n : ℤ × ℤ,
        let M := packet7C3WardAbsorbedMarks D g L w w (Pi.single (-n) 1) (Pi.single n 1) j
        parityMap _ M.2.2 = M.2.2 ∧
          ∀ r, p8IndexedFourierChildReadout (μ L r) (mode L n) = joinedGraph L n r := by
  classical
  obtain ⟨κB,θB,ρB,hκB,hθB,hρB,hBirth⟩ := selectedEarlierJoinGroupedBirthLimits_of_slotWords_onPlaneLabels P
  obtain ⟨δB,hδB,hBirthRead⟩ := selectedEarlierJoinMovingBirth_masked_hasSum_of_slotRows P
  obtain ⟨δR,θR,ρR,hδR,hθR,hρR,hPrefixRead⟩ := selectedEarlierJoinMovingTrack_eventually_masked_of_prefixRows P
  obtain ⟨ΓV,θV,hΓV,hθV,hLog⟩ := selectedEarlierJoinVacuumLogs_of_ordinaryWordRead P
  obtain ⟨κT,ρT,qT,hκT,hρT,hqT,hTerminal⟩ := selectedWardAnchoredJoinedTrackOrders_of_divisorReserve P
  obtain ⟨δV,hδV,L₀,hUVVac⟩ := selectedNativeUV_vacuum_eventually_ne_zero P
  obtain ⟨δN,hδN,hNeutral⟩ := selectedWardJointUV_even_and_neutral P
  let ρFloor := max ρB (max ρR (max (16*Real.sqrt ΓV) ρT))
  let θFloor := max θB (max θR (max θV ((4 : ℝ)⁻¹*qT)))
  obtain ⟨δO,κO,ρ,θ,hδO,hκO,hκCap,hρ,hρFloor,hθ,hθFloor,hOrd⟩ :=
    selectedWardGroupedJoinedTrackLimit_of_retainedCaps P hsupport hPrinted hR0 hVac
      (min κB κT) ρFloor θFloor (lt_min hκB hκT)
  have hRatio i g (hg : ‖g‖ < δO) j : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/201 := by
    obtain ⟨_,_,_,_,_,h,_⟩ := hOrd κO ⟨hκO,le_rfl⟩ i g (mem_ball_zero_iff.mpr hg)
    exact h j
  obtain ⟨δS,κS,hδS,hκS,hκSO,hSingleton⟩ :=
    selectedWardDividedSingletons_of_sampledSeeds P hsupport hPrinted hVac hRate δO hδO hRatio
      ρ κO hρ hκO
  obtain ⟨δU,κU,hδU,hκU,hUVBirth⟩ := selectedWardJointBirth_planeInputs P ρ hρ
  let δ := min δO (min δS (min δU (min δB (min δR (min δV δN)))))
  let κ := min κS κU
  have hκ : 0 < κ := lt_min hκS hκU
  have hκOrd : κ ≤ κO := (min_le_left ..).trans hκSO
  have hκBirth : κ ≤ κB := hκOrd.trans (hκCap.trans (min_le_left ..))
  have hκTerm : κ ≤ κT := hκOrd.trans (hκCap.trans (min_le_right ..))
  have hρBirth : ρB ≤ ρ := (le_max_left ..).trans hρFloor
  have hρRead : ρR ≤ ρ := ((le_max_left ..).trans <| le_max_right ..).trans hρFloor
  have hρLog : 16*Real.sqrt ΓV ≤ ρ :=
    ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))).trans hρFloor
  have hρTerm : ρT ≤ ρ :=
    ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))).trans hρFloor
  have hθBirth : θB ≤ θ := (le_max_left ..).trans hθFloor
  have hθRead : θR ≤ θ := ((le_max_left ..).trans (le_max_right ..)).trans hθFloor
  have hθLog : θV ≤ θ :=
    ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))).trans hθFloor
  have hθTerm : (4 : ℝ)⁻¹*qT ≤ θ :=
    ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))).trans hθFloor
  refine ⟨δ,lt_min hδO (lt_min hδS (lt_min hδU (lt_min hδB (lt_min hδR (lt_min hδV hδN))))),?_⟩
  intro i g hg w j D c fullMode joinedGraph
  have hSub (d : ℝ) (hd : δ ≤ d) : g ∈ ball (0 : ℂ) d := ball_subset_ball hd hg
  have hgO := hSub δO (by dsimp [δ]; simp)
  have hgS := hSub δS (by dsimp [δ]; simp)
  have hgU := hSub δU (by dsimp [δ]; simp)
  have hgB := mem_ball_zero_iff.mp (hSub δB (by dsimp [δ]; simp))
  have hgR := mem_ball_zero_iff.mp (hSub δR (by dsimp [δ]; simp))
  have hgV := mem_ball_zero_iff.mp (hSub δV (by dsimp [δ]; simp))
  have hgN := hSub δN (by dsimp [δ]; simp)
  obtain ⟨ord,O,E,hE,hAct,hz,hVac,hOrdLim,hRows,hProp⟩ :=
    hOrd κ ⟨hκ,hκOrd⟩ i g hgO
  let Side := Ioi (0 : ℝ)
  let l : Filter Side := comap Subtype.val atTop
  let T (L : Side) := c/2*L.val
  let R (t : ℕ) := ((2 : ℝ)^t)⁻¹
  let hR (t : ℕ) : 0 < R t := inv_pos.mpr (pow_pos zero_lt_two t)
  have hT (L : Side) : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) L.property
  have hPull : Tendsto (Subtype.val : Side → ℝ) l atTop := tendsto_comap
  let wordMass (ρ' : ℝ) (t : ℕ) (L : Side) {f m : ℕ} (dirs : Fin f → List (Fin 2)) (μ : VM f m) :=
    let : Fact (0 < R t*T L) := ⟨mul_pos (hR t) (hT L)⟩
    nativeJetMass (T L) κ ρ' (R t) (R t) dirs μ
  let row (L : Side) t q := {ord t q with measure := O L t q}
  let win (L : Side) : Window := ⟨D,L.val,L.property,0⟩
  let Q (L : Side) := nativeReceivingLowModeProjection c L.val
  let input (L : Side) (t : ℕ) := p8Exponent D g L.val t
  let absorb (L : Side) (n : ℤ × ℤ) :=
    packet7C3WardAbsorbedMarks D g L.val w w (Pi.single (-n) 1) (Pi.single n 1)
  let mode (L : Side) (n : ℤ × ℤ) : Pos 0 2 :=
    let p := packet7C3WardPeriodicMode (T L) n
    Sum.elim Fin.elim0 (fun k => if k = 0 then -p else p)
  let graph (L : Side) (r : ℕ) (Z : Alg (irDim c L.val)) :=
    ((L.val : ℂ)^2)⁻¹ * p8Graph c L.val (nativeReceivingCovariance D g L.val j) r
      (Fin.lastCases (rescaleEven (nativeDivisor D g j)⁻¹ Z) (fun _ : Fin r => input L j)) scalarPart
  let transfer (L : Side) (k : ℕ) := nativeReceivingTransfer D g L.val k
  have hOrdRows (t : ℕ) : ∀ᶠ L in l,
      (∀ v, HasSum (fun q => (basis _).coord v (Q L t (earlierJoinEval (win L) Fin.elim0 (row L t q))))
        ((basis _).coord v (Q L t (input L t)))) ∧
      (∀ q, wordMass (2*ρ) t L (ord t q).dirs (O L t q) ≤ E q) := by
    filter_upwards [hRows t] with L hL
    simpa only [wordMass, row, win, Q, input, nativePositionTorusTrackTarget, ite_eq_left rfl, zero_add, p8Exponent]
      using! hL
  have hOrdPrice (t : ℕ) : ∀ᶠ L in l,
      ∀ q, wordMass ρ t L (ord t q).dirs (O L t q) ≤ E q := by
    filter_upwards [hOrdRows t] with L hL q
    refine le_trans ?_ (hL.2 q)
    unfold wordMass nativeJetMass
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr; linarith)) le_rfl
  have hOrdTotal (t : ℕ) : ∀ᶠ L in l,
      nativeEarlierJoinFamilyMass (row L t) (T L) κ ρ (R t) ≤ ∑' q, E q := by
    filter_upwards [hOrdPrice t] with L hL
    rw [nativeEarlierJoinFamilyMass, nativeJetFamilyMassAt, dite_eq_left (mul_pos (hR t) (hT L))]
    exact ENNReal.tsum_le_tsum hL
  let total := ∑' q, E q
  have hSmallRead : ENNReal.ofReal θR * total ≤ (2 : ℝ≥0∞)⁻¹ :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hθRead) le_rfl).trans (hAct.trans joinedActivity_le_half)
  have hSmallLog : ENNReal.ofReal θV * total ≤ (2 : ℝ≥0∞)⁻¹ :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hθLog) le_rfl).trans (hAct.trans joinedActivity_le_half)
  have hSmallBirth : ENNReal.ofReal θB * total ≤ 1/4 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hθBirth) le_rfl).trans (hAct.trans joinedActivity_le_quarter)
  have hSmallTerm : ENNReal.ofReal ((4 : ℝ)⁻¹*qT) * total ≤ (2 : ℝ≥0∞)⁻¹ :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hθTerm) le_rfl).trans (hAct.trans joinedActivity_le_half)
  have hBirthGuard (t : ℕ) : ∀ᶠ L in l,
      nativeReceivingVacuum D g L.val t ≠ 0 ∧ scalarPart (substitute (input L t)) = 0 ∧
      Summable (fun n => ‖firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        (scalarPart ∘ₗ partialWick (nativeReceivingCovariance D g L.val t)) (substitute (input L t))) n‖) := by
    have hp := (eventually_all_finset (Finset.range t)).mpr
      (fun k _ => hVac k)
    filter_upwards [hVac t,hp,hPull.eventually (eventually_ge_atTop L₀),hOrdRows t,hOrdTotal t] with
      L hV hP hLarge hRead hTotal
    have hUVL := hUVVac i g hgV.le L.val hLarge
    exact ⟨hV,scalarPart_nativeReceivingExponent_eq_zero_of_vacua D g L.val t hUVL
      (fun k hk => hP k (Finset.mem_range.mpr hk)),
      (hLog i g t L.val L.property ((hz t).trans (by norm_num)) (row L t) κ ρ hκ.le hρLog
        ((mul_le_mul' le_rfl hTotal).trans hSmallLog) hRead.1).2⟩
  have buildBirth {H J : Type} {K : J → Type} [∀ a, Finite (K a)] (e : (Σ a, K a) ≃ H)
      (start : ℕ) (hStart : start ≤ j) (birth : H → NativeEarlierJoinWord 2)
      (A : Side → ∀ a, VM (birth a).degree 2) (B : J → ℝ≥0∞) (hB : (∑' a, B a) < ⊤)
      (hCmp : birthClose D κ birth start A) (hMom : birthMoments R κ birth start)
      (hPrice : birthPrice D κ ρ e birth start A B)
      (X : (L : Side) → (ℤ × ℤ) → Alg (irDim c L.val)) (hRead : birthRead D birth start A X) :
      birthTerminalOrders l (m := fun L => irDim c L.val) mode graph transfer j start X := by
    dsimp only [birthTerminalOrders]
    let lag := j-start
    have hj : start+lag = j := Nat.add_sub_of_le hStart
    let V n := nativeEarlierJoinPlaneTrack birth D g start ord n
    let U (L : Side) (n : ℕ) :=
      let : Fact (0 < T L) := ⟨hT L⟩
      nativeEarlierJoinMovingTrack birth D g L.val start ord (A L) (O L) n
    have hTrack := hProp e birth start A B hB hCmp hMom hPrice
    have hTrackMass (n : ℕ) : ∀ᶠ L in l,
        let : Fact (0 < T L) := ⟨hT L⟩
        nativeEarlierJoinFamilyMass (nativeEarlierJoinTrack (fun a => {birth a with measure := A L a}) D g L.val start
          (row L) n).2 (T L) κ ρ (R (start+n)) < ⊤ := by
      obtain ⟨_,_,_,ev,Bv,hBv,hRows⟩ := (hTrack n).2
      have hBound := nativeEarlierJoinTrack_familyMass_le_of_groupedEnvelope D g κ ρ start n birth ord A O ev Bv hRows
      exact hBound.mono fun L hL => hL.trans_lt (hBv.trans_lt
        (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hB))
    have hTrackRead := hPrefixRead i g hgR κ ρ hκ.le hρRead (H := H) birth start lag (I := fun _ => SelectedScalarInputWord) ord A O total hE hSmallRead
      (fun _ _ => hVac _) (fun k _ _ => ⟨(hz k).trans (by norm_num),by
        filter_upwards [hOrdTotal k,hOrdRows k] with L hMass hRead
        exact ⟨hMass,hRead.1⟩⟩) (fun n _ => hTrackMass n) X hRead
    obtain ⟨J',K',hK',ev,Bv,hBv,hFibre⟩ := (hTrack lag).2
    let (a : J') : Finite (K' a) := hK' a
    let (a : J') : Fintype (K' a) := Fintype.ofFinite (K' a)
    have hBvFinite := hBv.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hB)
    let Y (L : Side) (n : ℤ × ℤ) : Alg (irDim c L.val) := sourceRemainderEvolution (E := Alg (irDim c L.val)) (transfer L) start j (X L n)
    let joinRows (L : Side) (a : (V lag).1) : NativeEarlierJoinWord 2 :=
      {(V lag).2 a with measure := U L lag a}
    have hTerminalRead : ∀ᶠ L : Side in l, WardJoinedTrackWindowRead D g L.val L.property j
        (I := SelectedScalarInputWord) (H := (V lag).1) (row L j) (joinRows L) (Y L) := by
      filter_upwards [hOrdRows j,hTrackRead] with L hO hRead
      exact ⟨hO.1, fun n => by simpa only [hj,Y,joinRows,transfer] using! And.intro (hRead n).1 (hRead n).2.2⟩
    obtain ⟨μ,ν,F,hF,hBounds,hLimits,hFinal⟩ := hTerminal i g j κ ρ hκ.le hκTerm hρTerm (hz j)
      (I := SelectedScalarInputWord) (H := (V lag).1) (J := J') (K := K') ev (ord j) (V lag).2 (fun L => O L j) (fun L => U L lag) E Bv hE hBvFinite hSmallTerm
      (hOrdLim j) (fun a => by
        obtain ⟨h1,h2⟩ := (hTrack lag).1 a
        simpa only [hj,earlierJoinBirthTorusMoment,V,U] using And.intro h2 h1)
      (by filter_upwards [hOrdPrice j,hFibre] with L hO hJ
          exact ⟨hO, by simpa only [hj,tsum_fintype] using hJ⟩) Y hTerminalRead
    exact ⟨μ,ν,F,hF,hBounds,hLimits,by
      filter_upwards [hTrackRead,hFinal] with L hEven hFourier n
      exact ⟨by simpa only [hj,transfer] using (hEven n).1,hFourier n⟩⟩
  apply wardAnchoredJoinedOrders_of_positiveBirthOrders D g w j
  intro t
  cases t with
  | none =>
    obtain ⟨birth,A,B,hB,hCmp,hMom,hPrice,hRead⟩ := hUVBirth κ ⟨hκ,min_le_right ..⟩ i g hgU w w
    let H := Σ f : {f : ℕ // 2 ≤ f ∧ Even f}, Fin f.val → Bool × Bool
    let e : (Σ _ : H, Unit) ≃ H :=
      ⟨Sigma.fst, fun a => ⟨a,()⟩, fun ⟨_,⟨⟩⟩ => rfl, fun _ => rfl⟩
    refine buildBirth e 0 (Nat.zero_le j) birth A B hB
      (fun a => by simpa only [R,pow_zero,inv_one,earlierJoinBirthTorusMoment,one_mul,one_smul] using hCmp a)
      (fun a => by simpa only [R,pow_zero,inv_one,one_smul] using hMom a)
      (by filter_upwards [hPrice] with L hL a
          simpa only [R,pow_zero,inv_one,tsum_fintype,Fintype.sum_unique,earlierJoinBirthOutgoingJetMass,e,Equiv.coe_fn_mk]
            using hL a)
      (fun L n => (absorb L n 0).2.2) ?_
    filter_upwards [hRead,hPull.eventually (hNeutral i g hgN w w)] with L hL hNL n
    refine ⟨(hNL n).1,(hNL n).2,?_⟩
    intro v
    have hq : (![(-n),-(-n)] : Fin 2 → ℤ × ℤ) = (fun k => if k = 0 then -n else n) := by
      funext k
      fin_cases k <;> simp
    have hBare (z : ℤ × ℤ) :
        (fun k => if k = z then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0) =
          (Pi.single z (1 : ℂ) : (ℤ × ℤ) → ℂ) := by
      funext k
      simp [Pi.single_apply, packet7C3_bareField_eq_one]
    let sampled (a p : ℤ × ℤ) := if p = a then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
    have hs (a : ℤ × ℤ) : sampled a = Pi.single a (1 : ℂ) := hBare a
    have hUVRead : HasSum
        (fun a => (basis _).coord v (Q L 0 (earlierJoinEval (win L) ![(-n),-(-n)]
          {birth a with measure := A L a})))
        ((basis _).coord v (Q L 0
          (packet7C3WardAbsorbedMarks D g L.val w w (sampled (-n)) (sampled (-(-n))) 0).2.2)) :=
      (hL (-n)).2 v
    rw [hq,hs,hs,neg_neg] at hUVRead
    exact hUVRead
  | some t =>
    obtain ⟨marked,U,Em,hEm,hMarkLim,hMarkRead⟩ :=
      hSingleton κ ⟨hκ,min_le_left ..⟩ i g hgS w t.val
    let Table (m : ℕ) := Σ V : SelectedScalarInputWord → NativeEarlierJoinWord m, Side → ∀ a, VM (V a).degree m
    let ordinary : Table 0 := ⟨ord t.val,fun L => O L t.val⟩
    let singleton : Table 1 := ⟨marked,U⟩
    let table : (m : Fin 2) → Table m.val :=
      Fin.cases ordinary (fun k => Fin.cases singleton (fun i => i.elim0) k)
    let v m := (table m).1
    let u L m := (table m).2 L
    let E' (m : Fin 2) := if m = 0 then E else Em
    have hE' (m : Fin 2) : (∑' a, E' m a) < ⊤ := by
      refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun i => i.elim0) k) m
      · exact hE
      · exact hEm
    have hV (m : Fin 2) (a : SelectedScalarInputWord) :
        (∫⁻ x, referencePlanar_steinerWeight κ (R t.val • x) ∂(v m a).measure.variation) < ⊤ ∧
        Tendsto (fun L => earlierJoinBirthTorusMoment D κ (R t.val) (hR t.val) L
          (u L m a - (v m a).measure)) l (𝓝 0) := by
      exact Fin.cases (hOrdLim t.val a) (fun k => Fin.cases (hMarkLim a) (fun i => i.elim0) k) m
    have hEWords : ∀ᶠ L in l, ∀ m a,
        wordMass (2*ρ) t.val L (v m a).dirs (u L m a) ≤ E' m a := by
      filter_upwards [hOrdRows t.val,hMarkRead] with L hO hU m a
      exact Fin.cases (hO.2 a) (fun k => Fin.cases (hU.1 a) (fun i => i.elim0) k) m
    obtain ⟨Prc,B,hPrc,hB,hPrice,hCmp,hMom,hFibre⟩ :=
      hBirth i g t.val (hz t.val) κ ρ hκ.le hκBirth hρBirth v u E' hE'
        (by simpa only [E',ite_eq_left rfl] using hSmallBirth) hV hEWords
    let start := t.val+1
    have hRad : R start = R t.val/2 := wardEarlierJoinBirth_successorRadius t.val
    let birth := earlierJoinPlaneBirthFamily D g t.val (fun r k => v (wardEarlierJoinBirthSlotKind r k))
    let A (L : Side) :=
      let : Fact (0 < T L) := ⟨hT L⟩
      earlierJoinMovingBirthMeasure D g t.val L.val (fun r k => v (wardEarlierJoinBirthSlotKind r k))
        (fun r k => u L (wardEarlierJoinBirthSlotKind r k))
    let J := Σ r : ℕ, Fin (r+2) → SelectedScalarInputWord
    let K (p : J) := NativePositionRetainedSubset
      (fun k => (v (wardEarlierJoinBirthSlotKind p.1 k) (p.2 k)).degree)
      (fun k => (v (wardEarlierJoinBirthSlotKind p.1 k) (p.2 k)).colors)
    let e : (Σ a : J, K a) ≃ birth.1 :=
      @Equiv.sigmaAssoc ℕ (fun r => Fin (r+2) → SelectedScalarInputWord) (fun r p => K ⟨r,p⟩)
    let Y (L : Side) (n : ℤ × ℤ) : Alg (irDim c L.val) :=
      (nativeReceivingPairStep D g L.val t.val (absorb L n t.val).2.1 ((absorb L n t.val).1,0)).2
    refine wardEarlierJoinBirth_feed_of_radius_eq (H := birth.1) (J := J) (K := K)
      (q := R t.val / 2) (q' := R start)
      (P := birthTerminalOrders l (m := fun L : Side => irDim c L.val) mode graph transfer j start Y)
      e D κ ρ (half_pos (hR t.val)) (hR start) hRad birth.2 A B hCmp hMom hFibre ?_
    intro hCmp' hMom' hFibre'
    refine buildBirth (H := birth.1) (J := J) (K := K) e start t.isLt birth.2 A B hB
      hCmp' hMom' hFibre' Y ?_
    have hLarge : ∀ᶠ L : Side in l, 1 ≤ T L :=
      hPull.eventually ((tendsto_id.const_mul_atTop (packet7InitialRadius_half_pos D)).eventually_ge_atTop 1)
    filter_upwards [hLarge,hOrdRows t.val,hMarkRead,hBirthGuard t.val,hPrice,hEWords] with
      L hTL hOL hML hGuard hPriceL hWordsL n
    let : Fact (0 < T L) := ⟨hT L⟩
    let : Fact (0 < R t.val*T L) := ⟨mul_pos (hR t.val) (hT L)⟩
    have hMass (m : Fin 2) : nativeEarlierJoinFamilyMass (fun a => {v m a with measure := u L m a})
        (T L) κ ρ (R t.val) < ⊤ := by
      rw [nativeEarlierJoinFamilyMass]
      refine (nativeJetFamilyMassAt_mono_degreeWeight (fun a => (v m a).degree) (T L) κ ρ (2*ρ)
        (R t.val) (R t.val) hρ.le (by linarith) (hR t.val).le (fun a => (v m a).dirs) (u L m)).trans_lt ?_
      rw [nativeJetFamilyMassAt, dite_eq_left (mul_pos (hR t.val) (hT L)), nativeJetFamilyMass]
      exact (ENNReal.tsum_le_tsum (hWordsL m)).trans_lt (hE' m)
    obtain ⟨hx,hy,hxq,hyq,hxRead,hyRead⟩ := hML.2 n
    exact hBirthRead i g hgB t.val L.val L.property hTL ((hz t.val).trans (by norm_num))
      hGuard.1 hGuard.2.1 hGuard.2.2 v (u L) κ ρ hκ.le hρ
      (absorb L n t.val).1 (absorb L n t.val).2.1 n hx hy hxq hyq hMass Prc hPrc hPriceL hOL.1 hxRead hyRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
