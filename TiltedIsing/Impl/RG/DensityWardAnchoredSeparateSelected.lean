-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredSeparateOrders
public import TiltedIsing.Impl.RG.DensityWardRestoredSelectedWords
import TiltedIsing.Impl.RG.DensityTransferWordRescale
import TiltedIsing.Impl.RG.DensityWardSampledSingletonMass
import TiltedIsing.Impl.Reference.SquareChartConnectedInputDivision
import all TiltedIsing.Impl.RG.DensityTransferHistoryRouting
import TiltedIsing.Impl.Reference.PositionShellSectorReadout
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import all TiltedIsing.Impl.Reference.ReceivingContractions
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Filter MeasureTheory Metric Set TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann
open scoped BigOperators ENNReal Topology

private theorem wardSeparateGroupedMaskedRead
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L) (w : ℤˣ)
    (a : (ℤ × ℤ) → (ℤ × ℤ) → ℂ)
    (raw : ∀ t : Fin 2, ∀ p : SelectedScalarInputWord, VM p.1.val t.val)
    [hRaw : ∀ t p, IsFiniteMeasure (raw t p).variation] :
    let c := packet7InitialRadius D
    let window : Window := ⟨D,L,hL,0⟩
    let Q := nativeReceivingLowModeProjection c L j
    let M (z : ℤ × ℤ) := packet7C3WardAbsorbedMarks D g L w w (a z) (a (-z)) j
    let div := (nativeDivisor D g j)⁻¹
    let ζ (t : Fin 2) := if t = 0 then 1 else div
    let m (r : ℕ) (k : Fin (r+2)) : Fin 2 :=
      ⟨earlierJoinBirthArity r k, by unfold earlierJoinBirthArity; split <;> omega⟩
    (∀ z, (M z).1 = (M (-z)).2.1 ∧ parityMap _ (M z).1 = (M z).1) →
    (∀ t : Fin 2, ∀ (z : ℤ × ℤ) v,
      HasSum (fun p : SelectedScalarInputWord => (basis _).coord v (Q
        (finiteWindowTransferWord window (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
          (fun _ => z) (raw t p)))) ((basis _).coord v (Q (if t = 0 then p8Exponent D g L j else (M z).1)))) →
    ∀ n r,
      let X : Fin (r+2) → Alg (irDim c L) := Fin.addCases (m := r) (n := 2)
        (fun _ => p8Exponent D g L j)
        (fun k => if k = 0 then rescaleEven div (M (-n)).1 else rescaleEven div (M (-n)).2.1)
      (∀ k, parityMap _ (X k) = X k) ∧
      ∀ k v, HasSum (fun p : SelectedScalarInputWord => (basis _).coord v (Q
        (finiteWindowTransferWord window (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
          (fun z => if (earlierJoinBirthSlots r).symm ⟨k,z⟩ = 0 then -n else n)
          (ζ (m r k)^(p.1.val/2) • raw (m r k) p)))) ((basis _).coord v (Q (X k))) := by
  intro c window Q M div ζ m hPar hRead n r X
  have hSwap := (hPar n).1
  have hLeftX : parityMap _ (rescaleEven div (M (-n)).1) = rescaleEven div (M (-n)).1 := by
    rw [parityMap_rescaleEven, (hPar (-n)).2]
  have hRightX : parityMap _ (rescaleEven div (M (-n)).2.1) = rescaleEven div (M (-n)).2.1 := by
    rw [← hSwap, parityMap_rescaleEven, (hPar n).2]
  refine ⟨?_, ?_⟩
  · intro k
    induction k using Fin.addCases with
    | left k => simpa only [X, Fin.addCases_left] using p8Exponent_even D g L j
    | right k =>
      by_cases hk : k = 0
      · simpa only [X, Fin.addCases_right, ite_eq_left hk] using hLeftX
      · simpa only [X, Fin.addCases_right, ite_eq_right hk] using hRightX
  · intro k v
    let coord (Y : Alg (irDim c L)) := (basis _).coord v (Q Y)
    let eval (t : Fin 2) (qL : Fin t.val → ℤ × ℤ) (p : SelectedScalarInputWord) :=
      coord (finiteWindowTransferWord window (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
        qL (ζ t^(p.1.val/2) • raw t p))
    have hOrd (t : Fin 2) (ht : t = 0) (qL : Fin t.val → ℤ × ℤ) :
        HasSum (eval t qL) (coord (p8Exponent D g L j)) := by
      subst t
      have hq : qL = fun _ => n := funext fun z => Fin.elim0 (show Fin 0 from z)
      simpa only [eval, hq, coord, ζ, ite_true, one_pow, one_smul] using hRead 0 n v
    obtain ⟨u, _, hQ⟩ := coord_receivingProjection c L j v
    have hScale (Y : Alg (irDim c L)) :
        coord (rescaleEven div Y) = div^(v.card/2) * coord Y := by
      simp only [coord, Q, hQ, coord_rescaleEven, mul_left_comm]
    have hMark (z : ℤ × ℤ) (t : Fin 2) (ht : t = 1) (qL : Fin t.val → ℤ × ℤ)
        (hqL : ∀ y, qL y = z) : HasSum (eval t qL) (coord (rescaleEven div (M z).1)) := by
      subst t
      have hOne : (1 : Fin 2) ≠ 0 := by decide
      rw [hScale]
      have h : HasSum (fun p : SelectedScalarInputWord => coord
          (finiteWindowTransferWord window (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
            (fun _ => z) (raw 1 p))) (coord (M z).1) := by
        simpa only [coord, ite_eq_right hOne] using hRead 1 z v
      refine (h.mul_left (div^(v.card/2))).congr_fun fun p => ?_
      have hq : qL = fun _ => z := funext hqL
      simp only [eval, hq, ζ, ite_eq_right hOne]
      rw [finiteWindowTransferWord_rescale, hScale]
    induction k using Fin.addCases with
    | left k =>
      have hm : m r (Fin.castAdd 2 k) = 0 := Fin.ext (if_neg (not_le.mpr k.isLt))
      simpa only [X, Fin.addCases_left] using hOrd _ hm
        (fun z => if (earlierJoinBirthSlots r).symm ⟨Fin.castAdd 2 k,z⟩ = 0 then -n else n)
    | right k =>
      have hm : m r (Fin.natAdd r k) = 1 := Fin.ext (if_pos (Nat.le_add_right r _))
      let z₀ := if k = 0 then -n else n
      let qL (z : Fin (m r (Fin.natAdd r k)).val) :=
        if (earlierJoinBirthSlots r).symm ⟨Fin.natAdd r k,z⟩ = 0 then -n else n
      have hSource (z : Fin (m r (Fin.natAdd r k)).val) : qL z = z₀ := by
        have hIndex : (earlierJoinBirthSlots r).symm ⟨Fin.natAdd r k,z⟩ = k :=
          Fin.ext (Nat.add_sub_cancel_left r k.val)
        simp only [qL, z₀, hIndex]
      have h := hMark z₀ _ hm qL hSource
      by_cases hk : k = 0
      · simpa only [X, Fin.addCases_right, ite_eq_left hk, z₀] using h
      · simpa only [X, Fin.addCases_right, ite_eq_right hk, z₀, ← hSwap] using h

/-- The centered ordinary history and its two sampled singleton marks
supply the separate-slot anchored orders with one summable envelope. -/
theorem selectedWardSeparateAnchoredOrders_of_centered_and_sampledSeeds
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hVacCap : s.val ≤ (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose)
    (hRate : Packet7R0QuarticIncrementRate (packet7C3SelectedChart P))
    (dᵣ : ℝ) (hdᵣ : 0 < dᵣ)
    (hRatio : ∀ i g, ‖g‖ < dᵣ → ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/201) :
    ∃ δ > 0, ∀ i, ∀ g ∈ ball (0 : ℂ) δ, ∀ (w : ℤˣ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let a (n k : ℤ × ℤ) := if k = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
      ∃ (U : ℝ → ℕ → VectorMeasure (Pos 0 2) ℂ) (u : ℕ → VectorMeasure (Pos 0 2) ℂ)
        (A : ℕ → ℝ≥0∞), (∑' r, A r) ≠ ⊤ ∧
        (∀ L r, (U L r).variation univ ≤ A r) ∧
        (∀ r, Tendsto (fun L => (U L r).etvDist (u r)) atTop (𝓝 0)) ∧
        ∀ᶠ L : ℝ in atTop, ∀ n : ℤ × ℤ, ∀ r : ℕ,
          let p := packet7C3WardPeriodicMode (c/2*L) n
          let M := packet7C3WardAbsorbedMarks D g L w w (a (-n)) (a n) j
          let divM := rescaleEven (m := irDim c L) (nativeDivisor D g j)⁻¹
          p8IndexedFourierChildReadout (U L r)
              (Sum.elim Fin.elim0 fun k => if k = 0 then -p else p) =
            ((L : ℂ)^2)⁻¹ * p8Graph c L (nativeReceivingCovariance D g L j) r (n := r+1)
              (Fin.addCases (m := r) (n := 2) (fun _ => p8Exponent D g L j)
                (fun k => if k = 0 then divM M.1 else divM M.2.1)) scalarPart := by
  classical
  obtain ⟨κCap, ρMin, q, hκCap, _, hq, hOrders⟩ := selectedWardSeparateAnchoredOrders_of_groupedSlots P
  obtain ⟨d, κ, ρ, hd, hκ, hρ, hFloor, hCap, hGroups⟩ :=
    selectedWardRestoredSharedWords_of_centered_and_sampledSeeds_withBudget P hsupport hPrinted
      hVacCap hRate dᵣ hdᵣ hRatio (ρMin * Real.sqrt 2) κCap (1/(2*q)) hκCap (by positivity)
  obtain ⟨e, he, hEven⟩ := selectedWardSampledSingletons_even_and_translate P
  refine ⟨min d (min dᵣ e), lt_min hd (lt_min hdᵣ he), ?_⟩
  intro i g hg w j D c a
  have hgD := ball_subset_ball (min_le_left d _) hg
  have hgR := ball_subset_ball ((min_le_right d _).trans (min_le_left dᵣ e)) hg
  have hgE := ball_subset_ball ((min_le_right d _).trans (min_le_right dᵣ e)) hg
  have hz := hRatio i g (mem_ball_zero_iff.mp hgR) j
  obtain ⟨E, hE, hBudget, hRows⟩ := hGroups i g hgD w j
  choose U V hPlaneMass hConverge hEvent using hRows
  let Side := Ioi (0 : ℝ)
  let l : Filter Side := comap Subtype.val atTop
  let T (L : Side) := c/2*L.val
  let R := ((2 : ℝ)^j)⁻¹
  have hR : 0 < R := by dsimp [R]; positivity
  have hT (L : Side) : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) L.property
  let hRT (L : Side) : Fact (0 < R*T L) := ⟨mul_pos hR (hT L)⟩
  have hPull : Tendsto (Subtype.val : Side → ℝ) l atTop := tendsto_comap
  have hMap : map (Subtype.val : Side → ℝ) l = atTop := by
    apply map_comap_of_mem
    rw [Subtype.range_val_subtype]
    exact eventually_gt_atTop 0
  let ρ' := ρ / Real.sqrt 2
  have hρ' : 0 < ρ' := by dsimp [ρ']; positivity
  have hρMin : ρMin ≤ ρ' := (le_div_iff₀ (by positivity)).2 hFloor
  let ζ : Fin 2 → ℂ := fun m => if m = 0 then 1 else (nativeDivisor D g j)⁻¹
  have hζ (m : Fin 2) : ‖ζ m‖ ≤ 2 := by
    by_cases hm : m = 0
    · simp [ζ, hm]
    · simpa only [ζ, if_neg hm] using
        (norm_nativeDivisor_inv_le_of_ratio D g j (hz.trans (by norm_num))).trans
          (by norm_num : (17 : ℝ)/16 ≤ 2)
  let tag (m : Fin 2) (p : SelectedScalarInputWord) : SectorWord m.val := ⟨p.1.val,p.2,fun _ => 0⟩
  let f (p : SelectedScalarInputWord) := p.1.val
  let β (p : SelectedScalarInputWord) := Prod.fst ∘ p.2
  let dirs (p : SelectedScalarInputWord) := selectedPlaneDirections ∘ p.2
  let raw (L : Side) (m : Fin 2) (p : SelectedScalarInputWord) := U m L.val (tag m p)
  let torusMass (L : Side) (m : Fin 2) (p : SelectedScalarInputWord) (v : VM (f p) m.val) :=
    let : Fact (0 < R*T L) := hRT L
    nativeJetMass (T L) κ ρ R R (dirs p) v
  let good (L : Side) := ∀ m p, torusMass L m p (raw L m p) ≤ E m p
  have hGood : ∀ᶠ L in l, good L := by
    have hall := (eventually_all (ι := Fin 2)).2 fun m => hPull.eventually (hEvent m)
    exact hall.mono fun L h m p => ((h m L.property).1 p).1
  let moving (L : Side) (m : Fin 2) (p : SelectedScalarInputWord) : VM (f p) m.val :=
    if good L then ζ m^(f p/2) • raw L m p else 0
  let plane (m : Fin 2) (p : SelectedScalarInputWord) : VM (f p) m.val :=
    ζ m^(f p/2) • V m (tag m p)
  have hMovingMass (L : Side) (m : Fin 2) (p : SelectedScalarInputWord) :
      let : Fact (0 < R*T L) := hRT L
      nativeJetMass (T L) κ ρ' R R (dirs p) (moving L m p) ≤ E m p := by
    intro hFact
    by_cases hL : good L
    · rw [show moving L m p = ζ m^(f p/2) • raw L m p from if_pos hL]
      exact (nativeSquareSource_inputDegreeReserve (T L) κ ρ R R 2 hR.le hρ.le
        (by norm_num) (ζ m) (hζ m) (dirs p) (raw L m p)).trans (hL m p)
    · simp [moving, hL, nativeJetMass, VectorMeasure.variation_zero]
  have hMovingFin (L : Side) (m : Fin 2) (p : SelectedScalarInputWord) :
      IsFiniteMeasure (moving L m p).variation := by
    let : Fact (0 < R*T L) := hRT L
    exact isFiniteMeasure_variation_of_nativeJetMass_lt_top (T L) κ ρ' R R hκ.le hρ' hR
      p.1.property.2 (dirs p) (moving L m p)
      ((hMovingMass L m p).trans_lt ((ENNReal.le_tsum p).trans_lt (hE m)))
  have hPlaneMoment (m : Fin 2) (p : SelectedScalarInputWord) :
      (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(plane m p).variation) < ⊤ := by
    have hTerm := (ENNReal.le_tsum (tag m p)).trans_lt (hPlaneMass m)
    let price := ENNReal.ofReal (ρ^(f p) * (Real.sqrt R)^(f p) *
      R^(ordinaryJetOrder (dirs p) + m.val) / R^2)
    have hPrice : price ≠ 0 := by dsimp [price]; positivity
    change price * (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(V m (tag m p)).variation) < ⊤ at hTerm
    have hFinite := ENNReal.lt_top_of_mul_ne_top_right hTerm.ne hPrice
    simp only [plane, VectorMeasure.variation_smul, lintegral_smul_measure]
    exact ENNReal.mul_lt_top (by finiteness) hFinite
  have hPlaneFin (m : Fin 2) (p : SelectedScalarInputWord) : IsFiniteMeasure (plane m p).variation := by
    let : Nonempty (Fin (f p) ⊕ Fin m.val) := ⟨.inl ⟨0,p.1.property.2⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ.le (R • y)).trans_lt
      (hPlaneMoment m p)
  have hLimit (m : Fin 2) (p : SelectedScalarInputWord) :
      Tendsto (fun L : Side =>
        let : Fact (0 < R*T L) := hRT L
        nativeJetMass (T L) κ ρ' R R (dirs p) (moving L m p - plane m p)) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ((hConverge m).comp hPull)
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hGood] with L hL
    let : Fact (0 < R*T L) := hRT L
    change nativeJetMass (T L) κ ρ' R R (dirs p) (moving L m p - plane m p) ≤ _
    have hDiff : moving L m p - plane m p = ζ m^(f p/2) • (raw L m p - V m (tag m p)) := by
      simp only [moving, ite_eq_left hL, plane, smul_sub]
    rw [hDiff]
    refine (nativeSquareSource_inputDegreeReserve (T L) κ ρ R R 2 hR.le hρ.le
      (by norm_num) (ζ m) (hζ m) (dirs p) (raw L m p - V m (tag m p))).trans ?_
    change _ ≤ nativeJetFamilyMassAt (fun p : SectorWord m.val => p.1)
      (T L) κ ρ R R (fun p => selectedPlaneDirections ∘ p.2.1) (U m L.val - V m)
    simp only [nativeJetFamilyMassAt, dif_pos (hRT L).out]
    exact ENNReal.le_tsum (f := fun t : SectorWord m.val => nativeJetMass
      (T L) κ ρ R R (selectedPlaneDirections ∘ t.2.1) (U m L.val t - V m t)) (tag m p)
  let m (r : ℕ) (k : Fin (r+2)) : Fin 2 :=
    ⟨earlierJoinBirthArity r k, by unfold earlierJoinBirthArity; split <;> omega⟩
  have hml (r : ℕ) (k : Fin r) : m r (Fin.castAdd 2 k) = 0 :=
    Fin.ext (if_neg (not_le.mpr k.isLt))
  have hmr (r : ℕ) (k : Fin 2) : m r (Fin.natAdd r k) = 1 :=
    Fin.ext (if_pos (Nat.le_add_right r _))
  let X (L : Side) (n : ℤ × ℤ) (r : ℕ) : Fin (r+2) → Alg (irDim c L.val) :=
    let M := packet7C3WardAbsorbedMarks D g L.val w w (a (-n)) (a n) j
    let divM := rescaleEven (m := irDim c L.val) (nativeDivisor D g j)⁻¹
    Fin.addCases (m := r) (n := 2) (fun _ => p8Exponent D g L.val j)
      (fun k => if k = 0 then divM M.1 else divM M.2.1)
  have hSlot (r : ℕ) (k : Fin (r+2)) (p : SelectedScalarInputWord) :
      E (m r k) p = Fin.addCases (fun _ : Fin r => E 0) (fun _ => E 1) k p := by
    induction k using Fin.addCases with
    | left k => rw [hml, Fin.addCases_left]
    | right k => rw [hmr, Fin.addCases_right]
  have hSmall : ENNReal.ofReal q * (∑' p, E 0 p) ≤ (2 : ℝ≥0∞)⁻¹ := by
    refine (mul_le_mul' le_rfl hBudget).trans_eq ?_
    rw [← ENNReal.ofReal_mul hq.le]
    have hq' : q * (1/(2*q)) = 1/2 := by field_simp
    rw [hq', one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hActualRead : ∀ᶠ L in l, ∀ n r,
      (∀ k, parityMap _ (X L n r k) = X L n r k) ∧
      ∀ k v, let Q := nativeReceivingLowModeProjection c L.val j
        HasSum (fun p : SelectedScalarInputWord => (basis _).coord v (Q
          (finiteWindowTransferWord ⟨D,L.val,L.property,0⟩ (β p) (dirs p)
            (fun z => if (earlierJoinBirthSlots r).symm ⟨k,z⟩ = 0 then -n else n)
            (moving L (m r k) p)))) ((basis _).coord v (Q (X L n r k))) := by
    have hall := (eventually_all (ι := Fin 2)).2 fun m => hPull.eventually (hEvent m)
    filter_upwards [hGood,hall,hPull.eventually (hEven i g hgE w)] with L hL hRead hPar n r
    let : Fact (0 < R*T L) := hRT L
    have hFin (t : Fin 2) (p : SelectedScalarInputWord) : IsFiniteMeasure (raw L t p).variation :=
      isFiniteMeasure_variation_of_nativeJetMass_lt_top (T L) κ ρ R R hκ.le hρ hR
        p.1.property.2 (dirs p) (raw L t p)
        ((hL t p).trans_lt ((ENNReal.le_tsum p).trans_lt (hE t)))
    have hMasked := @wardSeparateGroupedMaskedRead D g j L.val L.property w a (raw L)
      hFin (fun z => ⟨(hPar j z).1, (hPar j z).2.1⟩)
    have hMasked' := hMasked (fun t z v => by
      simpa only [raw, tag, nativePositionTorusTrackTarget, ite_true, zero_add, p8Exponent] using
        ((hRead t L.property).2 z v).1)
    simpa only [X, moving, ite_eq_left hL, ζ, β, dirs, f, neg_neg] using hMasked' n r

  obtain ⟨S, u, A, hA, hMass, hLim, hRead⟩ := @hOrders i g j κ ρ' hκ.le hCap hρMin
    (hz.trans (by norm_num)) SelectedScalarInputWord f β dirs
    (fun p k => selectedPlaneDirections_length_le_two (p.2 k))
    (fun p => p.1.property.1) (fun p => p.1.property.2)
    (fun L r k p => moving L (m r k) p) (fun r k p => plane (m r k) p)
    (fun L r k => hMovingFin L (m r k)) (fun r k => hPlaneFin (m r k))
    (fun r k => hPlaneMoment (m r k)) (fun r k => hLimit (m r k))
    (E 0) (E 1) (hE 0).ne (hE 1).ne hSmall (Eventually.of_forall fun L r k p =>
      (hMovingMass L (m r k) p).trans_eq (hSlot r k p)) X hActualRead
  let S' : ℝ → ℕ → VectorMeasure (Pos 0 2) ℂ :=
    Function.extend (Subtype.val : Side → ℝ) S 0
  have hS (L : Side) : S' L.val = S L := Subtype.val_injective.extend_apply _ _ _
  refine ⟨S',u,A,hA,?_,fun r => ?_,?_⟩
  · intro L r
    by_cases h : 0 < L
    · rw [hS ⟨L,h⟩]
      exact hMass ⟨L,h⟩ r
    · have hOut : L ∉ range (Subtype.val : Side → ℝ) := by
        rintro ⟨L',rfl⟩
        exact h L'.property
      rw [show S' L = 0 from Function.extend_apply' _ _ _ hOut]
      simp
  · rw [← hMap, tendsto_map'_iff]
    exact (hLim r).congr fun L => by simp only [Function.comp_apply, hS]
  · rw [← hMap, eventually_map]
    exact hRead.mono fun L h n r => by simpa only [hS] using h n r

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
