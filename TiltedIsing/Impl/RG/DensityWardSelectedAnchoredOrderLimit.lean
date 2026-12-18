-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardSelectedAnchoredShellLimit
public import TiltedIsing.Impl.RG.DensityWardSingletonOrderSum
import TiltedIsing.Impl.RG.O4ReferenceLaterShellCoefficientSeries
public import TiltedIsing.Impl.RG.O4ReferenceLaterShellSeriesCutoffs
import all TiltedIsing.Impl.RG.O4ReferenceLaterShellSeriesCutoffs
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingUniform
import TiltedIsing.Impl.Reference.SelectedColumnVacuumLog
import TiltedIsing.Impl.Reference.ReceivingScalar

public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The signed graph orders sum to one anchored moving measure. Its
variation limit and all-transfer singleton read hold before any shell
test is chosen. -/
theorem selectedWardAnchoredRows_of_orderLimits
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (hs : s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val) :
    ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ g ∈ ball (0 : ℂ) δ, ∀ (w : ℤˣ) (j : ℕ)
      (μ : ℝ → ℕ → VectorMeasure (Pos 0 2) ℂ) (ν : ℕ → VectorMeasure (Pos 0 2) ℂ)
      (hν : (∑' r, (ν r).variation univ) ≠ ⊤)
      (B : ℕ → ℝ≥0∞), (∑' r, B r) ≠ ⊤ →
      (∀ᶠ L : ℝ in atTop, (∑' r, (μ L r).variation univ) ≠ ⊤ ∧
        ∀ r, (μ L r).etvDist (ν r) ≤ B r) →
      (∀ r, Tendsto (fun L => (μ L r).etvDist (ν r)) atTop (𝓝 0)) →
      (∀ᶠ L : ℝ in atTop, ∀ n : ℤ × ℤ,
        let p := packet7C3WardPeriodicMode (c/2*L) n
        let v : Fin 0 ⊕ Fin 2 → ℝ × ℝ := Sum.elim Fin.elim0 fun l => if l = 0 then -p else p
        let A := packet7C3WardAbsorbedMarks D g L w w (Pi.single (-n) 1) (Pi.single n 1) j
        let C := nativeReceivingCovariance D g L j
        let V := p8Exponent D g L j
        let divide := rescaleEven (m := irDim c L) (nativeDivisor D g j)⁻¹
        parityMap _ A.1 = A.1 ∧ parityMap _ A.2.1 = A.2.1 ∧ parityMap _ A.2.2 = A.2.2 ∧
        ∀ r, p8IndexedFourierChildReadout (μ L r) v = ((L : ℂ)^2)⁻¹ *
          (p8Graph c L C r (n := r+1)
            (Fin.addCases (m := r) (n := 2) (fun _ => V)
              (fun k => if k = 0 then divide A.1 else divide A.2.1)) scalarPart +
          p8Graph c L C r (Fin.lastCases (divide A.2.2) (fun _ : Fin r => V)) scalarPart)) →
      ∃ m : ℝ → VectorMeasure (Pos 0 2) ℂ,
        (∀ L, IsFiniteMeasure (m L).variation) ∧
        Tendsto (fun L => (m L).etvDist (referenceUV_sumCoefficients ν hν)) atTop (𝓝 0) ∧
        ∀ᶠ L : ℝ in atTop, ∀ n : ℤ × ℤ,
          let p := packet7C3WardPeriodicMode (c/2*L) n
          ((L : ℂ)^2)⁻¹ * packet7C3WardTestedShellScalar D g L w w
            (Pi.single (-n) 1) (Pi.single n 1) j =
            p8IndexedFourierChildReadout (m L) (Sum.elim Fin.elim0 fun l => if l = 0 then -p else p) := by
  classical
  obtain ⟨θ, Γ, dVac, hθ, hΓ, hdVac, hVacLog⟩ := selectedNativeColumnVacuumLog_of_uniformReceivingRows P
  let ordinary := selectedNativeSharpReceivingRows_of_proposition10 support hsupport hPrinted
  obtain ⟨dOrd, κ, ρ, eOrd, _, hdOrd, hκ, _, _, hDegree, _, hSmall, _, _, _, hOrdinary⟩ :=
    ordinary.choose_spec.2 P (hs.trans (min_le_left ..)) θ Γ 1 hθ hΓ one_pos
  let d := min dOrd dVac
  have hDiscOrd : ball (0 : ℂ) d ⊆ ball 0 dOrd := ball_subset_ball (min_le_left ..)
  refine ⟨d, lt_min hdOrd hdVac, ?_⟩
  intro i D c g hg w j μ ν hν B hB hDom hLim hRead
  let rows (L : ℝ) : ℕ → VectorMeasure (Pos 0 2) ℂ :=
    if (∑' r, (μ L r).variation univ) ≠ ⊤ then μ L else ν
  have hRows (L : ℝ) : (∑' r, (rows L r).variation univ) ≠ ⊤ := by
    by_cases h : (∑' r, (μ L r).variation univ) ≠ ⊤
    · simpa only [rows, ite_eq_left h] using h
    · simpa only [rows, ite_eq_right h] using hν
  have hAgree : ∀ᶠ L : ℝ in atTop, rows L = μ L :=
    hDom.mono fun L h => ite_eq_left h.1
  let m L := referenceUV_sumCoefficients (rows L) (hRows L)
  let v := referenceUV_sumCoefficients ν hν
  haveI (L : ℝ) : IsFiniteMeasure (m L).variation := o4SumCoefficients_finiteVariation _ _
  haveI : IsFiniteMeasure v.variation := o4SumCoefficients_finiteVariation _ _
  have hVariation : Tendsto (fun L => (m L).etvDist v) atTop (𝓝 0) :=
    o4SumCoefficients_tendsto_of_dominated atTop rows ν hRows hν B hB
      (by filter_upwards [hDom, hAgree] with L h hEq r
          simpa only [hEq] using h.2 r)
      (fun r => (hLim r).congr' (hAgree.mono fun L hEq => by dsimp only; rw [hEq]))
  refine ⟨m, fun L => inferInstance, hVariation, ?_⟩
  obtain ⟨hRatio, hVacuum, u, hRowsOrd, _⟩ := hOrdinary i
  have hVac k := (hVacuum k).mono fun _ h z hz => h z (hDiscOrd hz)
  have hOrd : SelectedOrdinaryUniformReceivingRows D d κ ρ eOrd u :=
    fun k => (hRowsOrd k).mono fun _ h z hz => h z (hDiscOrd hz)
  have hGuard := hVacLog i d κ ρ eOrd (min_le_right ..) hκ.le hDegree hSmall u hOrd
    (fun z hz => hRatio z (hDiscOrd hz)) hVac
  filter_upwards [hGuard j, hVac j, hRead, hAgree] with L hGuardL hVacL hReadL hEq
  intro n
  obtain ⟨hUV, hIR, hLog⟩ := hGuardL g hg
  have hZero := scalarPart_nativeReceivingExponent_eq_zero_of_vacua D g L j hUV hIR
  obtain ⟨hLeft, hRight, hJoint, hOrder⟩ := hReadL n
  apply wardSingletonShell_area_eq_fourier_sumCoefficients D g L w w n j (hVacL g hg) (rows L) (hRows L)
    hLeft hRight hJoint hZero
  · simpa only [p8Exponent, nativePositionTorusTrackTarget, ite_true, zero_add,
      vacuumLogCoefficient_eq_cumulant, stepLogCoefficient_eq_cumulant,
      scalarPart_phiEmbed, map_smul, smul_eq_mul] using hLog
  · simpa only [hEq] using hOrder

/-- The signed graph orders give the tested shell limit when their
anchored measures converge with a common summable variation bound. The
same summed plane row supplies the profile for all test functions. -/
theorem packet8_selectedShortLagShellLimit_of_anchoredOrders
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (hs : s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val) :
    ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ g ∈ ball (0 : ℂ) δ, ∀ (w : ℤˣ) (j : ℕ)
      (μ : ℝ → ℕ → VectorMeasure (Pos 0 2) ℂ) (ν : ℕ → VectorMeasure (Pos 0 2) ℂ)
      (hν : (∑' r, (ν r).variation univ) ≠ ⊤)
      (B : ℕ → ℝ≥0∞), (∑' r, B r) ≠ ⊤ →
      (∀ᶠ L : ℝ in atTop, (∑' r, (μ L r).variation univ) ≠ ⊤ ∧
        ∀ r, (μ L r).etvDist (ν r) ≤ B r) →
      (∀ r, Tendsto (fun L => (μ L r).etvDist (ν r)) atTop (𝓝 0)) →
      (∀ᶠ L : ℝ in atTop, ∀ n : ℤ × ℤ,
        let p := packet7C3WardPeriodicMode (c/2*L) n
        let v : Fin 0 ⊕ Fin 2 → ℝ × ℝ := Sum.elim Fin.elim0 fun l => if l = 0 then -p else p
        let A := packet7C3WardAbsorbedMarks D g L w w (Pi.single (-n) 1) (Pi.single n 1) j
        let C := nativeReceivingCovariance D g L j
        let V := p8Exponent D g L j
        let divide := rescaleEven (m := irDim c L) (nativeDivisor D g j)⁻¹
        parityMap _ A.1 = A.1 ∧ parityMap _ A.2.1 = A.2.1 ∧ parityMap _ A.2.2 = A.2.2 ∧
        ∀ r, p8IndexedFourierChildReadout (μ L r) v = ((L : ℂ)^2)⁻¹ *
          (p8Graph c L C r (n := r+1)
            (Fin.addCases (m := r) (n := 2) (fun _ => V)
              (fun k => if k = 0 then divide A.1 else divide A.2.1)) scalarPart +
          p8Graph c L C r (Fin.lastCases (divide A.2.2) (fun _ : Fin r => V)) scalarPart)) →
      ∀ (φ : (ℝ × ℝ) → ℝ), Continuous φ → HasCompactSupport φ →
      ∀ (J₁ J₂ : (ℝ × ℝ) → ℂ), HasCompactSupport J₁ → HasCompactSupport J₂ →
        (∀ p, J₁ (-p) * J₂ p = (φ p : ℂ)) →
      letI := o4SumCoefficients_finiteVariation ν hν
      let profile := packet8AnchoredWardShellProfile (c/2) (referenceUV_sumCoefficients ν hν)
      Integrable (fun p => φ p • profile p) ∧
      Tendsto (fun L => packet7C3WardTestedShellScalar D g L w w
        (packet7C3WardPeriodizedFourier D L (J₁ ∘ (packet7C3Parameters D).chartInv))
        (packet7C3WardPeriodizedFourier D L (J₂ ∘ (packet7C3Parameters D).chartInv)) j)
        atTop (𝓝 (∫ p, φ p • profile p)) := by
  obtain ⟨d, hd, hRows⟩ := selectedWardAnchoredRows_of_orderLimits support hsupport hPrinted P hs
  obtain ⟨e, he, hShell⟩ := packet8_selectedShortLagShellLimit_of_singletonRead P
  refine ⟨min d e, lt_min hd he, ?_⟩
  intro i D c g hg w j μ ν hν B hB hDom hLim hRead φ hCont hCompact J₁ J₂ hJ₁ hJ₂ hPair
  obtain ⟨m, hm, hVariation, hSingleton⟩ :=
    hRows i g (ball_subset_ball (min_le_left d e) hg) w j μ ν hν B hB hDom hLim hRead
  let : IsFiniteMeasure (referenceUV_sumCoefficients ν hν).variation := o4SumCoefficients_finiteVariation _ _
  exact hShell i g (ball_subset_ball (min_le_right d e) hg) w j φ hCont hCompact
    J₁ J₂ hJ₁ hJ₂ hPair m (referenceUV_sumCoefficients ν hν) hVariation
    (hSingleton.mono fun L h n _ => h n)

/-- Combine the separate-slot and joined graph measures at each ordinary
order. Their summable variation bounds give the domination required by the
selected tested shell limit, including at ordinary order zero. -/
theorem wardAnchoredOrders_domination_of_separate_and_joined
    (U J : ℝ → ℕ → VectorMeasure (Pos 0 2) ℂ)
    (u v : ℕ → VectorMeasure (Pos 0 2) ℂ)
    (A B : ℕ → ℝ≥0∞) (hA : (∑' r, A r) ≠ ⊤) (hB : (∑' r, B r) ≠ ⊤)
    (hMass : ∀ᶠ L in atTop, ∀ r, (U L r).variation univ ≤ A r ∧
      (J L r).variation univ ≤ B r)
    (hU : ∀ r, Tendsto (fun L => (U L r).etvDist (u r)) atTop (𝓝 0))
    (hJ : ∀ r, Tendsto (fun L => (J L r).etvDist (v r)) atTop (𝓝 0)) :
    let μ (L : ℝ) (r : ℕ) := U L r + J L r
    let ν (r : ℕ) := u r + v r
    let C (r : ℕ) := A r + B r
    (∑' r, (ν r).variation univ) ≠ ⊤ ∧ (∑' r, (C r + C r)) ≠ ⊤ ∧
    (∀ᶠ L in atTop, (∑' r, (μ L r).variation univ) ≠ ⊤ ∧
      ∀ r, (μ L r).etvDist (ν r) ≤ C r + C r) ∧
    ∀ r, Tendsto (fun L => (μ L r).etvDist (ν r)) atTop (𝓝 0) := by
  intro μ ν C
  have hSum : (∑' r, C r) ≠ ⊤ := by
    change (∑' r, (A r + B r)) ≠ ⊤
    rw [ENNReal.tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨hA, hB⟩
  have hPlane (r : ℕ) : (ν r).variation univ ≤ C r := by
    exact ((VectorMeasure.variation_add_le (μ := u r) (ν := v r)) univ).trans
      (add_le_add
        (o4Variation_univ_le_of_tendsto atTop (fun L => U L r) (u r) (A r) (hU r)
          (hMass.mono fun _ h => (h r).1))
        (o4Variation_univ_le_of_tendsto atTop (fun L => J L r) (v r) (B r) (hJ r)
          (hMass.mono fun _ h => (h r).2)))
  refine ⟨ne_top_of_le_ne_top hSum (ENNReal.tsum_le_tsum hPlane), ?_, ?_, ?_⟩
  · rw [ENNReal.tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨hSum, hSum⟩
  · filter_upwards [hMass] with L hL
    have hMoving (r : ℕ) : (μ L r).variation univ ≤ C r :=
      ((VectorMeasure.variation_add_le (μ := U L r) (ν := J L r)) univ).trans
        (add_le_add (hL r).1 (hL r).2)
    refine ⟨ne_top_of_le_ne_top hSum (ENNReal.tsum_le_tsum hMoving), fun r => ?_⟩
    have h := VectorMeasure.etvDist_triangle (μ L r) 0 (ν r)
    rw [VectorMeasure.etvDist_zero_right, VectorMeasure.etvDist_zero_left] at h
    exact h.trans (add_le_add (hMoving r) (hPlane r))
  · intro r
    have hUpper : Tendsto (fun L => (U L r).etvDist (u r) + (J L r).etvDist (v r))
        atTop (𝓝 0) := by
      simpa only [zero_add] using (hU r).add (hJ r)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun _ => show (0 : ℝ≥0∞) ≤ _ from bot_le)
    exact Eventually.of_forall fun L => by
      change (U L r + J L r - (u r + v r)).variation univ ≤
        (U L r - u r).variation univ + (J L r - v r).variation univ
      rw [show U L r + J L r - (u r + v r) = (U L r - u r) + (J L r - v r) by abel]
      exact VectorMeasure.variation_add_le univ

/-- The anchored row preserves the signs when the two terminal graph
contributions are added at a fixed order. -/
theorem wardAnchoredOrder_add_readout
    (μ ν : VectorMeasure (Pos 0 2) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (v : Fin 0 ⊕ Fin 2 → ℝ × ℝ) :
    p8IndexedFourierChildReadout (μ + ν) v =
      p8IndexedFourierChildReadout μ v + p8IndexedFourierChildReadout ν v := by
  let F (x : Pos 0 2) := ∏ k, o4WardSamplingPhase (v k) (x k)
  have hF : Measurable F := by
    apply Finset.measurable_prod
    intro k _
    exact (o4WardSamplingPhase_continuous (v k)).measurable.comp (measurable_pi_apply k)
  have hBound : ∀ x, ‖F x‖ ≤ 1 := by
    intro x
    simp only [F, norm_prod, o4WardSamplingPhase_norm, Finset.prod_const_one, le_rfl]
  have hInt (σ : VectorMeasure (Pos 0 2) ℂ) [IsFiniteMeasure σ.variation] :
      σ.Integrable F :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (Eventually.of_forall hBound)
  exact VectorMeasure.integral_add_vectorMeasure (hInt μ) (hInt ν)

/-- Separate and joined signed graph orders give the same converging
anchored rows with one singleton identity at every transfer. -/
theorem selectedWardAnchoredRows_of_separateAndJoinedOrders
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (hs : s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val) :
    ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ g ∈ ball (0 : ℂ) δ, ∀ (w : ℤˣ) (j : ℕ)
      (U J : ℝ → ℕ → VectorMeasure (Pos 0 2) ℂ) (u v : ℕ → VectorMeasure (Pos 0 2) ℂ)
      (A B : ℕ → ℝ≥0∞), (∑' r, A r) ≠ ⊤ → (∑' r, B r) ≠ ⊤ →
      (∀ᶠ L in atTop, ∀ r, (U L r).variation univ ≤ A r ∧ (J L r).variation univ ≤ B r) →
      (∀ r, Tendsto (fun L => (U L r).etvDist (u r)) atTop (𝓝 0)) →
      (∀ r, Tendsto (fun L => (J L r).etvDist (v r)) atTop (𝓝 0)) →
      (∀ᶠ L in atTop, ∀ n : ℤ × ℤ,
        let p := packet7C3WardPeriodicMode (c/2*L) n
        let q : Fin 0 ⊕ Fin 2 → ℝ × ℝ := Sum.elim Fin.elim0 fun l => if l = 0 then -p else p
        let M := packet7C3WardAbsorbedMarks D g L w w (Pi.single (-n) 1) (Pi.single n 1) j
        let C := nativeReceivingCovariance D g L j
        let V := p8Exponent D g L j
        let divide := rescaleEven (m := irDim c L) (nativeDivisor D g j)⁻¹
        parityMap _ M.1 = M.1 ∧ parityMap _ M.2.1 = M.2.1 ∧ parityMap _ M.2.2 = M.2.2 ∧
        ∀ r, (p8IndexedFourierChildReadout (U L r) q = ((L : ℂ)^2)⁻¹ *
          p8Graph c L C r (n := r+1)
            (Fin.addCases (m := r) (n := 2) (fun _ => V)
              (fun k => if k = 0 then divide M.1 else divide M.2.1)) scalarPart) ∧
          p8IndexedFourierChildReadout (J L r) q = ((L : ℂ)^2)⁻¹ *
            p8Graph c L C r (Fin.lastCases (divide M.2.2) (fun _ : Fin r => V)) scalarPart) →
      ∃ hν : (∑' r, (u r + v r).variation univ) ≠ ⊤,
      let ν := referenceUV_sumCoefficients (fun r => u r + v r) hν
      ∃ m : ℝ → VectorMeasure (Pos 0 2) ℂ,
        (∀ L, IsFiniteMeasure (m L).variation) ∧
        Tendsto (fun L => (m L).etvDist ν) atTop (𝓝 0) ∧
        ∀ᶠ L : ℝ in atTop, ∀ n : ℤ × ℤ,
          let p := packet7C3WardPeriodicMode (c/2*L) n
          ((L : ℂ)^2)⁻¹ * packet7C3WardTestedShellScalar D g L w w
            (Pi.single (-n) 1) (Pi.single n 1) j =
            p8IndexedFourierChildReadout (m L) (Sum.elim Fin.elim0 fun l => if l = 0 then -p else p) := by
  obtain ⟨δ, hδ, hRows⟩ := selectedWardAnchoredRows_of_orderLimits support hsupport hPrinted P hs
  refine ⟨δ, hδ, ?_⟩
  intro i D c g hg w j U J u v A B hA hB hMass hU hJ hRead
  obtain ⟨hν, hC, hDom, hLim⟩ := wardAnchoredOrders_domination_of_separate_and_joined
    U J u v A B hA hB hMass hU hJ
  refine ⟨hν, hRows i g hg w j (fun L r => U L r + J L r) (fun r => u r + v r)
    hν (fun r => (A r + B r) + (A r + B r)) hC hDom hLim ?_⟩
  filter_upwards [hMass, hRead] with L hMassL hReadL
  intro n p q M C V divide
  obtain ⟨hLeft, hRight, hJoint, hOrder⟩ := hReadL n
  refine ⟨hLeft, hRight, hJoint, fun r => ?_⟩
  let : IsFiniteMeasure (U L r).variation :=
    ⟨(hMassL r).1.trans_lt (lt_top_iff_ne_top.mpr
      (ne_top_of_le_ne_top hA (ENNReal.le_tsum r)))⟩
  let : IsFiniteMeasure (J L r).variation :=
    ⟨(hMassL r).2.trans_lt (lt_top_iff_ne_top.mpr
      (ne_top_of_le_ne_top hB (ENNReal.le_tsum r)))⟩
  rw [wardAnchoredOrder_add_readout, (hOrder r).1, (hOrder r).2, ← mul_add]

/-- Separate-slot and joined anchored limits on the selected chart give
the tested shell limit for their signed sum. -/
theorem packet8_selectedShortLagShellLimit_of_separateAndJoinedOrders
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (hs : s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val) :
    ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ g ∈ ball (0 : ℂ) δ, ∀ (w : ℤˣ) (j : ℕ)
      (U J : ℝ → ℕ → VectorMeasure (Pos 0 2) ℂ) (u v : ℕ → VectorMeasure (Pos 0 2) ℂ)
      (A B : ℕ → ℝ≥0∞), (∑' r, A r) ≠ ⊤ → (∑' r, B r) ≠ ⊤ →
      (∀ᶠ L in atTop, ∀ r, (U L r).variation univ ≤ A r ∧ (J L r).variation univ ≤ B r) →
      (∀ r, Tendsto (fun L => (U L r).etvDist (u r)) atTop (𝓝 0)) →
      (∀ r, Tendsto (fun L => (J L r).etvDist (v r)) atTop (𝓝 0)) →
      (∀ᶠ L in atTop, ∀ n : ℤ × ℤ,
        let p := packet7C3WardPeriodicMode (c/2*L) n
        let q : Fin 0 ⊕ Fin 2 → ℝ × ℝ := Sum.elim Fin.elim0 fun l => if l = 0 then -p else p
        let M := packet7C3WardAbsorbedMarks D g L w w (Pi.single (-n) 1) (Pi.single n 1) j
        let C := nativeReceivingCovariance D g L j
        let V := p8Exponent D g L j
        let divide := rescaleEven (m := irDim c L) (nativeDivisor D g j)⁻¹
        parityMap _ M.1 = M.1 ∧ parityMap _ M.2.1 = M.2.1 ∧ parityMap _ M.2.2 = M.2.2 ∧
        ∀ r, (p8IndexedFourierChildReadout (U L r) q = ((L : ℂ)^2)⁻¹ *
          p8Graph c L C r (n := r+1)
            (Fin.addCases (m := r) (n := 2) (fun _ => V)
              (fun k => if k = 0 then divide M.1 else divide M.2.1)) scalarPart) ∧
          p8IndexedFourierChildReadout (J L r) q = ((L : ℂ)^2)⁻¹ *
            p8Graph c L C r (Fin.lastCases (divide M.2.2) (fun _ : Fin r => V)) scalarPart) →
      ∀ (φ : (ℝ × ℝ) → ℝ), Continuous φ → HasCompactSupport φ →
      ∀ (J₁ J₂ : (ℝ × ℝ) → ℂ), HasCompactSupport J₁ → HasCompactSupport J₂ →
        (∀ p, J₁ (-p) * J₂ p = (φ p : ℂ)) →
      ∃ hν : (∑' r, (u r + v r).variation univ) ≠ ⊤,
      let ν := referenceUV_sumCoefficients (fun r => u r + v r) hν
      letI := o4SumCoefficients_finiteVariation (fun r => u r + v r) hν
      let profile := packet8AnchoredWardShellProfile (c/2) ν
      Integrable (fun p => φ p • profile p) ∧
      Tendsto (fun L => packet7C3WardTestedShellScalar D g L w w
        (packet7C3WardPeriodizedFourier D L (J₁ ∘ (packet7C3Parameters D).chartInv))
        (packet7C3WardPeriodizedFourier D L (J₂ ∘ (packet7C3Parameters D).chartInv)) j)
        atTop (𝓝 (∫ p, φ p • profile p)) := by
  obtain ⟨d, hd, hRows⟩ := selectedWardAnchoredRows_of_separateAndJoinedOrders support hsupport hPrinted P hs
  obtain ⟨e, he, hShell⟩ := packet8_selectedShortLagShellLimit_of_singletonRead P
  refine ⟨min d e, lt_min hd he, ?_⟩
  intro i D c g hg w j U J u v A B hA hB hMass hU hJ hRead φ hφ hc J₁ J₂ hJ₁ hJ₂ hPair
  obtain ⟨hν, m, hm, hVariation, hSingleton⟩ :=
    hRows i g (ball_subset_ball (min_le_left d e) hg) w j U J u v A B hA hB hMass hU hJ hRead
  let ν := referenceUV_sumCoefficients (fun r => u r + v r) hν
  let : IsFiniteMeasure ν.variation := o4SumCoefficients_finiteVariation _ _
  exact ⟨hν, hShell i g (ball_subset_ball (min_le_right d e) hg) w j φ hφ hc J₁ J₂ hJ₁ hJ₂ hPair
    m ν hVariation (hSingleton.mono fun L h n _ => h n)⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
