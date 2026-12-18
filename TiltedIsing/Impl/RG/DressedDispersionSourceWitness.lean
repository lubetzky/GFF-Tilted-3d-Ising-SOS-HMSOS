-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFastCovariance
public import TiltedIsing.Impl.RG.DressedDispersionChartBounds
public import TiltedIsing.Impl.RG.DressedDispersionFamilyChartBounds

/-!
# Source data, chart control and admissible witnesses for the moving dressed dispersions

The bare source data of `lem:dressed-dispersion-family` (§5.4.3 [`sec:physical-matching`]),
its two-zero chart control, the physical setup at a chart parameter, and the record
`DressedSourceWitness` of admissible quantitative constants. The moving families carry a witness,
so their smallness conditions on `s₀, b⋆` are intrinsic.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped Topology
open scoped ContDiff

/-! ### Source data for the moving family -/

/-- The bare source data for the moving dressed family.  Its fields are hypotheses on the bare
dispersion and radial cutoff, not continuity or envelope conclusions for the dressed
covariances.  The Gevrey, periodicity, two-zero, separation, and off-zero clauses transcribe
§5.4.1 [`sec:infrared-scales`]; the cutoff clauses transcribe §5.4.1 [`sec:infrared-scales`]; the chart
parameter is chosen in §5.4.3 [`sec:physical-matching`]. -/
structure DressedDispersionSourceData where
  /-- The paired simple zeros and their separation are the bare chart hypotheses
  (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
  chart : DressedDispersionFamilyChartData
  /-- Periodicity of the bare symbol in momentum coordinates (§5.4.1 [`sec:infrared-scales`]). -/
  bareMomentumPeriodicity : IsMomentumPeriodic
    (fun k : ℝ × ℝ => chart.D.μ (physicalPlaneToComplex k))
  /-- Reality of the bare dispersion, `D(-k)=conj D(k)` (§5.4.1 [`sec:infrared-scales`]). The paired point
  carrier already states `p⁻=-p⁺` in `DressedDispersionFamilyChartData.minus_eq_neg_plus`. -/
  bareMomentumConjugation : ∀ k : ℝ × ℝ,
    chart.D.μ (physicalPlaneToComplex (-k)) =
      star (chart.D.μ (physicalPlaneToComplex k))
  /-- The uniform Gevrey-two bounds for the bare dispersion (§5.4.1 [`sec:infrared-scales`]). -/
  bareMomentumGevreyTwo : IsGevreyTwo
    (fun k : ℝ × ℝ => chart.D.μ (physicalPlaneToComplex k))
  /-- The assertion that the bare torus symbol has exactly the two listed zeros
  (§5.4.1 [`sec:infrared-scales`]). -/
  bareMomentumZeros : ∀ k : ℝ × ℝ,
    chart.D.μ (physicalPlaneToComplex k) = 0 ↔
      (∃ m n : ℤ,
        k = Complex.equivRealProd (chart.p 0) +
          (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) ∨
      (∃ m n : ℤ,
        k = Complex.equivRealProd (chart.p 1) +
          (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)))
  /-- The bare symbol is bounded below away from its two torus zeros. For every positive
  neighborhood radius there is a positive lower bound outside both neighborhoods
  (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
  bareMomentumOffZeroLowerBound : ∀ ρ : ℝ, 0 < ρ →
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℝ × ℝ,
      ρ ≤ momentumTorusDistance k (Complex.equivRealProd (chart.p 0)) →
      ρ ≤ momentumTorusDistance k (Complex.equivRealProd (chart.p 1)) →
      c ≤ ‖chart.D.μ (physicalPlaneToComplex k)‖
  /-- The uniform Gevrey-two regularity of the radial cutoff (§5.4.1 [`sec:infrared-scales`]). -/
  cutoffGevreyTwo : IsGevreyTwo chart.chi
  /-- Evenness of the source radial cutoff (§5.4.1 [`sec:infrared-scales`]). -/
  cutoffEven : ∀ q, chart.chi (-q) = chart.chi q
  /-- Radial monotonicity of the source cutoff (§5.4.1 [`sec:infrared-scales`]). -/
  cutoffAntitone : ∀ q r, momentumNorm q ≤ momentumNorm r → chart.chi r ≤ chart.chi q

/-- Quantitative moving-chart bounds derived from the two-zero chart theorem. They are outputs
of the bare-data carrier and do not add source hypotheses (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
structure DressedSourceChartControl (F : DressedDispersionSourceData) where
  matrixBound : ℝ
  scaleBound : ℝ
  fixedChartRadius : ℝ
  matrixBound_pos : 0 < matrixBound
  scaleBound_pos : 0 < scaleBound
  fixedChartsDisjoint : Disjoint
    (dressedDispersionFamilyFixedTorusChart F.chart 0 fixedChartRadius)
    (dressedDispersionFamilyFixedTorusChart F.chart 1 fixedChartRadius)
  chartValid : ∀ s₀ : ℝ, ∀ hs₀ : 0 < s₀, s₀ ≤ scaleBound →
    ∀ bStar : ℝ, 0 < bStar → bStar ≤ scaleBound →
      ∀ y : PhysicalChartParameter,
        physicalChartParameterNorm y ≤ bStar * s₀ →
          y ∈ physicalParameterChartDomain F.chart.D (F.chart.p 0)
            (F.chart.simpleZero 0) ⟨s₀, hs₀⟩
  plusSupport : ∀ s₀ : ℝ, ∀ hs₀ : 0 < s₀, s₀ ≤ scaleBound →
    ∀ bStar : ℝ, 0 < bStar → bStar ≤ scaleBound →
      ∀ y : PhysicalChartParameter,
        physicalChartParameterNorm y ≤ bStar * s₀ →
          ∀ q : ℝ × ℝ,
            dressedDispersionFamilyAdaptedCutoff F.chart ⟨s₀, hs₀⟩ y q ≠ 0 →
              momentumNorm q ≤ matrixBound * s₀
  minusSupport : ∀ s₀ : ℝ, ∀ hs₀ : 0 < s₀, s₀ ≤ scaleBound →
    ∀ bStar : ℝ, 0 < bStar → bStar ≤ scaleBound →
      ∀ y : PhysicalChartParameter,
        physicalChartParameterNorm y ≤ bStar * s₀ →
          ∀ q : ℝ × ℝ,
            dressedDispersionFamilyMinusAdaptedCutoff F.chart ⟨s₀, hs₀⟩ y q ≠ 0 →
              momentumNorm q ≤ matrixBound * s₀
  coordinateEntriesBound : ∀ s₀ : ℝ, ∀ hs₀ : 0 < s₀, s₀ ≤ scaleBound →
    ∀ bStar : ℝ, 0 < bStar → bStar ≤ scaleBound →
      ∀ y : PhysicalChartParameter,
        physicalChartParameterNorm y ≤ bStar * s₀ →
          ∀ i j : Fin 2,
            |dressedDispersionFamilyCoordinateMatrix F.chart ⟨s₀, hs₀⟩ y i j| ≤ matrixBound
  inverseEntriesBound : ∀ s₀ : ℝ, ∀ hs₀ : 0 < s₀, s₀ ≤ scaleBound →
    ∀ bStar : ℝ, 0 < bStar → bStar ≤ scaleBound →
      ∀ y : PhysicalChartParameter,
        physicalChartParameterNorm y ≤ bStar * s₀ →
          ∀ i j : Fin 2,
            |dressedChartInverseMatrix
              (dressedDispersionFamilyChartCoefficient F.chart ⟨s₀, hs₀⟩ y) i j| ≤ matrixBound
  inverseLeftIdentity : ∀ s₀ : ℝ, ∀ hs₀ : 0 < s₀, s₀ ≤ scaleBound →
    ∀ bStar : ℝ, 0 < bStar → bStar ≤ scaleBound →
      ∀ y : PhysicalChartParameter,
        physicalChartParameterNorm y ≤ bStar * s₀ →
          dressedChartInverseMatrix
              (dressedDispersionFamilyChartCoefficient F.chart ⟨s₀, hs₀⟩ y) *
            dressedDispersionFamilyCoordinateMatrix F.chart ⟨s₀, hs₀⟩ y = 1
  plusSupportInFixedChart : ∀ s₀ : ℝ, ∀ hs₀ : 0 < s₀, s₀ ≤ scaleBound →
    ∀ bStar : ℝ, 0 < bStar → bStar ≤ scaleBound →
      ∀ y : PhysicalChartParameter,
        physicalChartParameterNorm y ≤ bStar * s₀ →
          ∀ q : ℝ × ℝ,
            dressedDispersionFamilyAdaptedCutoff F.chart ⟨s₀, hs₀⟩ y q ≠ 0 →
              Complex.equivRealProd
                (dressedDispersionFamilyChartPoint F.chart ⟨s₀, hs₀⟩ y) + q ∈
                dressedDispersionFamilyFixedTorusChart F.chart 0 fixedChartRadius
  minusSupportInFixedChart : ∀ s₀ : ℝ, ∀ hs₀ : 0 < s₀, s₀ ≤ scaleBound →
    ∀ bStar : ℝ, 0 < bStar → bStar ≤ scaleBound →
      ∀ y : PhysicalChartParameter,
        physicalChartParameterNorm y ≤ bStar * s₀ →
          ∀ q : ℝ × ℝ,
            dressedDispersionFamilyMinusAdaptedCutoff F.chart ⟨s₀, hs₀⟩ y q ≠ 0 →
              Complex.equivRealProd
                (-dressedDispersionFamilyChartPoint F.chart ⟨s₀, hs₀⟩ y) + q ∈
                dressedDispersionFamilyFixedTorusChart F.chart 1 fixedChartRadius

/-- The source chart theorem supplies a uniform cutoff-support radius and chart domain for all
parameters. -/
theorem dressedSourceChartControl_exists (F : DressedDispersionSourceData) :
    ∃ B : DressedSourceChartControl F, True := by
  obtain ⟨C, K, ρ, rInner, ε, hC, hK, hρ, hrInner, hε, hDisjoint, hBounds⟩ :=
    dressedDispersionFamily_chartBounds F.chart
  refine ⟨{ matrixBound := K
            scaleBound := ε
            fixedChartRadius := ρ
            matrixBound_pos := hK
            scaleBound_pos := hε
            fixedChartsDisjoint := hDisjoint
            chartValid := ?_
            plusSupport := ?_
            minusSupport := ?_
            coordinateEntriesBound := ?_
            inverseEntriesBound := ?_
            inverseLeftIdentity := ?_
            plusSupportInFixedChart := ?_
            minusSupportInFixedChart := ?_ }, trivial⟩
  · intro s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy
    exact (hBounds s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy).1
  · intro s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy q hq
    obtain ⟨_, _, _, _, _, _, _, hplus, _, _, _, _⟩ :=
      hBounds s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy
    exact hplus q hq
  · intro s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy q hq
    obtain ⟨_, _, _, _, _, _, _, _, hminus, _, _, _⟩ :=
      hBounds s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy
    exact hminus q hq
  · intro s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy i j
    obtain ⟨_, _, _, _, _, _, hentries, _, _, _, _, _⟩ :=
      hBounds s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy
    exact (hentries i j).1
  · intro s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy i j
    obtain ⟨_, _, _, _, _, _, hentries, _, _, _, _, _⟩ :=
      hBounds s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy
    exact (hentries i j).2
  · intro s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy
    obtain ⟨_, _, _, _, hleft, _, _, _, _, _, _, _⟩ :=
      hBounds s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy
    exact hleft
  · intro s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy q hq
    obtain ⟨_, _, _, _, _, _, _, _, _, hplusChart, _, _⟩ :=
      hBounds s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy
    exact hplusChart q hq
  · intro s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy q hq
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hminusChart, _⟩ :=
      hBounds s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy
    exact hminusChart q hq

/-- One chart control selected from the source chart theorem. It is used only to build the
default witness `DressedDispersionSourceData.defaultWitness`; the moving families read their chart
control from their own witness. -/
noncomputable def dressedSourceDefaultChartControl (F : DressedDispersionSourceData) :
    DressedSourceChartControl F :=
  Classical.choose (dressedSourceChartControl_exists F)

/-- The parameter ball used by the physical chart, with the Euclidean norm and the source
radius `b⋆s₀` (§5.4.3 [`sec:physical-matching`]). -/
abbrev DressedSourceParameter (s₀ bStar : ℝ) :=
  {y : PhysicalChartParameter // physicalChartParameterNorm y ≤ bStar * s₀}

/-- Construct the physical dispersion setup at a chart parameter from the bare source data.
The only varying field is the six-dimensional parameter `y`; the bare dispersion, period
structure, radial cutoff, and simple plus zero remain fixed (§5.4.3 [`sec:physical-matching`]). -/
noncomputable def dressedSourceSetupAt (F : DressedDispersionSourceData)
    (s₀ : {x : ℝ // 0 < x}) (y : PhysicalChartParameter)
    (hy : y ∈ physicalParameterChartDomain F.chart.D (F.chart.p 0)
      (F.chart.simpleZero 0) s₀) : PhysicalDispersionSetup :=
  { D := F.chart.D
    p0 := F.chart.p 0
    hp0 := F.chart.simpleZero 0
    s0 := s₀
    y := y
    yInChart := hy
    chi := F.chart.chi
    chiGevreyTwo := F.cutoffGevreyTwo
    chiEven := F.cutoffEven
    chiRadial := F.chart.chi_radial
    chi_one := F.chart.chi_one
    chi_zero := F.chart.chi_zero
    mu := fun k => F.chart.D.μ (physicalPlaneToComplex k)
    mu_eq := fun _ => rfl
    mu_periodic := F.bareMomentumPeriodicity }

/-- The physical setup inherits the bare reality symmetry from the source family data
(§5.4.1 [`sec:infrared-scales`]). -/
theorem dressedSourceSetupAt_mu_conjugation (F : DressedDispersionSourceData)
    (s₀ : {x : ℝ // 0 < x}) (y : PhysicalChartParameter)
    (hy : y ∈ physicalParameterChartDomain F.chart.D (F.chart.p 0)
      (F.chart.simpleZero 0) s₀) (k : ℝ × ℝ) :
    (dressedSourceSetupAt F s₀ y hy).mu (-k) =
      star ((dressedSourceSetupAt F s₀ y hy).mu k) := by
  simpa [dressedSourceSetupAt, physicalPlaneToComplex] using
    F.bareMomentumConjugation k

/-- The two-zero chart bound supplies chart membership uniformly on sufficiently small
`s₀,b⋆` balls.  This is a constructor theorem, not an assumed field of the source family
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem dressedSourceSetupAt_chartValid (F : DressedDispersionSourceData) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ s₀ : ℝ, ∀ hs₀ : 0 < s₀, s₀ ≤ ε →
        ∀ bStar : ℝ, 0 < bStar → bStar ≤ ε →
          ∀ y : PhysicalChartParameter,
            physicalChartParameterNorm y ≤ bStar * s₀ →
              y ∈ physicalParameterChartDomain F.chart.D (F.chart.p 0)
                (F.chart.simpleZero 0) ⟨s₀, hs₀⟩ := by
  let B := dressedSourceDefaultChartControl F
  refine ⟨B.scaleBound, B.scaleBound_pos, ?_⟩
  intro s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy
  exact B.chartValid s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy

/-- Although the chart carrier only records smoothness of its chosen inverse at zero, the
inverse-function construction and uniqueness clause show that this chosen branch agrees with
the smooth local inverse on some neighborhood of zero. This is the branch-regularity fact
needed to vary the physical chart parameter (§5.4.3 [`sec:physical-matching`]). -/
theorem physicalParameterLocalInverseData_continuousOn_nearZero
    (D : BareDispersion) (p₀ : ℂ) (hp₀ : IsSimpleDispersionZero D p₀) :
    ∃ δ : ℝ, 0 < δ ∧
      ContinuousOn (physicalParameterLocalInverseData D p₀ hp₀).π
        (Metric.ball (0 : ℂ) δ) := by
  let I := physicalParameterLocalInverseData D p₀ hp₀
  rcases hp₀.differential with ⟨A, hA⟩
  have hTop : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  let hD : ContDiffAt ℝ ∞ D.μ p₀ := D.smooth.contDiffAt
  let hStrict := hD.hasStrictFDerivAt' hA hTop
  let e : OpenPartialHomeomorph ℂ ℂ := hStrict.toOpenPartialHomeomorph D.μ
  have hpSource : p₀ ∈ e.source := hStrict.mem_toOpenPartialHomeomorph_source
  have hzeroTarget : (0 : ℂ) ∈ e.target := by
    have hmap : D.μ p₀ ∈ e.target := e.map_source hpSource
    simpa [e, hp₀.value_eq_zero] using hmap
  have hsymmZero : e.symm 0 = p₀ := by
    have hleft := e.left_inv hpSource
    simpa [e, hp₀.value_eq_zero] using hleft
  have hpi0 : ContinuousAt I.π 0 := I.smoothAtZero.continuousAt
  have hsymm0 : ContinuousAt e.symm 0 := e.continuousAt_symm hzeroTarget
  let S : Set ℂ := (I.V ∩ e.target) ∩
    ({w | I.π w ∈ I.U} ∩ {w | e.symm w ∈ I.U})
  have hS : S ∈ 𝓝 (0 : ℂ) := by
    dsimp [S]
    filter_upwards [I.V_open.mem_nhds I.zero_mem,
      e.open_target.mem_nhds hzeroTarget,
      hpi0.eventually (I.U_open.mem_nhds (I.π_zero.symm ▸ I.p₀_mem)),
      hsymm0.eventually (I.U_open.mem_nhds (hsymmZero.symm ▸ I.p₀_mem))] with w hwV hwe hwpi hwsymm
    exact ⟨⟨hwV, hwe⟩, ⟨hwpi, hwsymm⟩⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hS
  have hbranch : ∀ w ∈ Metric.ball (0 : ℂ) δ, I.π w = e.symm w := by
    intro w hw
    have hwS : w ∈ S := hball hw
    change (w ∈ I.V ∧ w ∈ e.target) ∧
      (I.π w ∈ I.U ∧ e.symm w ∈ I.U) at hwS
    rcases hwS with ⟨⟨hwV, hwTarget⟩, ⟨_, hwsymm⟩⟩
    have hrightE : D.μ (e.symm w) = w := by
      simpa [e] using e.right_inv hwTarget
    exact (I.uniquePreimage w hwV (e.symm w) hwsymm hrightE).symm
  refine ⟨δ, hδ, ?_⟩
  have heCont : ContinuousOn e.symm (Metric.ball (0 : ℂ) δ) :=
    e.continuousOn_symm.mono (fun w hw => (hball hw).1.2)
  change ContinuousOn I.π (Metric.ball (0 : ℂ) δ)
  apply heCont.congr
  intro w hw
  exact hbranch w hw

/-- A selected radius on which the source inverse branch agrees with a continuous local
inverse. -/
noncomputable def physicalParameterInverseBranchRadius
    (D : BareDispersion) (p₀ : ℂ) (hp₀ : IsSimpleDispersionZero D p₀) : ℝ :=
  Classical.choose (physicalParameterLocalInverseData_continuousOn_nearZero D p₀ hp₀)

/-- Positivity and branch continuity for the selected inverse radius. -/
theorem physicalParameterInverseBranchRadius_spec
    (D : BareDispersion) (p₀ : ℂ) (hp₀ : IsSimpleDispersionZero D p₀) :
    0 < physicalParameterInverseBranchRadius D p₀ hp₀ ∧
      ContinuousOn (physicalParameterLocalInverseData D p₀ hp₀).π
        (Metric.ball (0 : ℂ) (physicalParameterInverseBranchRadius D p₀ hp₀)) := by
  simpa [physicalParameterInverseBranchRadius] using
    Classical.choose_spec (physicalParameterLocalInverseData_continuousOn_nearZero D p₀ hp₀)

/-! ### Quantitative witnesses for the bare source data 

The source fixes `s₀, b⋆` "sufficiently small" (Lemma 5.26 [`lem:dressed-dispersion-family`]) in terms of
finitely many quantitative properties of the bare data: the two-zero chart bounds (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]),
the inverse branch on a ball, the movement estimate of the chart point, the torus separation of
the two bare zeros, and the bare Gevrey constants (§5.4.1 [`sec:infrared-scales`]). A `DressedSourceWitness` records
one admissible choice of these constants. The moving families carry their witness, so the
smallness of `s₀, b⋆` is the intrinsic statement "for some witness", and never a comparison with
a constant selected by `Classical.choose`. -/

/-- Quantitative movement control for the inverse-chart point, extracted from the proved chart
estimate (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
structure DressedSourcePointEstimate (F : DressedDispersionSourceData) where
  pointBound : ℝ
  scaleBound : ℝ
  pointBound_pos : 0 < pointBound
  scaleBound_pos : 0 < scaleBound
  point_spec : ∀ s₀ : ℝ, ∀ hs₀ : 0 < s₀, s₀ ≤ 1 →
    ∀ bStar : ℝ, 0 < bStar → bStar * s₀ ^ 2 < scaleBound →
      ∀ y : PhysicalChartParameter,
        physicalChartParameterNorm y ≤ bStar * s₀ →
          ‖dressedDispersionFamilyChartPoint F.chart ⟨s₀, hs₀⟩ y - F.chart.p 0‖ ≤
            pointBound * s₀ * physicalChartParameterNorm y

/-- The chart estimate supplies one point movement constant and threshold from the bare chart
data alone. -/
theorem dressedSourcePointEstimate_exists (F : DressedDispersionSourceData) :
    ∃ G : DressedSourcePointEstimate F, True := by
  obtain ⟨C, η, hC, hη, hbound⟩ := dressedDispersionFamily_chartEstimate_twoZero F.chart
  refine ⟨{ pointBound := C
            scaleBound := η
            pointBound_pos := hC
            scaleBound_pos := hη
            point_spec := ?_ }, trivial⟩
  intro s₀ hs₀ hs₀le bStar hbStar hsmall y hy
  exact (hbound s₀ hs₀ bStar hs₀le hbStar hsmall y hy).2.1

/-- **Admissible constants for the bare source data.** Every field is a quantitative property of
the bare data alone; any record satisfying them may be used (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
structure DressedSourceWitness (F : DressedDispersionSourceData) where
  /-- Two-zero chart bounds (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
  chart : DressedSourceChartControl F
  /-- A radius on which the inverse branch is continuous (§5.4.3 [`sec:physical-matching`]). -/
  branchRadius : ℝ
  branchRadius_pos : 0 < branchRadius
  branch_continuousOn : ContinuousOn
    (physicalParameterLocalInverseData F.chart.D (F.chart.p 0) (F.chart.simpleZero 0)).π
    (Metric.ball (0 : ℂ) branchRadius)
  /-- Movement of the chart point (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
  point : DressedSourcePointEstimate F
  /-- A lower bound for the torus separation of the two bare zeros (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
  separation : ℝ
  separation_pos : 0 < separation
  separation_le : ∀ m n : ℤ,
    separation ≤ momentumNorm (Complex.equivRealProd (F.chart.p 0 - F.chart.p 1) -
      (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)))
  /-- Gevrey-two constants of the bare symbol (§5.4.1 [`sec:infrared-scales`]). -/
  gevreyAmplitude : ℝ
  gevreyRadius : ℝ
  gevreyAmplitude_pos : 0 < gevreyAmplitude
  gevreyRadius_pos : 0 < gevreyRadius
  gevrey_bound : ∀ n q,
    ‖iteratedFDeriv ℝ n (fun k : ℝ × ℝ => F.chart.D.μ (physicalPlaneToComplex k)) q‖ ≤
      gevreyAmplitude * gevreyRadius ^ n * (Nat.factorial n : ℝ) ^ 2

/-- **Bare source data with a chosen admissible witness.** The moving families are built over
this type; the witness is data, so every derived scale is a function of the witness. -/
structure DressedSourceWitnessedData extends DressedDispersionSourceData where
  witness : DressedSourceWitness toDressedDispersionSourceData

/-- Forget the witness. -/
instance : Coe DressedSourceWitnessedData DressedDispersionSourceData :=
  ⟨DressedSourceWitnessedData.toDressedDispersionSourceData⟩

/-- One witness for every source datum, assembled from the existence theorems. It serves the
fixed-weight instances; uniform statements quantify over witnesses instead. -/
noncomputable def DressedDispersionSourceData.defaultWitness (F : DressedDispersionSourceData) :
    DressedSourceWitness F where
  chart := dressedSourceDefaultChartControl F
  branchRadius := physicalParameterInverseBranchRadius F.chart.D (F.chart.p 0)
    (F.chart.simpleZero 0)
  branchRadius_pos := (physicalParameterInverseBranchRadius_spec F.chart.D (F.chart.p 0)
    (F.chart.simpleZero 0)).1
  branch_continuousOn := (physicalParameterInverseBranchRadius_spec F.chart.D (F.chart.p 0)
    (F.chart.simpleZero 0)).2
  point := Classical.choose (dressedSourcePointEstimate_exists F)
  separation := Classical.choose F.chart.separation
  separation_pos := (Classical.choose_spec F.chart.separation).1
  separation_le := (Classical.choose_spec F.chart.separation).2
  gevreyAmplitude := Classical.choose F.bareMomentumGevreyTwo.2
  gevreyRadius := Classical.choose (Classical.choose_spec F.bareMomentumGevreyTwo.2)
  gevreyAmplitude_pos :=
    (Classical.choose_spec (Classical.choose_spec F.bareMomentumGevreyTwo.2)).1
  gevreyRadius_pos :=
    (Classical.choose_spec (Classical.choose_spec F.bareMomentumGevreyTwo.2)).2.1
  gevrey_bound :=
    (Classical.choose_spec (Classical.choose_spec F.bareMomentumGevreyTwo.2)).2.2

/-- The source datum with its default witness. -/
noncomputable def DressedDispersionSourceData.withDefaultWitness
    (F : DressedDispersionSourceData) : DressedSourceWitnessedData :=
  { toDressedDispersionSourceData := F, witness := F.defaultWitness }

@[simp] theorem DressedDispersionSourceData.withDefaultWitness_toData
    (F : DressedDispersionSourceData) :
    F.withDefaultWitness.toDressedDispersionSourceData = F := rfl

/-- The chart control of the witness. -/
noncomputable def dressedSourceChartControl (F : DressedSourceWitnessedData) :
    DressedSourceChartControl F.toDressedDispersionSourceData :=
  F.witness.chart

/-- The inverse-branch radius of the witness. -/
noncomputable def dressedSourceBranchRadius (F : DressedSourceWitnessedData) : ℝ :=
  F.witness.branchRadius

theorem dressedSourceBranchRadius_spec (F : DressedSourceWitnessedData) :
    0 < dressedSourceBranchRadius F ∧
      ContinuousOn (physicalParameterLocalInverseData F.chart.D (F.chart.p 0)
        (F.chart.simpleZero 0)).π (Metric.ball (0 : ℂ) (dressedSourceBranchRadius F)) :=
  ⟨F.witness.branchRadius_pos, F.witness.branch_continuousOn⟩

/-- The scale threshold of the source two-zero chart bounds, read from the witness. -/
noncomputable def dressedSourceChartEpsilon (F : DressedSourceWitnessedData) : ℝ :=
  (dressedSourceChartControl F).scaleBound

/-- Positivity and the chart-validity property of the chosen small-scale threshold. -/
theorem dressedSourceChartEpsilon_spec (F : DressedSourceWitnessedData) :
    0 < dressedSourceChartEpsilon F ∧
      ∀ s₀ : ℝ, ∀ hs₀ : 0 < s₀, s₀ ≤ dressedSourceChartEpsilon F →
        ∀ bStar : ℝ, 0 < bStar → bStar ≤ dressedSourceChartEpsilon F →
          ∀ y : PhysicalChartParameter,
            physicalChartParameterNorm y ≤ bStar * s₀ →
              y ∈ physicalParameterChartDomain F.chart.D (F.chart.p 0)
                (F.chart.simpleZero 0) ⟨s₀, hs₀⟩ := by
  constructor
  · exact (dressedSourceChartControl F).scaleBound_pos
  · intro s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy
    exact (dressedSourceChartControl F).chartValid s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy

/-- A common small-scale choice that keeps all parameter arguments inside the continuous
inverse branch as well as inside the source two-zero chart. -/
noncomputable def dressedSourceContinuityEpsilon (F : DressedSourceWitnessedData) : ℝ :=
  min (min (dressedSourceChartEpsilon F)
      (Real.pi / ((dressedSourceChartControl F).matrixBound + 1)))
    (dressedSourceBranchRadius F / (dressedSourceBranchRadius F + 1))

/-- The shrunken source threshold is positive, remains in the chart range, and its cube lies
strictly inside the inverse branch radius. -/
theorem dressedSourceContinuityEpsilon_spec (F : DressedSourceWitnessedData) :
    0 < dressedSourceContinuityEpsilon F ∧
      dressedSourceContinuityEpsilon F ≤ dressedSourceChartEpsilon F ∧
      dressedSourceContinuityEpsilon F ≤ 1 ∧
      dressedSourceContinuityEpsilon F < dressedSourceBranchRadius F := by
  let δ := dressedSourceBranchRadius F
  let K := (dressedSourceChartControl F).matrixBound
  have hδ := dressedSourceBranchRadius_spec F
  have hraw := dressedSourceChartEpsilon_spec F
  have hδpos : 0 < δ := hδ.1
  have hsupportpos : 0 < Real.pi / (K + 1) :=
    div_pos Real.pi_pos (by have hk := (dressedSourceChartControl F).matrixBound_pos; linarith)
  have hfracpos : 0 < δ / (δ + 1) := by positivity
  have hfracle : δ / (δ + 1) ≤ 1 := by
    apply (div_le_one₀ (by positivity : 0 < δ + 1)).2
    linarith
  have hfraclt : δ / (δ + 1) < δ := by
    rw [div_lt_iff₀ (by positivity : 0 < δ + 1)]
    nlinarith [sq_pos_of_pos hδpos]
  have hleftpos : 0 < min (dressedSourceChartEpsilon F) (Real.pi / (K + 1)) :=
    lt_min hraw.1 hsupportpos
  have hepspos : 0 < min (min (dressedSourceChartEpsilon F) (Real.pi / (K + 1)))
      (δ / (δ + 1)) := lt_min hleftpos hfracpos
  have hepsOne : min (min (dressedSourceChartEpsilon F) (Real.pi / (K + 1)))
      (δ / (δ + 1)) ≤ 1 := (min_le_right _ _).trans hfracle
  have hepsDelta : min (min (dressedSourceChartEpsilon F) (Real.pi / (K + 1)))
      (δ / (δ + 1)) < δ := (min_le_right _ _).trans_lt hfraclt
  change 0 < min (min (dressedSourceChartEpsilon F) (Real.pi / (K + 1)))
      (δ / (δ + 1)) ∧
    min (min (dressedSourceChartEpsilon F) (Real.pi / (K + 1))) (δ / (δ + 1)) ≤
      dressedSourceChartEpsilon F ∧
    min (min (dressedSourceChartEpsilon F) (Real.pi / (K + 1)))
      (δ / (δ + 1)) ≤ 1 ∧
    min (min (dressedSourceChartEpsilon F) (Real.pi / (K + 1)))
      (δ / (δ + 1)) < δ
  exact ⟨hepspos, (min_le_left _ _).trans (min_le_left _ _), hepsOne, hepsDelta⟩

/-- The selected scale also keeps every supported local cutoff inside the open centered torus
chart, which removes the endpoint ambiguity of centered representatives. -/
theorem dressedSourceContinuityEpsilon_support_scale (F : DressedSourceWitnessedData) :
    dressedSourceContinuityEpsilon F ≤
      Real.pi / ((dressedSourceChartControl F).matrixBound + 1) := by
  unfold dressedSourceContinuityEpsilon
  exact (min_le_left _ _).trans (min_le_right _ _)


end TiltedIsing.Impl.RG
