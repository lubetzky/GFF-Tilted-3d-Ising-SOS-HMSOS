-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeMember
public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawCumulants
public import TiltedIsing.Impl.RG.CoefficientRgPrescribedSectorSourceComparison
public import TiltedIsing.Impl.RG.CoefficientRgSectorFiniteSizeStatements
import all TiltedIsing.Impl.Transfer.HmsosCanonicalLawCofinal
import all TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
import TiltedIsing.Impl.RG.CoefficientRgSectorCanonicalResponse
import TiltedIsing.Impl.RG.CoefficientRgSectorMovingCylinder
import TiltedIsing.Impl.RG.CoefficientRgCanonicalEqualDensity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # The source germ on the common law -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge MeasureTheory Set Topology Transfer Weak51

private theorem packetFive_planeSourceMgf_eq_of_cylinderMasses
    (μ ν : Measure Dimers.PlaneHoneycombMatching) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (S : Finset HexVertex) (η : S → Fin 3),
      μ.real {M | ∀ v : S, M.val v.val = η v} = ν.real {M | ∀ v : S, M.val v.val = η v})
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :
    hmsosPlaneSourceMgf μ E A = hmsosPlaneSourceMgf ν E A := by
  classical
  simp only [hmsosPlaneSourceMgf_apply]
  apply Finset.sum_congr rfl
  intro B _
  let S := E.image (fun e => blackVertex e.1)
  let p (e : E) : S := ⟨blackVertex e.val.1, Finset.mem_image_of_mem _ e.property⟩
  let atom (η : S → Fin 3) : Set Dimers.PlaneHoneycombMatching := {M | ∀ v : S, M.val v.val = η v}
  let observed (η : S → Fin 3) : Finset E := Finset.univ.filter fun e => η (p e) = e.val.2
  let indices := Finset.univ.filter fun η => observed η = B
  have hUnion : hmsosSourceAtom E B = ⋃ η ∈ indices, atom η := by
    ext M
    simp only [Set.mem_iUnion, indices, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hM
      exact ⟨fun v => M.val v.val, hM, fun _ => rfl⟩
    · rintro ⟨η, hη, hM⟩
      change ∀ v : S, M.val v.val = η v at hM
      have heq : (fun v : S => M.val v.val) = η := funext hM
      change observed (fun v : S => M.val v.val) = B
      rw [heq]
      exact hη
  have hm (η : S → Fin 3) : MeasurableSet (atom η) :=
    (orientationCylinder_isClopen S η).2.measurableSet
  have hd : Set.PairwiseDisjoint (indices : Set (S → Fin 3)) atom := by
    intro η _ γ _ hn
    apply Set.disjoint_left.mpr
    intro M hη hγ
    exact hn (funext fun v => (hη v).symm.trans (hγ v))
  have hmass : μ.real (hmsosSourceAtom E B) = ν.real (hmsosSourceAtom E B) := by
    simp only [hUnion, measureReal_biUnion_finset (μ := μ) hd (fun η _ => hm η),
      measureReal_biUnion_finset (μ := ν) hd (fun η _ => hm η)]
    exact Finset.sum_congr rfl (fun η _ => h S η)
  rw [hmass]

/-- The zero-source division and positive-source T3 estimate identify the
germ at the cofinal canonical law for this same weight. The proof
passes through finite cylinders, so the input canonical limit can use
any of its cofinal sequences. -/
theorem physicalPacketFive_logMgf_of_source_and_canonicalLimit
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    (w : LiquidHoneycombWeights) (ν : StationaryErgodicLozengeLaw)
    (hcanon : CoefficientRgCanonicalInfiniteVolumeLaw F hb hξ w ν)
    (D : FourierTorus → ℂ) (Δ : ℂ)
    (S : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSourceFunctional E)
    (R C : Finset CoefficientRgEdge → ℝ) (N : Finset CoefficientRgEdge → ℕ) (H : ℝ)
    (hR : ∀ E, 0 < R E) (hshape : ∀ T ∈ F.tori, rgTorusShapeNorm T ≤ H)
    {c : ℝ} (hc : 0 < c)
    (hden : ∀ (T : RGTorusShape) (hT : T ∈ F.tori), N ∅ ≤ (T.scale : ℕ) →
      c * hmsosCanonicalSourceNormalization T D Δ ≤ ∑' M : RGTorusPerfectEdgeMatching T,
        interactingWitnessCanonicalWeight (F.torusCoefficient β ξ T hT) w M)
    (hs : PhysicalT3SourceAt hb hξ w D Δ (fun E => (S E).limit) R C N H) :
    ∀ E, Complex.log ∘ hmsosPlaneSourceMgf ν.measure E =ᶠ[𝓝 0] (S E).limit := by
  classical
  obtain ⟨T₀, hT₀, hscale₀, hne₀, hCyl₀⟩ := hcanon
  obtain ⟨Ngeo, hgeo⟩ := freeSectorQuotientNeighbor_injective_of_shape H
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hscale₀.eventually_ge_atTop Ngeo)
  let shift (k : ℕ+) := k + k₀
  have hshift : Tendsto shift atTop atTop := by
    apply tendsto_atTop.2
    intro n
    apply (eventually_ge_atTop n).mono
    intro k hk
    exact hk.trans (by
      change (k : ℕ) ≤ ((k + k₀ : ℕ+) : ℕ)
      rw [PNat.add_coe]
      exact Nat.le_add_right _ _)
  let T (k : ℕ+) := T₀ (shift k)
  let hT (k : ℕ+) := hT₀ (shift k)
  let hne (k : ℕ+) := hne₀ (shift k)
  have hscale : Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop := hscale₀.comp hshift
  have hi (k : ℕ+) : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice (T k).basis) v) := by
    apply hgeo (T k) _ (hshape (T k) (hT k))
    exact hk₀ (shift k) (by
      change (k₀ : ℕ) ≤ ((k + k₀ : ℕ+) : ℕ)
      rw [PNat.add_coe]
      exact Nat.le_add_left _ _)
  let P (k : ℕ+) := coefficientRgCanonicalLaw F hb hξ (T k) (hT k) w (hne k)
  let lift (k : ℕ+) := hmsosCanonicalPlaneLift (P k) (hi k)
  obtain ⟨μ, φ, hφ, hlim⟩ := exists_planeLift_subsequence (fun k => lift k.succPNat)
  let k (j : ℕ) := (φ j).succPNat
  have hk : Tendsto k atTop atTop :=
    (tendsto_atTop_atTop_of_monotone Nat.succPNat_strictMono.monotone
      (fun n => ⟨n.natPred, (PNat.succPNat_natPred n).ge⟩)).comp hφ.tendsto_atTop
  have hLim : Tendsto (fun j => lift (k j)) atTop (𝓝 μ) := hlim
  have hmass (G : Finset HexVertex) (η : G → Fin 3) :
      (μ : Measure Dimers.PlaneHoneycombMatching).real {M | ∀ v : G, M.val v.val = η v} =
        ν.measure.real {M | ∀ v : G, M.val v.val = η v} := by
    have h := hmsosPlaneLaw_tendsto_real_of_isClopen hLim (orientationCylinder_isClopen G η)
    apply tendsto_nhds_unique _ (((hCyl₀ G η).comp hshift).comp hk)
    simpa only [lift, hmsosCanonicalPlaneLift, ProbabilityMeasure.coe_mk,
      ← coefficientRgCanonicalCylinderMass_eq_liftedMeasure, Function.comp_def, P, T, hT, hne] using h
  letI lawProbability : IsProbabilityMeasure ν.measure := ν.probability
  intro E
  let L := (S E).limit
  have hL₀ : L 0 = 0 := (S E).vanishes_at_zero
  have hLc : ContinuousAt L 0 := ((S E).analytic 0 (by simpa using (S E).radius_pos)).continuousAt
  have him : Tendsto (fun A => (L A).im) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, hL₀, Complex.zero_im] using
      (Complex.continuous_im.tendsto (L 0)).comp hLc
  have hsmall := him.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : CoefficientRgFiniteSource E) (hR E), hsmall] with A hA hArg
  rw [Metric.mem_ball, dist_zero_right] at hA
  have hsize := hscale.comp hk
  have hsizeℝ := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hsize
  let error (j : ℕ) := 4 * C E / c * ((T (k j)).scale : ℝ) ^ (-(1 / 2) : ℝ)
  have herr : Tendsto error atTop (𝓝 0) := by
    simpa only [error, Real.rpow_eq_pow, Function.comp_apply, mul_zero] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hsizeℝ).const_mul (4 * C E / c))
  have hgerm : hmsosPlaneSourceMgf μ E A = Complex.exp (L A) := by
    apply hmsosPlaneSourceMgf_eq_exp_of_tendsto (fun j => P (k j))
      (fun j => hi (k j)) μ hLim E A _ error herr
    filter_upwards [hsize.eventually_ge_atTop (max (N ∅) (N E))] with j hj
    change ‖coefficientRgPMFSourceMgf
      (coefficientRgCanonicalLaw F hb hξ (T (k j)) (hT (k j)) w (hne (k j))) E A -
      Complex.exp (L A)‖ ≤ error j
    rw [← coefficientRgCanonicalSourceMgf_eq_pmf]
    exact physicalT3_canonical_of_source hb hξ w D Δ _ R C N H hs (T (k j)) (hT (k j))
      (hshape _ (hT (k j))) (hne (k j)) (hi (k j)) E A hA.le hc hj
      (hden _ (hT (k j)) ((le_max_left ..).trans hj))
  change Complex.log (hmsosPlaneSourceMgf ν.measure E A) = L A
  rw [← packetFive_planeSourceMgf_eq_of_cylinderMasses _ _ hmass, hgerm]
  exact Complex.log_exp hArg.1 hArg.2.le

/-- Ordered edge cumulants differentiate the selected native source germ.
Coincident marks give identical directions in different slots of the
same multilinear derivative. -/
theorem physicalPacketFive_cumulant_eq_nativeReadout_of_logMgf
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (ν : StationaryErgodicLozengeLaw) (T : Packet8NativeTrajectoryAt hb hx w d)
    (hlog : ∀ E, Complex.log ∘ hmsosPlaneSourceMgf ν.measure E =ᶠ[𝓝 0] T.sourceLimit (E := E))
    {m : ℕ} (hm : 1 ≤ m) (e : Fin m → CoefficientRgEdge) :
    (coefficientRgEdgeCumulant ν m e : ℂ) =
      (Nat.factorial m : ℂ) * coefficientRgSourceTupleReadout (fun E => T.sourceLimit (E := E)) e := by
  classical
  let E := coefficientRgSourceTupleSupport e
  have he (i : Fin m) : e i ∈ E := Finset.mem_image_of_mem e (Finset.mem_univ i)
  rw [hmsosCanonicalCumulant_eq_derivative_log_mgf ν E hm e he,
    ((hlog E).iteratedFDeriv ℂ m).eq_of_nhds]
  unfold coefficientRgSourceTupleReadout coefficientRgSourceTaylorReadout
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]

/-- The two requested coincident-edge tests on a single selected
compensated producer, with the order-four Taylor coefficient in
the normalization used by the annular test. -/
theorem physicalPacketFive_coincidentTwoFour_of_logMgf
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (ν : StationaryErgodicLozengeLaw) (T : Packet8NativeTrajectoryAt hb hx w d)
    (hlog : ∀ E, Complex.log ∘ hmsosPlaneSourceMgf ν.measure E =ᶠ[𝓝 0] T.sourceLimit (E := E))
    (e : CoefficientRgEdge) :
    (coefficientRgEdgeCumulant ν 2 (fun _ => e) : ℂ) = T.responsePair (fun _ => e) ∧
      (coefficientRgEdgeCumulant ν 4 (fun _ => e) : ℂ) =
        24 * coefficientRgSourceTupleReadout (fun E => T.sourceLimit (E := E)) (fun _ : Fin 4 => e) := by
  constructor
  · have h₂ : (Nat.factorial 2 : ℂ) = 2 := by norm_num [Nat.factorial]
    simpa only [Packet8NativeTrajectoryAt.responsePair, h₂] using
      (physicalPacketFive_cumulant_eq_nativeReadout_of_logMgf ν T hlog (m := 2)
        (by decide) (fun _ => e))
  · have h₄ : (Nat.factorial 4 : ℂ) = 24 := by norm_num [Nat.factorial]
    simpa only [h₄] using
      (physicalPacketFive_cumulant_eq_nativeReadout_of_logMgf ν T hlog (m := 4)
        (by decide) (fun _ => e))

/-- The fourth derivative on a repeated finite profile is the order-four
Taylor sum of the selected producer with its single factorial, as in the 
annular test. Each of the four differentiation directions uses the same
profile, so the finite sum includes all coincident edges. -/
theorem physicalPacketFive_repeatedFourthTaylor_of_logMgf
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (ν : StationaryErgodicLozengeLaw) (T : Packet8NativeTrajectoryAt hb hx w d)
    (hlog : ∀ E, Complex.log ∘ hmsosPlaneSourceMgf ν.measure E =ᶠ[𝓝 0] T.sourceLimit (E := E))
    {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E) :
    coefficientRgSourceTaylorSum 4 (coefficientRgSourceTaylorReadout (T.sourceLimit (E := E))) A =
      ((Nat.factorial 4 : ℂ)⁻¹) * iteratedFDeriv ℂ 4
        (Complex.log ∘ hmsosPlaneSourceMgf ν.measure E) 0 (fun _ => A) := by
  rw [coefficientRgSourceTaylorSum_eq_diagonalDerivative,
    ((hlog E).iteratedFDeriv ℂ 4).eq_of_nhds]

/-- The positive-source comparison data at a specified native trajectory.
Both analytic pieces are identified before any law is selected. The
canonical denominator uses the physical symbol of that trajectory. -/
structure PhysicalPacketFiveNativeSourceComparisonAt
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (H : ℝ) where
  vacuum : ℂ
  response : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSourceFunctional E
  radius : Finset CoefficientRgEdge → ℝ
  radius_pos : ∀ E, 0 < radius E
  error : Finset CoefficientRgEdge → ℝ
  size : Finset CoefficientRgEdge → ℕ
  normalizationConstant : {c : ℝ // 0 < c}
  ultraviolet_eq : ∀ E, (response E).ultraviolet = T.uvSource (E := E)
  scaleTerm_eq : ∀ E j, (response E).scaleTerm j = T.shellSource (E := E) j
  denominator : ∀ (U : RGTorusShape) (hU : U ∈ (F.D.slice β).tori),
    size ∅ ≤ (U.scale : ℕ) →
    normalizationConstant.val * hmsosCanonicalSourceNormalization U
      (rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter)) vacuum ≤
      ∑' M : RGTorusPerfectEdgeMatching U,
        interactingWitnessCanonicalWeight ((F.D.slice β).torusCoefficient β (x, y) U hU) w M
  comparison : PhysicalT3SourceAt hb (coefficientRgSlopeMemSlice F.range hx β) w
    (rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter))
    vacuum (fun E => (response E).limit) radius error size H

/-- The finite positive-source estimates at the tuned weights on each winding
sequence. The same dispersion and vacuum scalar enter the sector lower bound
and the positive-source estimate. The weight sequence precedes the source
set, and the lower-bound constant is shared by the whole sequence. -/
@[expose] def PhysicalPacketFiveSectorSourceInputs
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hb : β ∈ F.betaRange}
    {x y : ℝ} {hx : (x, y) ∈ F.parameterRange} {U : Set (ℝ × ℝ)} {NP : ℕ}
    (data : CoefficientRgCanonicalPressureTailData F hb hx U NP) (H b : ℝ) : Prop :=
  ∀ s : CoefficientRgSelectedSectorSequence F x y,
    ∃ u : ℕ+ → U, ∀ E : Finset CoefficientRgEdge,
      ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ k in atTop,
        let T := coefficientRgSelectedDiagonalTorus F (s.period k)
          (s.firstWinding k) (s.secondWinding k) (s.member k)
        let hT := coefficientRgSelectedDiagonalTorus_mem F (s.period k)
          (s.firstWinding k) (s.secondWinding k) (s.member k)
        let counts := coefficientRgDiagonalCounts (s.period k) (s.firstWinding k) (s.secondWinding k)
        let w := data.weights (u k).val (u k).property
        ∃ (D : FourierTorus → ℂ) (Δ : ℂ)
          (R : CoefficientRgBulkSourceResponseData (data.law (u k).val (u k).property))
          (radius cost : Finset CoefficientRgEdge → ℝ) (size : Finset CoefficientRgEdge → ℕ),
          PhysicalT3SourceAt hb hx w D Δ (fun G => (R.sourceFunctional G).limit) radius cost size H ∧
          r ≤ min (radius E) (R.sourceFunctional E).radius ∧ cost E ≤ C ∧
          max (size ∅) (size E) ≤ (T.scale : ℕ) ∧
          b * hmsosCanonicalSourceNormalization T D Δ ≤ hmsosTunedSectorPartition hb hx hT w counts

/-- Apply the physical count-sector extraction to the selected winding
tori, using the sector denominator on each comparison member. -/
theorem physicalPacketFive_sectorSourceInputs_of_t3
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hb : β ∈ F.betaRange}
    {x y : ℝ} {hx : (x, y) ∈ F.parameterRange} {U : Set (ℝ × ℝ)} {NP : ℕ}
    {data : CoefficientRgCanonicalPressureTailData F hb hx U NP} {H b : ℝ} (hbp : 0 < b)
    (hshape : ∀ T ∈ F.tori, rgTorusShapeNorm T ≤ H)
    (ht3 : PhysicalPacketFiveSectorSourceInputs data H b) :
    CoefficientRgPrescribedSectorSourceInputsAt data := by
  constructor
  intro s
  obtain ⟨u, hu⟩ := ht3 s
  refine ⟨u, ?_⟩
  intro E
  obtain ⟨r, C, hr, hC, hcompare⟩ := hu E
  refine ⟨r, C / b, hr, div_pos hC hbp, ?_⟩
  filter_upwards [hcompare] with k hk
  let T := coefficientRgSelectedDiagonalTorus F (s.period k)
    (s.firstWinding k) (s.secondWinding k) (s.member k)
  let hT := coefficientRgSelectedDiagonalTorus_mem F (s.period k)
    (s.firstWinding k) (s.secondWinding k) (s.member k)
  let hL := coefficientRgSelectedDiagonalTorus_lattice F (s.period k)
    (s.firstWinding k) (s.secondWinding k) (s.member k)
  have hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v) := by
    rw [hL]
    exact quotientNeighbor_injective_positive _ _ _
  obtain ⟨D, Δ, R, radius, cost, size, ht3, hrad, hcost, hsize, hden⟩ := hk
  refine ⟨R, hrad.trans (min_le_right ..), ?_⟩
  intro A hA
  refine (physicalT3_sector_of_source hb hx (data.weights (u k).val (u k).property)
    D Δ _ radius cost size H ht3 T hT (hshape _ hT) hi E hsize A
    (hA.trans (hrad.trans (min_le_left ..))) _ (coefficientRgDiagonalSector_nonempty _ _ _ hL)
    hbp hden).trans ?_
  have hscale : 0 ≤ (T.scale : ℝ) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by positivity) _
  simpa only [Real.rpow_eq_pow, neg_div, T] using
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcost hbp.le) hscale

/-- Equal-density uniqueness selects one mixing law before the winding
sequence is quantified over. Positive-source T3 data and the canonical
normalization then identify the log MGF with the compensated producer
of that selected law. The conclusion includes the labelled order-two and
order-four tests on that same producer. -/
theorem physicalPacketFive_selectedLaw_of_t3_and_nativeSource
    {F : Family} {β x y : ℝ} (hb : β ∈ (F.D.slice β).betaRange)
    (hx : (x, y) ∈ F.K) {U : Set (ℝ × ℝ)} {NP : ℕ}
    {data : CoefficientRgCanonicalPressureTailData (F.D.slice β) hb
      (coefficientRgSlopeMemSlice F.range hx β) U NP}
    (hxpos : 0 < x) (hypos : 0 < y)
    (hcofinal : Nonempty (CoefficientRgSelectedSectorSequence (F.D.slice β) x y))
    {rE CE : Finset CoefficientRgEdge → ℝ} {κ b : ℝ} (hκ : 0 < κ) (hbp : 0 < b)
    (hrE : ∀ E, 0 < rE E) {Ncan : Finset CoefficientRgEdge → ℕ}
    (hcomp : ∀ v : U, CoefficientRgCanonicalCylinderComparisonAt hb
      (coefficientRgSlopeMemSlice F.range hx β) (data.weights v.val v.property)
      (data.law v.val v.property) rE CE Ncan κ)
    (hc : IsCompact U)
    (heq : ∀ v w (hv : v ∈ U) (hw : w ∈ U),
      (∀ i, lozengeOrientationDensity (data.law v hv) i =
        lozengeOrientationDensity (data.law w hw) i) → data.law v hv = data.law w hw)
    (hmix : ∀ v (hv : v ∈ U), HmsosMixingLozengeLaw (data.law v hv)) (d H : ℝ)
    (hshape : ∀ T ∈ (F.D.slice β).tori, rgTorusShapeNorm T ≤ H)
    (ht3 : PhysicalPacketFiveSectorSourceInputs data H b)
    (hproduce : ∀ v (hv : v ∈ U),
      ∃ T : Packet8NativeTrajectoryAt hb hx (data.weights v hv) d,
        T.IsMatched ∧ Nonempty (PhysicalPacketFiveNativeSourceComparisonAt T H)) :
    ∃ (v : ℝ × ℝ) (hv : v ∈ U) (T : Packet8NativeTrajectoryAt hb hx (data.weights v hv) d),
      let ν := data.law v hv
      (∀ i, lozengeOrientationDensity ν i = coefficientRgDensity x y i) ∧
      HmsosMixingLozengeLaw ν ∧
      CoefficientRgPrescribedSectorLocalLimit (F.D.slice β) hb x y
        (coefficientRgSlopeMemSlice F.range hx β) ν ∧
      Packet8NativeSelectedMemberAt ν T ∧
      (∀ E, Complex.log ∘ hmsosPlaneSourceMgf ν.measure E =ᶠ[𝓝 0] T.sourceLimit (E := E)) ∧
      ∀ e : Fin 4 → CoefficientRgEdge,
        (coefficientRgEdgeCumulant ν 4 e : ℂ) =
          24 * coefficientRgSourceTupleReadout (fun E => T.sourceLimit (E := E)) e := by
  have hsectors := coefficientRgPrescribedSectorComparisonInputs_of_sourceComparisons hκ hrE hcomp hc
    (physicalPacketFive_sectorSourceInputs_of_t3 hbp hshape ht3) heq hmix
  obtain ⟨s₀⟩ := hcofinal
  obtain ⟨v, hv, hd, hmix, hsectors⟩ :=
    coefficientRgPrescribedSectorLocalLimit_of_comparisonInputs hxpos hypos s₀ hsectors
  obtain ⟨T, hMatched, ⟨A⟩⟩ := hproduce v hv
  let ν := data.law v hv
  have hGerm := physicalPacketFive_logMgf_of_source_and_canonicalLimit hb
    (coefficientRgSlopeMemSlice F.range hx β) (data.weights v hv) ν (data.canonical_limit v hv)
    _ A.vacuum A.response A.radius A.error A.size H A.radius_pos hshape
    A.normalizationConstant.property A.denominator A.comparison
  have hSource (E : Finset CoefficientRgEdge) :
      Complex.log ∘ hmsosPlaneSourceMgf ν.measure E =ᶠ[𝓝 0] T.sourceLimit (E := E) := by
    apply (hGerm E).trans
    filter_upwards [Metric.ball_mem_nhds (0 : CoefficientRgFiniteSource E) (A.response E).radius_pos] with u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    simpa only [Packet8NativeTrajectoryAt.sourceLimit, coefficientRgSourceSeriesLimit,
      A.ultraviolet_eq E, A.scaleTerm_eq E] using (A.response E).series_eq u hu
  refine ⟨v, hv, T, hd, hmix, hsectors, ⟨hMatched, ?_⟩, hSource, ?_⟩
  · intro e
    have h₂ : (Nat.factorial 2 : ℂ) = 2 := by norm_num [Nat.factorial]
    simpa only [Packet8NativeTrajectoryAt.responsePair, h₂] using
      (physicalPacketFive_cumulant_eq_nativeReadout_of_logMgf ν T hSource (m := 2) (by decide) e)
  · intro e
    have h₄ : (Nat.factorial 4 : ℂ) = 24 := by norm_num [Nat.factorial]
    simpa only [h₄] using
      (physicalPacketFive_cumulant_eq_nativeReadout_of_logMgf ν T hSource (m := 4) (by decide) e)

/-- On a common compact pressure chart the canonical local limit supplies
both mixing and equal-density uniqueness. One cold threshold also supplies
a cofinal diagonal sequence from admissibility. The positive-source
comparisons at the pressure and tuned members then select the law and
identify the compensated germ before the winding sequence varies. -/
theorem physicalPacketFive_selectedLaw_of_canonicalLocalLimit_and_t3
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hlocal : CoefficientRgCanonicalLawAtRate F.D (1 / 2)) (H : ℝ) (hH : F.D.shapeConstant ≤ H) :
    ∀ᶠ β : ℝ in atTop, ∀ (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K)
      (U : Set (ℝ × ℝ)) (NP : ℕ)
      (data : CoefficientRgCanonicalPressureTailData (F.D.slice β) hb
        (coefficientRgSlopeMemSlice F.range hx β) U NP),
      IsCompact U → (∀ v (hv : v ∈ U), data.weights v hv ∈ W.weights) →
      ∀ (d b : ℝ), 0 < b → PhysicalPacketFiveSectorSourceInputs data H b →
      (∀ v (hv : v ∈ U), ∃ T : Packet8NativeTrajectoryAt hb hx (data.weights v hv) d,
        T.IsMatched ∧ Nonempty (PhysicalPacketFiveNativeSourceComparisonAt T H)) →
      ∃ (v : ℝ × ℝ) (hv : v ∈ U) (T : Packet8NativeTrajectoryAt hb hx (data.weights v hv) d),
        let ν := data.law v hv
        (∀ i, lozengeOrientationDensity ν i = coefficientRgDensity x y i) ∧
        HmsosMixingLozengeLaw ν ∧
        CoefficientRgPrescribedSectorLocalLimit (F.D.slice β) hb x y
          (coefficientRgSlopeMemSlice F.range hx β) ν ∧
        Packet8NativeSelectedMemberAt ν T ∧
        (∀ E, Complex.log ∘ hmsosPlaneSourceMgf ν.measure E =ᶠ[𝓝 0] T.sourceLimit (E := E)) ∧
        ∀ e : Fin 4 → CoefficientRgEdge,
          (coefficientRgEdgeCumulant ν 4 e : ℂ) =
            24 * coefficientRgSourceTupleReadout (fun E => T.sourceLimit (E := E)) e := by
  obtain ⟨κ, hκ, rE, CE, hrE, _, βcmp, _, hcmp⟩ :=
    coefficientRgCanonicalCylinderComparison_of_uniformLocalLimit hlocal W
  obtain ⟨βeq, _, heq⟩ := coefficientRgCanonicalEqualDensity_of_localLimit hlocal W
  filter_upwards [eventually_ge_atTop βcmp, eventually_ge_atTop βeq,
    coefficientRgSelectedSectorSequence_nonempty_of_containsDiagonalTori hF.2.2.2] with β hβcmp hβeq hcof
  intro hb x y hx U NP data hU hW d b hbMass hsector hproduce
  let hξ := F.range hx
  obtain ⟨Ncan, hcmp⟩ := hcmp β hβcmp hb
  have hpoint (v : ℝ × ℝ) (hv : v ∈ U) : HmsosMixingLozengeLaw (data.law v hv) ∧
      CoefficientRgCanonicalCylinderComparisonAt hb (coefficientRgSlopeMemSlice F.range hx β)
        (data.weights v hv) (data.law v hv) rE CE Ncan κ := by
    obtain ⟨ν, hmix, _, hcomparison⟩ := hcmp (x, y) hξ (data.weights v hv) (hW v hv)
    rw [hcomparison.unique _ (data.canonical_limit v hv)]
    exact ⟨hmix, hcomparison⟩
  have hshape (T : RGTorusShape) (hT : T ∈ (F.D.slice β).tori) : rgTorusShapeNorm T ≤ H :=
    ((F.D.slice β).bounded_shape T hT).trans ((F.D.shapeConstant_bound β hb).trans hH)
  obtain ⟨hxpos, hypos⟩ := hF.1.2 (x, y) hx
  exact physicalPacketFive_selectedLaw_of_t3_and_nativeSource hb hx hxpos hypos
    (hcof hx hxpos hypos) hκ hbMass hrE (fun v => (hpoint v.val v.property).2) hU
    (fun v w hv hw => heq β hβeq hb (x, y) hξ U data v w hv hw (hW v hv) (hW w hw))
    (fun v hv => (hpoint v hv).1) d H hshape hsector hproduce

end TiltedIsing.Impl.RG.Packet3
