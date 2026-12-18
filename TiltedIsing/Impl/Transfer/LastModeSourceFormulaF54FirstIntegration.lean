-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeSourceFormulaF54Physical
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCompensatedOuter
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletScalar
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSiteRadius
public import TiltedIsing.Impl.Transfer.WitnessFirstStepQuantitativeCutoff
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarSelected
import TiltedIsing.Impl.Transfer.WitnessFirstStepCompactPressure
import TiltedIsing.Impl.RG.TorusFirstStepImageActualTorusRow
import TiltedIsing.Impl.Transfer.LastModeMatchedInitialReality
import TiltedIsing.Impl.Transfer.LastModeMatchedSamplingRadius
import TiltedIsing.Impl.Transfer.LastModeStoppedQuadraticBounds
import TiltedIsing.Impl.Transfer.LastModeMovingCausalStopping
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantScale
import TiltedIsing.Impl.Transfer.LastModeMovingF54MatchedFlow
import TiltedIsing.Impl.Transfer.LastModeMatchedF54VacuumInput
import TiltedIsing.Impl.Transfer.LastModeMatchedF54InitialRate
import Mathlib.Tactic

/-! # The actual first-integration input to the physical stop -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann Lozenge Filter
open scoped Classical ComplexConjugate ENNReal FirstSourceGaussianBanach

/-- A common positive outer scale cap can be selected before the weight
and the matched first-step class, using only the compact liquid set and
an upper bound on the ultraviolet representative radius. -/
theorem lastMode_exists_commonOuterCutoffCap (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (rmax : ℝ) :
    ∃ p > 0, 0 < witnessMovingFatCutoffCap p rmax ∧
      ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights := by
  obtain ⟨p, hp, hpressure⟩ := witnessFirstStep_freeDimerPressure_lower_uniform K hK
  exact ⟨p, hp, witnessMovingFatCutoffCap_pos hp, hpressure⟩

/-- A compact pressure floor and upper bounds for the numerical exterior
data give a single positive cutoff cap at a prescribed representative
radius. The cap is available before choosing a first-step class or a
weight, and it pays both pressure reserves and the outer fat-chart cap. -/
theorem lastMode_exists_commonOuterCutoffCap_of_exteriorBounds
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (r e M : ℝ) (hr : 0 < r) (hM : 0 < M) :
    ∃ p > 0, (∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights) ∧
    ∃ d > 0, d ≤ witnessMovingFatCutoffCap p r ∧
      ∀ C : FirstStepFamilyConstants, C.externalExponent ≤ e → C.externalMass ≤ M →
      C.scale ≤ d →
      r * lastMode_ultravioletExteriorCost C * Real.sqrt C.scale ≤ p / 128 ∧
      firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤ p / 32 := by
  obtain ⟨p, hp, hOuter, hPressure⟩ := lastMode_exists_commonOuterCutoffCap K hK r
  let B := 3 * Real.exp e * M
  let regular := r * Real.exp e * B
  let planar := (2 * Real.exp 1 * r) * B
  have hRegular : 0 < regular := by dsimp [regular, B]; positivity
  have hPlanar : 0 < planar := by dsimp [planar, B]; positivity
  let dRegular := ((p / 128) / regular) ^ 2
  let dPlanar := ((p / 32) / planar) ^ 2
  have hdRegular : 0 < dRegular := by dsimp [dRegular]; positivity
  have hdPlanar : 0 < dPlanar := by dsimp [dPlanar]; positivity
  let d := min (witnessMovingFatCutoffCap p r) (min dRegular dPlanar)
  refine ⟨p, hp, hPressure, d, lt_min hOuter (lt_min hdRegular hdPlanar), min_le_left _ _, ?_⟩
  intro C he hMass hd
  have hB : 3 * Real.exp C.externalExponent * C.externalMass ≤ B := by
    unfold B
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num))
      hMass C.externalMass_pos.le (by positivity)
  have hreg : r * lastMode_ultravioletExteriorCost C ≤ regular := by
    unfold lastMode_ultravioletExteriorCost regular
    rw [mul_assoc r]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr he) hB
      (by positivity [C.externalMass_pos]) (Real.exp_nonneg _)) hr.le
  have hplan : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) ≤ planar := by
    unfold firstStepFamilyExternalCostConstant planar
    exact mul_le_mul_of_nonneg_left hB (by positivity)
  have hpay (k p' : ℝ) (hk : 0 < k) (hp' : 0 ≤ p') (hs : C.scale ≤ (p' / k) ^ 2) :
      k * Real.sqrt C.scale ≤ p' := by
    have hsqrt := Real.sqrt_le_sqrt hs
    rw [Real.sqrt_sq (div_nonneg hp' hk.le)] at hsqrt
    exact (mul_le_mul_of_nonneg_left hsqrt hk.le).trans_eq (mul_div_cancel₀ _ hk.ne')
  have hsmall := hd.trans (min_le_right (witnessMovingFatCutoffCap p r) (min dRegular dPlanar))
  exact ⟨(mul_le_mul_of_nonneg_right hreg (Real.sqrt_nonneg _)).trans
      (hpay regular (p / 128) hRegular (by positivity) (hsmall.trans (min_le_left _ _))),
    (mul_le_mul_of_nonneg_right hplan (Real.sqrt_nonneg _)).trans
      (hpay planar (p / 32) hPlanar (by positivity) (hsmall.trans (min_le_right _ _)))⟩

set_option backward.isDefEq.respectTransparency false in
/-- The scalar in the last-mode prefactor is the planar first-step vacuum
density plus the causal quadratic density and the vacuum of all planar
shells of the matched flow (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def LastModeMatchedDispersion.f54BulkScalar
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (C : JetFlowConstants) (Δuv : ℂ) : ℂ :=
  let D := M.infrared
  let Z := M.bulk.referenceNormalization
  let Dh := criticalHalfCutoff D
  let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
  let g := criticalCausalShells Dh full
    (fun j => if j = 0 then 0 else Z j / Z (j - 1) - 1) Z false
  letI := jetF54SamplingKernel D
  let G := sourceRGIntegration D M.bulk.normalizedShells
  let input j := G.flowInput D.shell M.bulk.prescribedHistory M.bulk.initialInteraction j
  Δuv + M.causalQuadraticBulkDensity +
    ∑' j, ∑' r, witnessLastModePlanarVacuumOrder D (g j) C.ρ (infraredScale D.shell j)
      C.cΓ r (input j)

set_option backward.isDefEq.respectTransparency false in
/-- The same compensated endpoint supplies reality and the sampling plateau. -/
private theorem f54InitialReadouts_of_compensatedTie
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] {ι : Type*} {A : RGAdmissible Ξ}
    {β δ : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) (sites : ℕ ≃ HexCoord)
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (hfast : ∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement F z x)
    (hext : ∀ k, D.externalMultiplier member k =
      firstStepFamilyPeriodicExternal D.weights firstParametersProfile.toFun (2 * C.scale) k)
    (a c r : {x : ℝ // 0 < x})
    (hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (M.infrared.shell.p ω)
      (M.infrared.shell.p ω'))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D L T 1 sites member) a c ≠ ⊤)
    (htie : M.bulk.InitialFromCompensated
      (movingFirstStepPhysicalInteraction Q L T D member sites a c r
        M.infrared.shell.p hp hK).toJetKernel F.s₀.val z.val) :
    M.bulk.initialInteraction.PhysicalReal ∧ ∃ W : RenormalizedQuasiparticleInteraction,
      W.fermiPoint = M.infrared.shell.p ∧
      (∀ q, momentumNorm (M.infrared.A q) ≤ 2 * infraredScale M.infrared.shell 0 →
        momentumNorm q ≤ W.radius) ∧ W.radius ≤ jetEnlargedSamplingRadius M.infrared 0 := by
  obtain ⟨R, hSep, hRadius, hBall, _⟩ :=
    CoefficientRgMatchedBulkFlowOutput.initialFromCompensated_atSamplingRadius_of_sourceTie
      Q M.bulk D member L T sites a c r hp hK F.s₀.val z.val htie
  exact ⟨M.initialInteraction_physicalReal_of_compensatedTie Q L T D member sites
    F z hfast hext a c r hp hK htie,
    movingFirstStepPhysicalInteraction Q L T D member sites a c R M.infrared.shell.p hSep hK,
    rfl, hBall, hRadius.le⟩

set_option backward.isDefEq.respectTransparency false in
/-- The compact first-integration estimate supplies the ordinary logarithm
at the quantitative cutoff whose radius is the matched planar scale. Both
ultraviolet comparisons use this cutoff. The scalar error uses
one set of constants for the compact fast family, and its planar density
is fixed before the torus, twist and finite support. This is the
zero-source assembly from the remaining matched-history inputs. The
matched dispersion and its causal ratios also supply the zero set and
bare coefficients at the very same stop. The representative radius and the outer fat-chart cap are fixed
before the weight and supplies the outer guard at the same scale. The selected physical chart
fixes the outer scale and the bare symbol used at first integration, and
the compensated tie supplies reality and the sampling plateau for
the initial interaction. Admissibility and the size cutoff supply the
shape bounds and separation, while the adapted plateau identifies the
physical cutoff at both retained modes. The planar estimate uses the
recorded causal normalization and the initial trim at this stop
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_zeroSourceAt_of_firstIntegration_and_f54MatchedHistory
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A₀ : RGAdmissible Ξ)
    (marked : RGMarkedEnvelopeBounds A₀)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (F : DressedDispersionSourceExactZeroFamily)
    (K : Set NormalizedLiquidWeight) (hKc : IsCompact K)
    (pFloor : ℝ) (hpFloor : 0 < pFloor)
    (hPressure : ∀ v ∈ K, pFloor ≤ freeDimerPressure v.toLiquidHoneycombWeights)
    (family : K → DressedDispersionSourceFastFamily) (w : K)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D₁ : FirstStepFamilyData ι C₁)
    (hWeights : D₁.weights = w.val.toLiquidHoneycombWeights)
    (hMultiplier : ∀ member k, D₁.externalMultiplier member k =
      firstStepFamilyPeriodicExternal D₁.weights firstParametersProfile.toFun (2 * C₁.scale) k)
    (sFast : ℝ) (hsFast : 0 < sFast) (hFastScale : ∀ v, sFast ≤ (family v).s₀.1)
    (hFastChart : ∀ v, (family v).source.chart = kasteleynFamilyChart v.val.toLiquidHoneycombWeights)
    (hFastSupport : ∀ v, firstStepFamilyMovingSupportConstant (family v).source *
      (family v).s₀.1 ≤ C₁.scale)
    (sites : ℕ ≃ HexCoord) (r : ℝ) (hr : 0 < r)
    (hRegularCost : r * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤ pFloor / 128)
    (hPlanarCost : firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * r) *
      Real.sqrt C₁.scale ≤ pFloor / 32)
    (hOuterCutoff : C₁.scale ≤ witnessMovingFatCutoffCap pFloor r)
    (t aMin : ℝ) (ht : 0 < t) (haMin : 0 < aMin)
    (lo hi Imax cPlanar : ℝ) (hlo : 0 < lo) (hhi : 2 * lo ≤ hi)
    (hI : 1 ≤ Imax) (hP : 0 < cPlanar)
    (C Cvac : JetFlowConstants)
    (hFastRadius : ∀ v, 2 * C.ρ * Real.sqrt (family v).s₀.val ≤ r)
    (hGram : C.cΓ = lastMode_physicalShellGramCost (6 * A₀.shapeConstant) Imax lo C.c₁ cPlanar)
    (hκVac : Cvac.κ = C.κ) (hρVac : (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ)
    (ηuv : ℝ) (hηuv : 0 < ηuv)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hcalcVac : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac)
    (MP : CoefficientRgMatchedFlowParameters) :
    ∃ dFirst : ℝ, 0 < dFirst ∧
    ∀ (_hFirstCutoff : C₁.scale ≤ dFirst),
    ∃ cut : TorusFirstStepCutoff,
      (∀ β (ξ : Ξ) T y, witnessFirstStepQuantitativeCutoffFamily t C₁.scale ht C₁.scale_pos
        β ξ T D₁.weights y = cut) ∧
    ∃ (Luv : ℕ+) (Puv : Dimers.PlaneHoneycombMatching) (buv cD sE aB cap ε : ℝ),
      0 < buv ∧ 0 < cD ∧ 0 < sE ∧ 0 < aB ∧ 0 < cap ∧ 0 < ε ∧
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A₀.betaRange) {δ : ℝ}, 0 < δ → δ ≤ ε →
    ∃ N₀ : ℕ, ∀ (ξ : Ξ) (hξ : ξ ∈ A₀.parameterRange)
      (Q : RGCoefficientSplitCertificate A₀ β hβ ξ hξ) (member : ι),
    let Δuv := ∑' i, lastMode_movingPlanarVacuumRootTerm Q Luv Puv D₁ member 0 i
    ∀ (a : DressedSourceParameter F.s₀.1 F.bStar) {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β cut.cutoff.weights Dk δ),
      aMin ≤ M.bulk.movingConstant → M.bulk.movingExponent ≤ buv →
      M.physical = F.physicalSetup a → M.infrared.shell.chi = M.physical.chi →
    M.bulk.FlowIsCausal → M.bulk.UniformBounds MP.C MP.rDecay →
    F.toFast = family w →
    (∀ x, D₁.covariance.kernel member x = dressedSourceFastSpatialMatrixElement F.toFast a x) →
    let D := M.infrared
    let Z := M.bulk.referenceNormalization
    let Dh := criticalHalfCutoff D
    let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
    let V := M.bulk.initialInteraction
    let gM := M.bulk.normalizedShells
    let g := criticalCausalShells Dh full
      (fun j => if j = 0 then 0 else Z j / Z (j - 1) - 1) Z false
    let s j := infraredScale D.shell j
    let Δ := M.f54BulkScalar C Δuv
    let H := 6 * A₀.shapeConstant
    LastModeF54ShellBudgetAt M H lo C →
    (∀ j, SourceRGShellBounds D j Cvac.κ Cvac.c₁ Cvac.cΓ (gM j)) →
    Real.sqrt 2 * ‖D.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ lo →
    let κ := C.κ / 2
    ‖jetAdaptedMomentumInverse D‖ ≤ Imax →
    (∀ j, SourceRGShellBounds D j C.κ C.c₁ cPlanar (g j)) →
    ∀ (P : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
      (a₁ c₁ radius : {x : ℝ // 0 < x})
      (hp : ∀ ω ω', ω ≠ ω' → 2 * radius.val <
        momentumTorusDistance (D.shell.p ω) (D.shell.p ω'))
      (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D₁ P packing 1 sites member) a₁ c₁ ≠ ⊤),
    ∀ (εd : ConditionalRGDegreeParameter) (μ : ℝ), 0 < μ →
      Cvac.ρ ≤ εd.val⁻¹ → 4 / εd.val ≤ c₁.val →
      2 * κ * Real.sqrt (s 0) + μ ≤ a₁.val →
      κ * Real.sqrt (s 0) ≤ min (min cD (sE / 2)) aB →
    let U := (movingFirstStepPhysicalInteraction Q P packing D₁ member sites a₁ c₁
      radius D.shell.p hp hK).toJetKernel
    let coeff : JetLocalCoefficients :=
      { nu := fun ω => if ω = 0 then M.physical.y.1 else star M.physical.y.1
        slope := fun ω a =>
          let v := if a = 0 then M.physical.y.2.1 else M.physical.y.2.2
          if ω = 0 then v else -star v
        quartic := 0 }
    V = U.add (JetKernel.localize D.shell.p (s 0) coeff) →
    conditionalRGInfraredEndpointNorm εd
      ⟨s 0, div_pos D.shell.dStar.property (by positivity)⟩ ⟨C.κ, C.κ_pos⟩
      (initialEndpoint_fermiKernel (movingFirstStepSignedKernel Q D₁ P packing 1 sites member)
        D.shell.p) ≤ ENNReal.ofReal δ →
    ∀ (T : RGTorusShape) (hT : T ∈ A₀.tori), N₀ ≤ T.scale →
    ∀ (y : Fin 3 → ℂ) (hy : IsUnitTwist y) (Fsupport : Finset FirstSourceEdge),
    ∃ S : LastModeMovingCoordinates T y,
    (⟨S.family, S.member⟩ : Σ F : DressedDispersionSourceFastFamily,
      DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) = ⟨F.toFast, a⟩ ∧
    lo ≤ (T.scale : ℝ) * s (S.J + 1) ∧ (T.scale : ℝ) * s (S.J + 1) < 2 * lo ∧
    ‖Δ‖ ≤ cap * δ ∧
    LastModeSourceFormulaSteps A₀ β ξ T hT cut.cutoff.weights y M S cap Δ Fsupport ∧
    LastModeZeroSourceAt M T y Δ
      (rgBerezin A₀ β hβ ξ hξ T hT cut.cutoff.weights y hy.1 (fun _ => 0)) cap := by
  have hPressure' : pFloor ≤ freeDimerPressure D₁.weights := by
    rw [hWeights]
    exact hPressure w.val w.property
  have hcost := hPlanarCost.trans (div_le_div_of_nonneg_right hPressure' (by norm_num))
  obtain ⟨a, cD, B₂, b₂, dOuter, aB, a₁, B₁, b₁, ha, hcD, hB₂, hb₂,
    _, hOuterFloor, haB, ha₁, hB₁, hb₁, hOuter⟩ :=
    lastMode_movingUltraviolet_compensatedOuterError_of_firstIntegrationBound
      A₀ marked hexistence hparity (family w) D₁ sites r hr
      (hRegularCost.trans (div_le_div_of_nonneg_right hPressure' (by norm_num))) hcost
  obtain ⟨dFirst, hdFirst, hFirst⟩ :=
    lastMode_movingUltravioletVacuum_uniform_of_quantitativeCutoff A₀ marked hexistence hparity K hKc t ht
  have hOuterScaleGuard : C₁.scale ≤ dOuter :=
    hOuterCutoff.trans ((witnessMovingFatCutoffCap_le hpFloor.le hPressure'
      hr.le le_rfl).trans hOuterFloor)
  refine ⟨dFirst, hdFirst, ?_⟩
  intro hFirstCutoff
  obtain ⟨cutOf, hselect, hgeometry, hcompact, _, Duv, _, hDuv, _, _, Buv, buv, hBuv, hbuv, hScalar⟩ :=
    hFirst family sFast C₁.scale hsFast C₁.scale_pos hFirstCutoff
      hFastChart hFastScale hFastSupport
  obtain ⟨aFirst, _, hFirst⟩ := hcompact.fixedWeight
  let cut := cutOf w
  have hselected (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (y : Fin 3 → ℂ) :
      witnessFirstStepQuantitativeCutoffFamily t C₁.scale ht C₁.scale_pos β ξ T D₁.weights y = cut := by
    rw [hWeights]
    exact hselect w β ξ T y
  obtain ⟨hw, hprofile, hdcut, hplateau⟩ := hgeometry w
  have hweights : D₁.weights = cut.cutoff.weights := hWeights.trans hw.symm
  have hcut : cut.cutoff.d.1 ≤ dOuter := hdcut.trans_le hOuterScaleGuard
  have hfirst := hFirst w
  refine ⟨cut, hselected, ?_⟩
  obtain ⟨B₃, b₃, η, sE, hB₃, hb₃, hη, hsE, hOuter⟩ :=
    hOuter cut hprofile hweights hcut aFirst t ht.ne' hfirst
  let Luv : ℕ+ := 1
  obtain ⟨law, hlaw, _⟩ := hexistence D₁.weights
  letI : MeasureTheory.IsProbabilityMeasure law := hlaw
  let Puv := Classical.choice (MeasureTheory.nonempty_of_isProbabilityMeasure law)
  let Cuv := Buv / aMin
  have hCuv : 0 < Cuv := div_pos hBuv haMin
  let H := 6 * A₀.shapeConstant
  let a₃ := 2 * η * min A₀.cstar (18 * A₀.shapeConstant)⁻¹
  have hH : 0 < H := mul_pos (by norm_num) A₀.shapeConstant_pos
  have ha₃ : 0 < a₃ := mul_pos (mul_pos (by norm_num) hη)
    (lt_min A₀.cstar_pos (inv_pos.mpr (mul_pos (by norm_num) A₀.shapeConstant_pos)))
  let rate := min (min a₁ a) (a₃ * Real.sqrt H) / 2
  have hmin : 0 < min (min a₁ a) (a₃ * Real.sqrt H) :=
    lt_min (lt_min ha₁ ha) (mul_pos ha₃ (Real.sqrt_pos.2 hH))
  have hrate : 0 < rate := half_pos hmin
  have hlt : rate < min (min a₁ a) (a₃ * Real.sqrt H) := half_lt_self hmin
  obtain ⟨_, A, _, hA, Nq, hCoeff⟩ :=
    lastMode_stoppedQuadraticBounds_of_smallRatios F hH hlo
  obtain ⟨Ng, hGeomThreshold⟩ :=
    lastMode_stoppingThreshold_of_uniformBounds
      (H := H) (B := 2 * lo) (sep := 2 * sFast) hsFast (by positivity)
  obtain ⟨Nshape, hNshape⟩ := exists_nat_gt (max (H ^ 2 / 4) (2 * H))
  let B := max 1 MP.C
  let M₀ := 3 * Cvac.cS + Cvac.C₁ * (Cvac.CLoc * (2 * B)) ^ 2 + Cvac.CLoc * (2 * B)
  have hB : 1 ≤ B := le_max_left _ _
  have hM₀ : 0 ≤ M₀ := by
    have hdecay : jetFlowDecay < 1 := by
      unfold jetFlowDecay
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    dsimp only [M₀, JetFlowConstants.C₁, JetFlowConstants.CLoc, JetFlowConstants.cR]
    positivity [Cvac.cS_pos, Cvac.mom₁_pos, Cvac.mom₂_pos, Cvac.c₁_pos, Cvac.cΓ_pos,
      zero_le_one.trans hB, sub_pos.mpr hdecay, zero_le_one.trans Cvac.rho_ge_one]
  obtain ⟨cap, εstop, hcap, hεstop, hStop⟩ :=
    lastMode_zeroSourceAt_of_f54UltravioletChart_and_matchedHistory A₀
      F H lo hi Imax cPlanar hH hlo ((by positivity : 0 ≤ 2 * lo).trans hhi) hI hP C hGram M₀ hM₀
      B₁ B₂ B₃ a₁ a a₃ F.s₀.val F.s₀.val ηuv rate hB₁.le hB₂.le hB₃.le
      F.s₀.property F.s₀.property hηuv hrate
      (hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      ((div_lt_iff₀ (Real.sqrt_pos.2 hH)).2 (hlt.trans_le (min_le_right _ _)))
      hcalc MP A Cuv Cuv hA hCuv.le hCuv.le
  let ratioRadius := Real.sqrt ((1 / 4 : ℝ) / MP.C)
  have hRatioArg : 0 < (1 / 4 : ℝ) / MP.C := div_pos (by norm_num) MP.C_pos
  have hRatioRadius : 0 < ratioRadius := Real.sqrt_pos.2 hRatioArg
  have hCB : MP.C ≤ B := le_max_right _ _
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have h2B : 0 < 2 * B := by positivity
  let flowRadius := min C.ε₀ Cvac.ε₀ / (2 * B)
  have hFlowRadius : 0 < flowRadius :=
    div_pos (lt_min C.epsilon_pos Cvac.epsilon_pos) h2B
  let ε := min εstop (min ratioRadius (min 1 flowRadius))
  refine ⟨Luv, Puv, buv, cD, sE, aB, cap, ε, hbuv, hcD, hsE, haB, hcap,
    lt_min hεstop (lt_min hRatioRadius (lt_min one_pos hFlowRadius)), ?_⟩
  filter_upwards [hOuter, hScalar, eventually_ge_atTop (0 : ℝ)] with β hOuter hScalar hβ₀
  intro hβ δ hδ hδε
  obtain ⟨No, hOuter⟩ := hOuter hβ
  obtain ⟨Ns, hScalar⟩ := hScalar hβ
  obtain ⟨Nf, hStop⟩ := hStop hδ (hδε.trans (min_le_left _ _))
  have hδrat : δ ≤ ratioRadius :=
    hδε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδcaps : δ ≤ min 1 flowRadius :=
    hδε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδone : δ ≤ 1 := hδcaps.trans (min_le_left _ _)
  have hδflow : 2 * B * δ ≤ min C.ε₀ Cvac.ε₀ := by
    have h := (le_div_iff₀ h2B).mp (hδcaps.trans (min_le_right 1 flowRadius))
    simpa only [mul_comm δ] using h
  have hδSq : δ ^ 2 ≤ (1 / 4 : ℝ) / MP.C := by
    refine (pow_le_pow_left₀ hδ.le hδrat 2).trans_eq ?_
    exact Real.sq_sqrt hRatioArg.le
  let Nstop := max Nf Nq
  let Ngeometry := max Ng Nshape
  refine ⟨max (max No Ns) (max Nstop Ngeometry), ?_⟩
  intro ξ hξ Q member Δuv z Dk M hAmp hRate hPhys hCut hCausal hBounds hFamily hCov₀
    D Z Dh full V gM g s Δ H' hbudget hVacShell hChartBound
    κ hInv hShell
    P packing aa cc radius hp hK εd μ hμ hρVacBound hreserve hmargin hweight U coeff htied hEndpoint
    T hT hN y hy Fsupport
  have hNuv := (le_max_left (max No Ns) (max Nstop Ngeometry)).trans hN
  have hNinfrared := (le_max_right (max No Ns) (max Nstop Ngeometry)).trans hN
  have hNstop := (le_max_left Nstop Ngeometry).trans hNinfrared
  have hNgeometry := (le_max_right Nstop Ngeometry).trans hNinfrared
  have hNgeom := (le_max_left Ng Nshape).trans hNgeometry
  have hSizeThreshold : (Nshape : ℝ) ≤ (T.scale : ℝ) := by
    exact_mod_cast (le_max_right Ng Nshape).trans hNgeometry
  have hSize := ((le_max_left (H ^ 2 / 4) (2 * H)).trans_lt
    (hNshape.trans_le hSizeThreshold)).le
  have hLarge := (le_max_right (H ^ 2 / 4) (2 * H)).trans_lt
    (hNshape.trans_le hSizeThreshold)
  have hShape : rgTorusShapeNorm T ≤ H :=
    (A₀.bounded_shape T hT).trans (by dsimp only [H]; linarith [A₀.shapeConstant_pos])
  have hOuterScale : s 0 = F.s₀.val := by
    change infraredScale M.infrared.shell 0 = F.s₀.val
    rw [M.outer_scale_eq, hPhys]
    rfl
  have hrad : 2 * C.ρ * Real.sqrt (s 0) ≤ r := by
    rw [hOuterScale]
    change 2 * C.ρ * Real.sqrt F.toFast.s₀.val ≤ r
    rw [hFamily]
    exact hFastRadius w
  have hScaleFloor : sFast ≤ F.s₀.val := by
    change sFast ≤ F.toFast.s₀.val
    rw [hFamily]
    exact hFastScale w
  have hSep : 2 * sFast ≤ dist (rgFourierProjection (D.shell.p 0))
      (rgFourierProjection (D.shell.p 1)) := by
    change 2 * sFast ≤ dist (rgFourierProjection (M.infrared.shell.p 0))
      (rgFourierProjection (M.infrared.shell.p 1))
    rw [M.center_eq.1, M.center_eq.2, M.plus_eq, M.minus_eq, hPhys]
    exact rgDressedFourierDispersion_separation_of_scaleFloor F sFast hScaleFloor z
  obtain ⟨hStart, hShort, hCenters⟩ := hGeomThreshold T hNgeom
  have hStart' : 2 * lo ≤ (T.scale : ℝ) * infraredScale M.infrared.shell 0 := by
    change 2 * lo ≤ (T.scale : ℝ) * s 0
    rw [hOuterScale]
    exact hStart.trans (mul_le_mul_of_nonneg_left hScaleFloor (by positivity))
  have hFastSetup : sourceFastSetup F.toFast z = M.physical := hPhys.symm
  obtain ⟨S₀, hMember, hSetup₀, hUVplateau, hNear, hDistinct, hGeo, hLow, hStopHi,
    hPlateau, _, _⟩ := M.exists_movingCausalStoppedReadout_of_setup A₀ hβ hξ T hT y hy
      F.toFast z hFastSetup hCut hlo hShape hChartBound hStart' hShort (hCenters.trans_le hSep) Fsupport
  let S := S₀.withPositiveScale M
  let J := S.J + 1
  have hSetup : sourceFastSetup S.family S.member = M.physical := hSetup₀
  have hHigh : (T.scale : ℝ) * infraredScale M.infrared.shell J ≤ hi := hStopHi.le.trans hhi
  have hFast : S.family = family w := (congrArg Sigma.fst hMember).trans hFamily
  have hCov (x : HexCoord) : D₁.covariance.kernel member x =
      dressedSourceFastSpatialMatrixElement S.family S.member x :=
    (hCov₀ x).trans (congrArg (fun m => dressedSourceFastSpatialMatrixElement m.1 m.2 x)
      hMember).symm
  have hs₁ : s 0 ≤ 1 := by
    rw [hOuterScale]
    exact F.toFast.s₀_small.trans (dressedSourceFastScale_spec F.source).2.2.2.2
  have hBareMu : (sourceFastSetup S.family S.member).mu =
      kasteleynSymbol cut.cutoff.weights := by
    rw [hSetup]
    exact M.bare_eq
  have hMemberScale : s 0 = S.family.s₀.val := by
    change infraredScale M.infrared.shell 0 = S.family.s₀.val
    rw [M.outer_scale_eq, ← hSetup]
    rfl
  have hParameter : M.physical.y = S.member.val := by
    rw [← hSetup]
    rfl
  have hTie : M.bulk.InitialFromCompensated U S.family.s₀.val S.member.val := by
    simpa only [CoefficientRgMatchedBulkFlowOutput.InitialFromCompensated,
      coefficientRgCompensatedInitialInteraction, coefficientRgCompensatingJet,
      hMemberScale, hParameter, coeff] using htied
  have hTie₀ : M.bulk.InitialFromCompensated U F.s₀.val z.val := by
    have hy : M.physical.y = z.val := by rw [hPhys]; rfl
    simpa only [CoefficientRgMatchedBulkFlowOutput.InitialFromCompensated,
      coefficientRgCompensatedInitialInteraction, coefficientRgCompensatingJet,
      ← hOuterScale, ← hy, coeff] using htied
  have hρBase : C.ρ ≤ Cvac.ρ := by linarith [C.rho_ge_one]
  have hρε := hρBase.trans hρVacBound
  obtain ⟨_, hVfin, hVtrim⟩ := M.f54InitialBudget_of_sourceTie_and_endpoint Q F.toFast z
    hFastSetup.symm D₁ member P packing sites aa cc radius hp hK C hcalc εd hρε δ hTie₀ hEndpoint
  have hEndpointVac : conditionalRGInfraredEndpointNorm εd
      ⟨s 0, div_pos D.shell.dStar.property (by positivity)⟩ ⟨Cvac.κ, Cvac.κ_pos⟩
      (initialEndpoint_fermiKernel (movingFirstStepSignedKernel Q D₁ P packing 1 sites member)
        D.shell.p) ≤ ENNReal.ofReal δ := by
    rwa [show (⟨Cvac.κ, Cvac.κ_pos⟩ : {x : ℝ // 0 < x}) = ⟨C.κ, C.κ_pos⟩
      from Subtype.ext hκVac]
  obtain ⟨_, _, hVacTrim⟩ := M.f54InitialBudget_of_sourceTie_and_endpoint Q F.toFast z
    hFastSetup.symm D₁ member P packing sites aa cc radius hp hK Cvac hcalcVac εd
    hρVacBound δ hTie₀ hEndpointVac
  have hMult (k : ℝ × ℝ) : D₁.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k := by
    rw [← hweights, hprofile, hdcut]
    exact hMultiplier member k
  have hExternal : ∀ (z : DressedSourceParameter S.family.s₀.1 S.family.bStar) k,
      physicalDispersionCutoff (sourceFastSetup S.family z) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1 := by
    rw [hFast]
    exact hplateau
  obtain ⟨hReal, W, hpW, hBall, hRadius⟩ := f54InitialReadouts_of_compensatedTie M Q P packing
    D₁ member sites S.family S.member hCov (hMultiplier member) aa cc radius hp hK hTie
  have hNs := (le_max_right No Ns).trans hNuv
  have hNf := (le_max_left Nf Nq).trans hNstop
  have hNq := (le_max_right Nf Nq).trans hNstop
  have hZero (k : FourierTorus) : Dk k = 0 ↔
      k = rgFourierProjection M.bulk.pPlus ∨ k = rgFourierProjection M.bulk.pMinus := by
    rw [congrFun M.symbol_eq k, M.plus_eq, M.minus_eq, hPhys]
    exact rgDressedFourierDispersion_zero_iff F z k
  have hLow' : lo ≤ (T.scale : ℝ) * infraredScale M.infrared.shell S.J :=
    hLow.trans (mul_le_mul_of_nonneg_left
      (jetKernelOneStep_scale_antitone M.infrared.shell (Nat.le_succ S.J)) (by positivity))
  have hRatio (j : ℕ) : ‖M.torusHistory.z (j + 1)‖ ≤ 1 / 4 := by
    change ‖(M.bulk.referenceNormalization (j + 1) : ℂ) / M.bulk.referenceNormalization j - 1‖ ≤ _
    rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    have h := hBounds.2.2.2 j
    rw [M.decay_eq] at h
    exact h.trans ((mul_comm MP.C (δ ^ 2)) ▸ (le_div_iff₀ MP.C_pos).mp hδSq)
  have hBare (ν : Fin 2) :
      ‖lastModeBareCoefficient M.physical T.scale ν (S.q ν) (M.torusHistory.Z S.J)‖ ≤ A :=
    (hCoeff z M hPhys S hShape hNq hLow' (fun j _ => hRatio j) hNear
      (fun ν => ⟨(hGeo ν).1, (hGeo ν).2.1⟩) ν).1
  let out := torusFirstStepImageSiteEquiv T
  let Γ := torusFirstStepModePeriodLattice T
  let grid := (Fintype.equivFin (FiniteVolumeBBFGrid Γ)).symm
  let site := (Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)).symm
  let θ := (torusFirstStepOrientationCharacter y)⁻¹
  let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
  have hθ (x : HexCoord) : ‖θ x‖ = 1 := by
    change ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1
    rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hτ (ν : Fin 2) (x : HexCoord) : ‖τ ν x‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel ν) (D.shell.p ν) x * θ x‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  let χ (l : JetLeg) := if l.1.val % 2 = 0 then
    (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
  let phase (n : ℕ) (α : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) :=
    (χ (α j.succ)).compAddMonoidHom Γ.subtype
  have hphase (n : ℕ) (α : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) (γ : Γ) :
      ‖phase n α j γ‖ = 1 := by
    change ‖χ (α j.succ) (γ : HexCoord)‖ = 1
    dsimp only [χ]
    split
    · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
    · exact hτ _ _
  obtain ⟨_, _, _, hZ, hg, hHistory, _⟩ := M.causalReadouts_of_flowIsCausal hCausal
  have hUniform := hBounds
  obtain ⟨_, hHist, hLim, hRat⟩ := hUniform
  rw [M.decay_eq] at hHist hLim hRat
  have hBd : MP.C * δ ≤ B * δ := mul_le_mul_of_nonneg_right hCB hδ.le
  have hFlow := (M.f54IncomingChart_of_causalReadouts C hcalc Γ phase hphase J B MP.rDecay H lo
    hB MP.rDecay_pos.le hδone (hδflow.trans (min_le_left _ _)) hbudget
    (fun j => (hHist j).trans (mul_le_mul_of_nonneg_right hBd (by positivity)))
    (hLim.trans hBd) hVtrim hZ hg hHistory (fun j _ => by
      have hδsq : δ ^ 2 ≤ δ := by
        nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδone)]
      exact (hRat j).trans <|
        (mul_le_mul_of_nonneg_left hδsq MP.C_pos.le).trans <|
        hBd.trans (by nlinarith only [mul_nonneg hBpos.le hδ.le]))).1
  have hNorm := M.f54VacuumInput_of_uniformMatchedBounds MP C Cvac hcalcVac hκVac hρVac
    Γ phase hphase hCausal hBounds hδone (hδflow.trans (min_le_right _ _)) hVacShell hVacTrim
  have hmemberTransport (F' : DressedDispersionSourceFastFamily)
      (u : DressedSourceParameter F'.s₀.1 F'.bStar) (h : F' = family w) :
      ∃ u' : DressedSourceParameter (family w).s₀.1 (family w).bStar,
        dressedSourceFastSpatialMatrixElement F' u =
          dressedSourceFastSpatialMatrixElement (family w) u' := by
    subst F'
    exact ⟨u, rfl⟩
  obtain ⟨uvMember, huvMember⟩ := hmemberTransport S.family S.member hFast
  have hDuvKernel (x : HexCoord) :
      D₁.covariance.kernel member x = (Duv w).covariance.kernel uvMember x :=
    (hCov x).trans ((congrFun huvMember x).trans ((hDuv w).2.1 uvMember x).symm)
  have hSuvKernel (x : HexCoord) :
      (Duv w).covariance.kernel uvMember x = dressedSourceFastSpatialMatrixElement S.family S.member x :=
    (hDuvKernel x).symm.trans (hCov x)
  obtain ⟨hDensityRaw, hScalarAt⟩ :=
    hScalar ξ hξ Q w uvMember D₁ member Luv Puv (hWeights.trans (hDuv w).1.symm) hDuvKernel
  obtain ⟨hSum, _, hScalarErrorRaw⟩ := hScalarAt T hT hNs y hy S hFast hSuvKernel out r
  have hexp : Real.exp (-buv * Real.rpow β (2 / 5)) ≤
      Real.exp (-M.bulk.movingExponent * Real.rpow β (2 / 5)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hRate) (Real.rpow_nonneg hβ₀ _))
  have huvδ : aMin * Real.exp (-buv * Real.rpow β (2 / 5)) ≤ δ := by
    rw [← M.decay_eq, M.bulk.dBeta_eq, M.beta_eq]
    exact mul_le_mul hAmp hexp (Real.exp_pos _).le (haMin.le.trans hAmp)
  have hUvRate : Buv * Real.exp (-buv * Real.rpow β (2 / 5)) ≤ Cuv * δ := by
    calc
      _ = Cuv * (aMin * Real.exp (-buv * Real.rpow β (2 / 5))) := by
        simp only [Cuv, ← mul_assoc, div_mul_cancel₀ _ haMin.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left huvδ hCuv.le
  have hDensity := hDensityRaw.trans hUvRate
  have hScalarError := hScalarErrorRaw.trans hUvRate
  have hκ : 0 < κ := half_pos C.κ_pos
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hs : 0 < s 0 := div_pos D.shell.dStar.property (by positivity)
  have hVuv : V.FiniteAt κ C.ρ (s 0) :=
    (M.bareInputBudget_of_anchored Q D₁ member sites P packing aa cc radius hp hK
      εd ⟨κ, hκ⟩ C.ρ μ hρ.le hρε hμ hreserve hs₁ hmargin htied).2.1
  have hError := hOuter ξ hξ Q T hT ((le_max_left No Ns).trans hNuv) y hy.1 hy.2.1 hy.2.2
    S member hFast hBareMu hCov hdcut.symm hMult M P packing aa cc radius hp hK
    out κ C.ρ hκ hρ hrad εd μ hμ hs₁ hρε hreserve hmargin hweight htied hτ hphase
  dsimp only at hError
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hError
  have hTemp (b : ℝ) (hb : 0 ≤ b) :
      Real.exp (-b * Real.rpow β (2 / 5)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb)
      (Real.rpow_nonneg hβ₀ _))
  let e₁ := Real.exp (-a₁ * Real.sqrt ((T.scale : ℝ) / H))
  let e₂ := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / H))
  let e₃ := Real.exp (-a₃ * (T.scale : ℝ))
  have hDrop (B b e : ℝ) (hB : 0 ≤ B) (hb : 0 ≤ b) (he : 0 ≤ e) :
      B * Real.exp (-b * Real.rpow β (2 / 5)) * e ≤ B * e := by
    exact mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hTemp b hb) hB) he
  have hChart : ENNReal.ofReal ‖witnessGridChartAlternating Γ τ hτ κ C.ρ (s 0) hρ hs
      (S.ultravioletSignedSameGridChart β ξ hT cut r out D.shell.p κ C.ρ (s 0) hρ hs +
        lastMode_compensatingChart Γ τ κ C.ρ (s 0) M.physical) -
      V.periodizedChart Γ phase hphase κ C.ρ (s 0) hκ.le hρ hs hVuv‖ ≤
      ENNReal.ofReal (((s 0) ^ 2)⁻¹ * (B₁ * e₁ + B₂ * e₂ + B₃ * e₃)) := by
    refine hError.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show Real.exp (-(a₃ * (T.scale : ℝ))) = e₃ by
      dsimp only [e₃]
      rw [neg_mul]]
    change (s 0 ^ 2)⁻¹ * (e₁ * (B₁ * Real.exp (-b₁ * Real.rpow β (2 / 5)))) +
      ((s 0 ^ 2)⁻¹ * (B₂ * Real.exp (-b₂ * Real.rpow β (2 / 5)) * e₂) +
       (s 0 ^ 2)⁻¹ * (B₃ * Real.exp (-b₃ * Real.rpow β (2 / 5)) * e₃)) ≤ _
    rw [mul_comm e₁, ← mul_add, ← mul_add, ← add_assoc]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (hDrop B₁ b₁ e₁ hB₁.le hb₁.le (Real.exp_nonneg _))
        (hDrop B₂ b₂ e₂ hB₂.le hb₂.le (Real.exp_nonneg _)))
        (hDrop B₃ b₃ e₃ hB₃.le hb₃.le (Real.exp_nonneg _))) (by positivity)
  refine ⟨S, hMember, hLow, hStopHi,
    hStop z M hPhys hCut hCausal hBounds hReal Δuv hDensity hbudget S₀ hNf hSetup
    hShape hSize hLarge hLow hHigh hGeo hPlateau hNear hDistinct hUVplateau hZero hBare
    hτ grid site W (2 * B * δ) hphase hFlow hVfin hVtrim hNorm hInv hShell
    hOuterScale.ge hOuterScale.le hpW hBall hRadius
    hVuv hβ hξ hT hy Fsupport cut r hr.ne' out rfl (hExternal S.member) hSum hChart hScalarError⟩

end TiltedIsing.Impl.Transfer
