-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionExceptionalSelectedInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionExceptionalSelectedNumerics
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeUniformFamilyMass
import Mathlib.Tactic

/-! # Exceptional omission profiles after the selected receiver floor -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
  TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The exponential reserve holds pointwise once the seed exceeds its squared-rate ceiling.
This form permits the seed floor itself to be chosen after the temperature. -/
theorem selectedOmissionExceptionalReserve_pointwise_of_scaleFloor
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (Nseed : ℕ) {η rate : ℝ}
    (hη : 0 < η) (hrate : 0 ≤ rate)
    (hSeed : (4 * rate^2 * (S.s.val / 2)) /
      (η^2 * F.D.cstar^2) ≤ (Nseed : ℝ)) :
    ∀ β : ℝ, ∀ x : S8ReceiverTuple S Nseed β,
      let d := (s8DatumOfTuple S x).toPhysicalDatum
      let sc := S.s.val / 2
      let N := (d.T.scale : ℝ)
      Real.exp (-((η / 2) * ((F.D.slice β).cstar * N))) ≤
        Real.exp (-(rate * Real.sqrt (N * sc))) := by
  intro β x
  let d := (s8DatumOfTuple S x).toPhysicalDatum
  let sc : ℝ := S.s.val / 2
  let N : ℝ := d.T.scale
  have hsc : 0 < sc := by dsimp [sc]; exact div_pos S.s.property (by norm_num)
  have hN : 0 < N := by
    dsimp [N, d]
    exact_mod_cast x.p.T.scale.2
  have hNfloor : (Nseed : ℝ) ≤ N := by
    dsimp [N, d]
    exact_mod_cast x.p.size
  have hc₀ : 0 < F.D.cstar := F.D.cstar_pos
  have hcβ : F.D.cstar ≤ (F.D.slice β).cstar := F.D.cstar_bound β x.p.hβ
  have hcβpos : 0 < (F.D.slice β).cstar := lt_of_lt_of_le hc₀ hcβ
  have hden : 0 < η^2 * F.D.cstar^2 := by positivity
  have hSeed' : 4 * rate^2 * sc ≤ (η^2 * F.D.cstar^2) * N := by
    have h := (div_le_iff₀ hden).mp (by simpa [sc] using hSeed)
    have h' : 4 * rate^2 * sc ≤
        (η^2 * F.D.cstar^2) * (Nseed : ℝ) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    calc
      _ = 4 * rate^2 * sc := by ring
      _ ≤ (η^2 * F.D.cstar^2) * (Nseed : ℝ) := h'
      _ ≤ (η^2 * F.D.cstar^2) * N :=
        mul_le_mul_of_nonneg_left hNfloor (by positivity)
  have hcSq : F.D.cstar^2 ≤ (F.D.slice β).cstar^2 := by
    nlinarith [hc₀, hcβ]
  have hSeedβ : 4 * rate^2 * sc ≤
      (η^2 * (F.D.slice β).cstar^2) * N := by
    calc
      _ ≤ (η^2 * F.D.cstar^2) * N := hSeed'
      _ ≤ (η^2 * (F.D.slice β).cstar^2) * N :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcSq (sq_nonneg η)) hN.le
  have hscaled : rate * Real.sqrt sc ≤
      (η * (F.D.slice β).cstar / 2) * Real.sqrt N := by
    have hleft : 0 ≤ rate * Real.sqrt sc := mul_nonneg hrate (Real.sqrt_nonneg _)
    have hright : 0 ≤ (η * (F.D.slice β).cstar / 2) * Real.sqrt N :=
      mul_nonneg (div_nonneg (mul_nonneg hη.le hcβpos.le) (by norm_num))
        (Real.sqrt_nonneg _)
    have hleftSq : (rate * Real.sqrt sc)^2 = rate^2 * sc := by
      rw [mul_pow, Real.sq_sqrt hsc.le]
    have hrightSq : ((η * (F.D.slice β).cstar / 2) * Real.sqrt N)^2 =
        (η^2 * (F.D.slice β).cstar^2 / 4) * N := by
      rw [mul_pow, Real.sq_sqrt hN.le]
      ring
    have hsquares : (rate * Real.sqrt sc)^2 ≤
        ((η * (F.D.slice β).cstar / 2) * Real.sqrt N)^2 := by
      rw [hleftSq, hrightSq]
      nlinarith [hSeedβ]
    nlinarith [hsquares]
  have hNroot : Real.sqrt N * Real.sqrt N = N := by
    nlinarith [Real.sq_sqrt hN.le]
  have hroot : Real.sqrt (N * sc) = Real.sqrt N * Real.sqrt sc := by
    rw [Real.sqrt_mul hN.le]
  have hExp : rate * Real.sqrt (N * sc) ≤
      (η / 2) * ((F.D.slice β).cstar * N) := by
    rw [hroot]
    calc
      rate * (Real.sqrt N * Real.sqrt sc) =
          (rate * Real.sqrt sc) * Real.sqrt N := by ring
      _ ≤ ((η * (F.D.slice β).cstar / 2) * Real.sqrt N) * Real.sqrt N :=
        mul_le_mul_of_nonneg_right hscaled (Real.sqrt_nonneg _)
      _ = (η * (F.D.slice β).cstar / 2) * N := by
        calc
          _ = (η * (F.D.slice β).cstar / 2) * (Real.sqrt N * Real.sqrt N) := by ring
          _ = _ := by rw [hNroot]
      _ = (η / 2) * ((F.D.slice β).cstar * N) := by ring
  apply Real.exp_le_exp.mpr
  nlinarith [hExp]

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    (∅ : Finset CoefficientRgEdge)

/-- The exceptional all-degree profile at one physical receiver tuple. -/
@[expose] def S8ExceptionalReceiverProfile
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (β : ℝ) (Nseed : ℕ)
    (η A t KExc δ : ℝ) (x : S8ReceiverTuple S Nseed β) : Prop :=
  let d := (s8DatumOfTuple S x).toPhysicalDatum
  ∀ n (i : Fin (n+2)),
    (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
      (∏ l : Fin (j.1+1), ENNReal.ofReal
        (Real.exp (η * vacuumTorusInputSize (j.2.val.1 l)))) *
      uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ d.hT d.G
        d.frame (S.P.O d.i d.y) d.nativeIx (S.P.cut d.i)
        d.receivingRadius i j.2) ≤
      ENNReal.ofReal (KExc * δ * (A / t)^(n+2))

/-- The exceptional denominator reserve at one physical receiver tuple. -/
@[expose] def S8ExceptionalReceiverReserve
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (β : ℝ) (Nseed : ℕ)
    (η rate : ℝ) (x : S8ReceiverTuple S Nseed β) : Prop :=
  let d := (s8DatumOfTuple S x).toPhysicalDatum
  let sc := S.s.val / 2
  let scale := (d.T.scale : ℝ)
  Real.exp (-((η / 2) * ((F.D.slice β).cstar * scale))) ≤
    Real.exp (-(rate * Real.sqrt (scale * sc)))

/-- The selected exceptional pin controls that are not supplied by the receiver geometry or
the quantitative member caps. In particular, this input carries determinant nonvanishing for
the actual chart functions later chosen by the exceptional profile consumer. -/
structure S8ExceptionalDatumPinCoreInputs
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8PhysicalDatum F P β)
    (η A δ Gline v M : ℝ) : Prop where
  rowPin : S8ExceptionalRowPinCap d A
  determinant : ∀ (chart : ∀ p : TorusFirstTreesInput d.T J[d.T], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p)), ∀ p tag,
    vacuumTorusEndpointSplitMass d.Q d.hT (P.K d.i).weights d.G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix (P.K d.i).weights d.G.twist).det‖ ≠ 0
  line : ∀ x, (∑' y,
      ENNReal.ofReal (4 * Real.exp 4) *
        (2 * vacuumTorusSelectedSupportLine d.T 0
          (uvTaggedSiteCovariance d.G d.frame (P.O d.i d.y) (P.cut d.i)
            d.receivingRadius d.G.sites 1) x y)) ≤ ENNReal.ofReal Gline
  activity : ∀ (chart : ∀ p : TorusFirstTreesInput d.T J[d.T], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p)), ∀ x,
    (∑' p : TorusFirstTreesInput d.T J[d.T],
      if x ∈ torusFirstTreesInputSupport p then
        (if p.isLeft then
          ENNReal.ofReal (Real.exp ((A * (4 * Real.exp 4)) *
            (physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length)) *
            (ENNReal.ofReal (Real.exp (η * vacuumTorusInputSize p)) *
              ENNReal.ofReal (uvUnaryTorusPatchActivity d.Q d.hT
                (P.K d.i).weights d.G.twist η M chart p))
        else 0) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
          (torusFirstTreesInputSupport p)
      else 0) ≤ ENNReal.ofReal δ

/- Complete the exceptional pin record from the selected receiver's three pin controls and the
 member-cap tuple. Geometry, weights, chart, twist, stencil, determinant, spectral mass and
the weighted carrier cap are read from that tuple and its caps. -/
theorem s8ExceptionalDatumPinInputs_of_core_and_memberCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : {x : ℝ // 0 < x}) (N : ℕ)
    (lo : ℝ) (hlo : 0 < lo)
    (C : UVSectionLongNativeFamilyMassInputs S pressure N lo hlo)
    {β : ℝ} {Nseed : ℕ} (x : S8ReceiverTuple S Nseed β)
    (Nsite : ℕ)
    (hSeed : UVSectionLongNativeSeedFloor Nsite Nseed)
    (core : S8ExceptionalDatumPinCoreInputs
      (s8DatumOfTuple S x).toPhysicalDatum (pressure.val / 16) S.s.val
        (coefficientRgMovingScale S.Cd.val S.cd.val β)
        (32 * Real.exp 4 *
          (C.Mline + 8 * ((C.Ci * 4 ^ jetMaxOrder) / (S.s.val / 2))))
        (pressure.val / 32) C.Msite)
    (hCaps : UVSectionLongNativeSiteBudget (s8DatumOfTuple S x)
        (pressure.val / 16) C.Msite (pressure.val / 4) C.Bsite ∧
      UVSectionLongNativeStencilCaps (s8DatumOfTuple S x) Nsite lo
        (pressure.val / 16) S.H.property hlo (by positivity [pressure.property]) ∧
      UVSectionLongNativeFastSampleMassCap (s8DatumOfTuple S x) C.Msite ∧
      UVSectionLongNativeFastLineData (s8DatumOfTuple S x) C.κline C.Ci C.Cg C.Mline ∧
      UVSectionLongNativeExternalRate (s8DatumOfTuple S x) ∧
      UVSectionLongNativeWeightedLegRateCap (s8DatumOfTuple S x)
        (8 * Real.sqrt 3 * S.H.val * S.κ.val) ∧
      UVSectionLongNativeFastLineNormCap (s8DatumOfTuple S x) C.κline C.Mline ∧
      (∑' z : QuotientHexVertex
          (rgPeriodLattice (s8DatumOfTuple S x).T.basis),
        uvWeightedLeg (s8DatumOfTuple S x).G (s8DatumOfTuple S x).frame
          (S.P.O (s8DatumOfTuple S x).i (s8DatumOfTuple S x).y)
          (s8DatumOfTuple S x).nativeIx (S.P.cut (s8DatumOfTuple S x).i)
          ((s8DatumOfTuple S x).receiverRadius
            (s8DatumOfTuple S x).hReceiverPoint)
          (8 * Real.sqrt 3 * S.H.val * S.κ.val) (S.s.val / 2) 1
          (fun z => uvSectionOwnerDist (s8DatumOfTuple S x).T 0 z.1) z) ≤
        ENNReal.ofReal C.legBound)
    (hDen : ENNReal.ofReal (1 / 2 : ℝ) ≤
      1 - 4 * (ENNReal.ofReal
        (32 * Real.exp 4 * (C.Mline + 8 *
          ((C.Ci * 4 ^ jetMaxOrder) / (S.s.val / 2)))) *
        ENNReal.ofReal (coefficientRgMovingScale S.Cd.val S.cd.val β) /
        ENNReal.ofReal (pressure.val / 32))) :
    S8ExceptionalDatumPinInputs (s8DatumOfTuple S x).toPhysicalDatum
      (pressure.val / 16) S.s.val S.s.val S.s.val
      (coefficientRgMovingScale S.Cd.val S.cd.val β) (2 * C.legBound / S.s.val)
      C.legBound (32 * Real.exp 4 *
        (C.Mline + 8 * ((C.Ci * 4 ^ jetMaxOrder) / (S.s.val / 2))))
      (pressure.val / 32) C.Msite ((pressure.val / 16 / 4)^2)
      (8 * Real.sqrt 3 * S.H.val * S.κ.val) := by
  classical
  let d := (s8DatumOfTuple S x).toPhysicalDatum
  rcases hCaps with ⟨hSite, hStencil, hFastSample, hFastData, _hExternal,
    _hWeightedRate, _hFastLineNorm, hCarrier⟩
  rcases hSite with ⟨siteChart, _hDeterminant, _hSiteMass⟩
  let chart : ∀ p : TorusFirstTreesInput d.T J[d.T], Bool →
      Nonempty (TorusFirstTreesInputChart (torusFirstTreesInputPattern p)) :=
    fun p tag => ⟨siteChart p tag⟩
  have hWeights : (S.P.cut (s8DatumOfTuple S x).i).cutoff.weights =
      (S.P.K (s8DatumOfTuple S x).i).weights := by
    let cut := S.P.cut (s8DatumOfTuple S x).i
    let w := (S.P.K (s8DatumOfTuple S x).i).weights
    have hw : cut.cutoff.weights = w := by
      dsimp only [cut, w]
      rw [S.P.cut_eq (s8DatumOfTuple S x).i]
      simpa only [firstParametersCutoff] using
        (S.P.weight_eq (s8DatumOfTuple S x).i).symm
    exact hw
  have hRadius : d.receivingRadius ≠ 0 := by
    rw [s8DatumOfTuple_receivingRadius]
    exact (x.signed x.h₀).1
  have hGeometry := uvSectionLongNativeGeometry_of_jointMember (s8DatumOfTuple S x)
  have hSeparation : 6 * (S.P.cut (s8DatumOfTuple S x).i).cutoff.d.val <
      ‖liquidRootPlus (S.P.cut (s8DatumOfTuple S x).i).cutoff.weights -
        liquidRootMinus (S.P.cut (s8DatumOfTuple S x).i).cutoff.weights‖ := by
    exact hGeometry.1
  have hSlow : ∀ i, physicalTorusUVIntegratedDiagonal d.G
      (S.P.O d.i d.y) 0 i ≠ 0 →
        0 < torusFirstStepActualModeCutoff (S.P.cut d.i).cutoff
          d.G.twist (d.G.grid i).2⁻¹ := by
    intro i hi
    exact hGeometry.2 i hi
  have hTwist := x.p.unit
  have hMass : (Fintype.card X[d.T] : ℝ)⁻¹ *
      (∑ χ : AddChar (HexCoord ⧸ Γ[d.T]) ℂ,
        ‖uvTaggedNativeFastSample d.G d.frame (S.P.O d.i d.y) 1 χ‖) ≤ C.Msite := by
    exact hFastSample.2
  have hη : 0 < pressure.val / 16 := by positivity [pressure.property]
  obtain ⟨_Mspec, _hMspec, _hSpec, hError⟩ :=
    uvSectionLongNativeStencilInput_of_caps (s8DatumOfTuple S x) Nsite lo
      (pressure.val / 16) S.H.property hlo hη hStencil hSeed
  have hReserve := s8ExceptionalScaleReserve_of_carrierBudget
    S.s.property S.s.property le_rfl C.hLegBound
  have hCarrier' := s8ExceptionalCarrierCap_of_weightedLeg d
    (scale := S.s.val) (a := 8 * Real.sqrt 3 * S.H.val * S.κ.val)
    (Bw := C.legBound) (by
      simpa only [d, UVSectionS8JointMemberDatum.toPhysicalDatum,
        PhysicalT3Successor.uvWeightedLeg] using hCarrier)
  refine ⟨core.rowPin, hWeights, hRadius, hSeparation, hSlow, chart,
    hTwist.1, hTwist.2.1, hTwist.2.2, ?_, S.s.property, le_rfl, S.s.property,
    hReserve.1, hReserve.2, hDen, hMass, hError, ?_,
    core.line, core.activity, hCarrier'⟩
  · positivity [pressure.property]
  · intro chart' p tag hNonzero
    exact core.determinant chart' p tag hNonzero

/-- The receiver floor and weighted carrier cap complete the exceptional pin record from
the selected per-tuple pin controls. The denominator and scale reserves are derived in this
adapter, not included in the core input. -/
theorem selectedOmissionExceptionalDatumPinInputs_afterFloor_of_core_and_memberCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : {x : ℝ // 0 < x})
    (N : ℕ) (lo : ℝ) (hlo : 0 < lo)
    (C : UVSectionLongNativeFamilyMassInputs S pressure N lo hlo)
    (hCore : ∀ᶠ β : ℝ in atTop,
      ∀ _hβ : β ∈ (F.D.slice β).betaRange,
        ∃ Npin : ℕ, ∀ Nseed : ℕ, max N Npin ≤ Nseed →
          ∀ x : S8ReceiverTuple S Nseed β,
            S8ExceptionalDatumPinCoreInputs
              (s8DatumOfTuple S x).toPhysicalDatum (pressure.val / 16)
                S.s.val (coefficientRgMovingScale S.Cd.val S.cd.val β)
                (32 * Real.exp 4 *
                  (C.Mline + 8 * ((C.Ci * 4 ^ jetMaxOrder) / (S.s.val / 2))))
                (pressure.val / 32) C.Msite) :
    ∀ᶠ β : ℝ in atTop,
      ∀ _hβ : β ∈ (F.D.slice β).betaRange,
        ∃ Nsite : ℕ, ∀ Nseed : ℕ, max N Nsite ≤ Nseed →
          ∀ x : S8ReceiverTuple S Nseed β,
            S8ExceptionalDatumPinInputs
              (s8DatumOfTuple S x).toPhysicalDatum (pressure.val / 16)
                S.s.val S.s.val S.s.val
                (coefficientRgMovingScale S.Cd.val S.cd.val β)
                (2 * C.legBound / S.s.val) C.legBound
                (32 * Real.exp 4 *
                  (C.Mline + 8 * ((C.Ci * 4 ^ jetMaxOrder) / (S.s.val / 2))))
                (pressure.val / 32) C.Msite ((pressure.val / 16 / 4)^2)
                (8 * Real.sqrt 3 * S.H.val * S.κ.val) := by
  let Gline := 32 * Real.exp 4 *
    (C.Mline + 8 * ((C.Ci * 4 ^ jetMaxOrder) / (S.s.val / 2)))
  have hv : 0 < pressure.val / 32 := by positivity [pressure.property]
  have hGline : 0 ≤ Gline := by
    dsimp [Gline]
    have hs : 0 < S.s.val / 2 := by positivity [S.s.property]
    positivity [C.hMline, C.hCi]
  have hDen := s8ExceptionalDenominatorReserve_eventually S hGline hv
  filter_upwards [C.memberCaps, hCore, hDen] with β hCapsβ hCoreβ hDenβ
  intro hβ
  rcases hCapsβ hβ with ⟨Ncap, hCap⟩
  rcases hCoreβ hβ with ⟨Npin, hCorePin⟩
  let Nsite := max Ncap Npin
  refine ⟨Nsite, ?_⟩
  intro Nseed hFloor x
  have hNFloor : N ≤ Nseed := (max_le_iff.mp hFloor).1
  have hNsiteFloor : Nsite ≤ Nseed := (max_le_iff.mp hFloor).2
  have hNcap : Ncap ≤ Nseed := le_trans (le_max_left Ncap _) hNsiteFloor
  have hNpin : Npin ≤ Nseed := le_trans (le_max_right Ncap _) hNsiteFloor
  have hCapFloor : max N Ncap ≤ Nseed := max_le_iff.mpr ⟨hNFloor, hNcap⟩
  rcases hCap Nseed hCapFloor with ⟨hSeedFloor, hAllCaps⟩
  have hCoreHere := hCorePin Nseed (max_le_iff.mpr ⟨hNFloor, hNpin⟩) x
  exact s8ExceptionalDatumPinInputs_of_core_and_memberCaps
    S pressure N lo hlo C x Ncap hSeedFloor hCoreHere (hAllCaps x) hDenβ

/-- Exceptional profile and denominator reserve on receiver tuples above a temperature-dependent
floor. The floor combines the `memberCaps` site threshold, the pin-input threshold, and the
ceiling chosen for the exceptional exponential reserve. -/
theorem selectedOmissionExceptionalProfileAndReserve_afterFloor_of_memberCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : {x : ℝ // 0 < x})
    (N : ℕ) (lo : ℝ) (hlo : 0 < lo)
    (C : UVSectionLongNativeFamilyMassInputs S pressure N lo hlo)
    {η A t rate KExc Bw Gline v a : ℝ}
    (hη : 0 < η) (hRate : 0 ≤ rate)
    (hv : 0 < v) (ha : 0 ≤ a)
    (hPins : ∀ᶠ β : ℝ in atTop,
      ∀ _hβ : β ∈ (F.D.slice β).betaRange,
        ∃ Npin : ℕ, ∀ Nseed : ℕ, max N Npin ≤ Nseed →
          ∀ x : S8ReceiverTuple S Nseed β,
            S8ExceptionalDatumPinInputs
              (s8DatumOfTuple S x).toPhysicalDatum η A t S.s.val
                (coefficientRgMovingScale S.Cd.val S.cd.val β) KExc Bw Gline v
                C.Msite ((η / 4)^2) a) :
    ∀ᶠ β : ℝ in atTop,
      ∀ _hβ : β ∈ (F.D.slice β).betaRange,
        ∃ Nsite : ℕ, ∀ Nseed : ℕ, max N Nsite ≤ Nseed →
          ∀ x : S8ReceiverTuple S Nseed β,
            S8ExceptionalReceiverProfile S β Nseed η A t KExc
              (coefficientRgMovingScale S.Cd.val S.cd.val β) x ∧
            S8ExceptionalReceiverReserve S β Nseed η rate x := by
  let Nexc : ℕ := ⌈(4 * rate^2 * (S.s.val / 2)) /
    (η^2 * F.D.cstar^2)⌉₊
  have hNexc : (4 * rate^2 * (S.s.val / 2)) /
      (η^2 * F.D.cstar^2) ≤ (Nexc : ℝ) := by
    dsimp only [Nexc]
    exact Nat.le_ceil _
  have hA₀ := s8ExceptionalStencilNumerics η hη
  have hDelta : ∀ β, 0 ≤ coefficientRgMovingScale S.Cd.val S.cd.val β :=
    s8ExceptionalMovingScale_nonneg S
  filter_upwards [C.memberCaps, hPins] with β hCapsβ hPinsβ
  intro hβ
  rcases hCapsβ hβ with ⟨Ncap, hCap⟩
  rcases hPinsβ hβ with ⟨Npin, hPin⟩
  let Nsite := max Ncap (max Npin Nexc)
  refine ⟨Nsite, ?_⟩
  intro Nseed hFloor x
  have hNFloor : N ≤ Nseed := (max_le_iff.mp hFloor).1
  have hNsiteFloor : Nsite ≤ Nseed := (max_le_iff.mp hFloor).2
  have hNcap : Ncap ≤ Nseed := le_trans (le_max_left Ncap _) hNsiteFloor
  have hNpin : Npin ≤ Nseed :=
    le_trans (le_max_left Npin Nexc) (le_trans (le_max_right Ncap _) hNsiteFloor)
  have hNexcFloor : Nexc ≤ Nseed :=
    le_trans (le_max_right Npin Nexc) (le_trans (le_max_right Ncap _) hNsiteFloor)
  have hCapFloor : max N Ncap ≤ Nseed := max_le_iff.mpr ⟨hNFloor, hNcap⟩
  rcases hCap Nseed hCapFloor with ⟨hSeedFloor, hAllCaps⟩
  have _hCapsForTuple := hAllCaps x
  have hPinFloor : max N Npin ≤ Nseed := max_le_iff.mpr ⟨hNFloor, hNpin⟩
  have hPinInputs := hPin Nseed hPinFloor x
  let d := (s8DatumOfTuple S x).toPhysicalDatum
  let δ := coefficientRgMovingScale S.Cd.val S.cd.val β
  have hProfile := uvSectionS8JointMemberExceptionalProfile_of_selectedCarrierAndPins
    S d (hDelta β) hPinInputs hA₀.1 hA₀.2 C.hMsite hv ha
  have hSeed : (4 * rate^2 * (S.s.val / 2)) /
      (η^2 * F.D.cstar^2) ≤ (Nseed : ℝ) :=
    hNexc.trans (by exact_mod_cast hNexcFloor)
  have hReserve := selectedOmissionExceptionalReserve_pointwise_of_scaleFloor
    S Nseed hη hRate hSeed β x
  unfold S8ExceptionalReceiverProfile S8ExceptionalReceiverReserve
  constructor
  · simpa only [d, δ] using hProfile
  · simpa only [d] using hReserve

/-- The after-floor exceptional profile follows from the nonnumeric selected pin contracts and
the family caps. Its profile threshold includes the site threshold, the pin threshold, and
the squared-rate ceiling, all chosen after β. -/
theorem selectedOmissionExceptionalProfileAndReserve_afterFloor_of_pinCore
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : {x : ℝ // 0 < x})
    (N : ℕ) (lo : ℝ) (hlo : 0 < lo)
    (C : UVSectionLongNativeFamilyMassInputs S pressure N lo hlo)
    {rate : ℝ} (hRate : 0 ≤ rate)
    (hCore : ∀ᶠ β : ℝ in atTop,
      ∀ _hβ : β ∈ (F.D.slice β).betaRange,
        ∃ Npin : ℕ, ∀ Nseed : ℕ, max N Npin ≤ Nseed →
          ∀ x : S8ReceiverTuple S Nseed β,
            S8ExceptionalDatumPinCoreInputs
              (s8DatumOfTuple S x).toPhysicalDatum (pressure.val / 16)
                S.s.val (coefficientRgMovingScale S.Cd.val S.cd.val β)
                (32 * Real.exp 4 *
                  (C.Mline + 8 * ((C.Ci * 4 ^ jetMaxOrder) / (S.s.val / 2))))
                (pressure.val / 32) C.Msite) :
    ∀ᶠ β : ℝ in atTop,
      ∀ _hβ : β ∈ (F.D.slice β).betaRange,
        ∃ Nsite : ℕ, ∀ Nseed : ℕ, max N Nsite ≤ Nseed →
          ∀ x : S8ReceiverTuple S Nseed β,
            S8ExceptionalReceiverProfile S β Nseed (pressure.val / 16)
              S.s.val S.s.val (2 * C.legBound / S.s.val)
              (coefficientRgMovingScale S.Cd.val S.cd.val β) x ∧
            S8ExceptionalReceiverReserve S β Nseed (pressure.val / 16) rate x := by
  have hPins := selectedOmissionExceptionalDatumPinInputs_afterFloor_of_core_and_memberCaps
    S pressure N lo hlo C hCore
  have hη : 0 < pressure.val / 16 := by positivity [pressure.property]
  have hv : 0 < pressure.val / 32 := by positivity [pressure.property]
  have ha : 0 ≤ 8 * Real.sqrt 3 * S.H.val * S.κ.val :=
    (s8ExceptionalSelectedPressureRates S pressure).2
  exact selectedOmissionExceptionalProfileAndReserve_afterFloor_of_memberCaps
    S pressure N lo hlo C hη hRate hv ha hPins

end TiltedIsing.Impl.RG.Packet3
