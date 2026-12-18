-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionSelectedOmissionProfileAtReserves
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeFamilyTransfer
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeCarrierLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceLongNativeCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceFinal
public import TiltedIsing.External.FreeLiquidLawExistence
public import TiltedIsing.External.HoneycombTorusParitySign
import Mathlib.Tactic

/-! # The selected omission carrier profile from family inputs -/

public section

open Classical Filter TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal NNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

private theorem s8CarrierProfile_of_rootDenominatorSmall
    {ι : Type} (profile : ι → ℝ≥0∞) {E B δ L v Bw : ℝ}
    (hE : 0 ≤ E) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hv : 0 < v) (hBw : 0 ≤ Bw)
    (hSmall : 4 * (L * (E * B) / v) * δ ≤ 1 / 2)
    (hRoot : ∀ i, profile i ≤
      ((ENNReal.ofReal E * ENNReal.ofReal (B * δ)) /
        (1 - 4 * (ENNReal.ofReal L *
          (ENNReal.ofReal E * ENNReal.ofReal (B * δ)) / ENNReal.ofReal v))) *
        ENNReal.ofReal Bw) :
    ∀ i, profile i ≤ ENNReal.ofReal (2 * E * B * Bw * δ) := by
  have hFactorEq :
      4 * ((ENNReal.ofReal L * (ENNReal.ofReal E * ENNReal.ofReal (B * δ))) /
        ENNReal.ofReal v) = ENNReal.ofReal (4 * (L * (E * B) / v) * δ) := by
    rw [← ENNReal.ofReal_mul hE, ← ENNReal.ofReal_mul hL,
      ← ENNReal.ofReal_div_of_pos hv,
      show (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    ring
  have hDenSmall :
      4 * ((ENNReal.ofReal L * (ENNReal.ofReal E * ENNReal.ofReal (B * δ))) /
        ENNReal.ofReal v) ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [hFactorEq]
    exact ENNReal.ofReal_le_ofReal hSmall
  have hDen : ENNReal.ofReal (1 / 2 : ℝ) ≤
      1 - 4 * ((ENNReal.ofReal L * (ENNReal.ofReal E * ENNReal.ofReal (B * δ))) /
        ENNReal.ofReal v) := by
    calc
      _ = 1 - ENNReal.ofReal (1 / 2 : ℝ) := by
        calc
          _ = ENNReal.ofReal (1 - (1 / 2 : ℝ)) := by congr 1 <;> norm_num
          _ = ENNReal.ofReal 1 - ENNReal.ofReal (1 / 2) :=
            ENNReal.ofReal_sub 1 (q := (1 / 2 : ℝ)) (by norm_num)
          _ = _ := by simp
      _ ≤ _ := by
        have hXleOne := hDenSmall.trans
          (by norm_num : ENNReal.ofReal (1 / 2 : ℝ) ≤ 1)
        exact (ENNReal.sub_le_sub_iff_left hXleOne (by simp)).2 hDenSmall
  have hhalfInv : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hDiv :
      (ENNReal.ofReal E * ENNReal.ofReal (B * δ)) /
        (1 - 4 * (ENNReal.ofReal L *
          (ENNReal.ofReal E * ENNReal.ofReal (B * δ)) / ENNReal.ofReal v)) ≤
      2 * (ENNReal.ofReal E * ENNReal.ofReal (B * δ)) := by
    calc
      _ ≤ (ENNReal.ofReal E * ENNReal.ofReal (B * δ)) /
          ENNReal.ofReal (1 / 2 : ℝ) := ENNReal.div_le_div_left hDen _
      _ = _ := by rw [div_eq_mul_inv, hhalfInv, inv_inv]; ac_rfl
  have hProduct :
      (2 * (ENNReal.ofReal E * ENNReal.ofReal (B * δ))) * ENNReal.ofReal Bw =
        ENNReal.ofReal (2 * E * B * Bw * δ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul hE,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * (E * (B * δ)))]
    congr 1
    ring
  intro i
  calc
    _ ≤ ((ENNReal.ofReal E * ENNReal.ofReal (B * δ)) /
        (1 - 4 * (ENNReal.ofReal L *
          (ENNReal.ofReal E * ENNReal.ofReal (B * δ)) / ENNReal.ofReal v))) *
        ENNReal.ofReal Bw := hRoot i
    _ ≤ (2 * (ENNReal.ofReal E * ENNReal.ofReal (B * δ))) * ENNReal.ofReal Bw :=
      mul_le_mul' hDiv le_rfl
    _ = ENNReal.ofReal (2 * E * B * Bw * δ) := hProduct

private theorem s8SelectedCarrierProfileAtDatum_of_familyInputs
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : {x : ℝ // 0 < x})
    (N : ℕ) (lo : ℝ) (hlo : 0 < lo)
    (C : UVSectionLongNativeFamilyMassInputs S pressure N lo hlo)
    {β : ℝ} {Nseed Nsite : ℕ}
    (d₀ : UVSectionS8JointMemberDatum F S.P β Nseed S.H.val S.floorRate.val
      S.Cd.val S.cd.val S.Y S.κ.val S.κ.val S.decay.val S.ρ S.radius.val S.amp.val S.cm.val)
    (hSeed : UVSectionLongNativeSeedFloor Nsite Nseed)
    (hSite : UVSectionLongNativeSiteBudget d₀ (pressure.val / 16) C.Msite
      (pressure.val / 4) C.Bsite)
    (hStencil : UVSectionLongNativeStencilCaps d₀ Nsite lo (pressure.val / 16)
      S.H.property hlo (by positivity [pressure.property]))
    (hFastSample : UVSectionLongNativeFastSampleMassCap d₀ C.Msite)
    (hFastData : UVSectionLongNativeFastLineData d₀ C.κline C.Ci C.Cg C.Mline)
    (hExternal : UVSectionLongNativeExternalRate d₀)
    (hWeightedRate : UVSectionLongNativeWeightedLegRateCap d₀
      (8 * Real.sqrt 3 * S.H.val * S.κ.val))
    (hFastLineNorm : UVSectionLongNativeFastLineNormCap d₀ C.κline C.Mline)
    (hLeg : (∑' z : QuotientHexVertex (rgPeriodLattice d₀.T.basis),
      uvWeightedLeg d₀.G d₀.frame (S.P.O d₀.i d₀.y) d₀.nativeIx
        (S.P.cut d₀.i) (d₀.receiverRadius d₀.hReceiverPoint)
        (8 * Real.sqrt 3 * S.H.val * S.κ.val) (S.s.val / 2) 1
        (fun z => uvSectionOwnerDist d₀.T 0 z.1) z) ≤ ENNReal.ofReal C.legBound)
    (hSmall : 4 * ((32 * Real.exp 4 *
        (C.Mline + 8 * ((C.Ci * 4 ^ jetMaxOrder) / (S.s.val / 2))) *
        (Real.exp (((8 * Real.sqrt 3 * S.H.val * S.κ.val)^2 * (S.s.val / 2) /
          (2 * (pressure.val / 16)))) * C.Bsite) /
        (pressure.val / 32)) * coefficientRgMovingScale S.Cd.val S.cd.val β) ≤ 1 / 2) :
    ∀ slot : (∀ j : Σ k : ℕ, UVSmallTupleCarrier (F.D.slice β) d₀.T k,
        Fin j.2.2.val.degree),
      uvSectionNativeOmissionCarrierProfile β d₀.toPhysicalDatum.ξ
        d₀.toPhysicalDatum.hT d₀.toPhysicalDatum.G d₀.toPhysicalDatum.nativeIx
        (S.P.cut d₀.i) (d₀.toPhysicalDatum.receivingRadius)
        (4 * S.ρ * Real.sqrt (S.s.val / 2) * C.extBound)
        (2 * S.κ.val * Real.sqrt (48 * S.H.val ^ 2)) (S.s.val / 2) 0
        d₀.toPhysicalDatum.frame (S.P.O d₀.i d₀.y) slot
        (ENNReal.ofReal
          ((2 * Real.exp (((8 * Real.sqrt 3 * S.H.val * S.κ.val)^2 * (S.s.val / 2) /
            (2 * (pressure.val / 16)))) * C.Bsite * C.legBound) *
            coefficientRgMovingScale S.Cd.val S.cd.val β)) := by
  classical
  let d := d₀.toPhysicalDatum
  let a : ℝ := 8 * Real.sqrt 3 * S.H.val * S.κ.val
  let sc : ℝ := S.s.val / 2
  let η : ℝ := pressure.val / 16
  let v : ℝ := pressure.val / 32
  let siteRate : ℝ := pressure.val / 4
  let Lfast : ℝ := C.Mline + 8 * ((C.Ci * 4 ^ jetMaxOrder) / sc)
  let E : ℝ := Real.exp (a ^ 2 * sc / (2 * η))
  let δ : ℝ := coefficientRgMovingScale S.Cd.val S.cd.val β
  have hH : 0 < S.H.val := S.H.property
  have hsc : 0 < sc := by dsimp [sc]; exact half_pos S.s.property
  have hη : 0 < η := by dsimp [η]; positivity [pressure.property]
  have hv : 0 < v := by dsimp [v]; positivity [pressure.property]
  have ha : 0 ≤ a := by dsimp [a]; positivity [S.H.property, S.κ.property]
  have hδ : 0 ≤ δ := by
    change 0 ≤ S.Cd.val * Real.exp (-S.cd.val * Real.rpow β (2 / 5 : ℝ))
    exact mul_nonneg S.Cd.property.le (Real.exp_nonneg _)
  have hRate : a ≤ S.floorRate.val := by
    dsimp [a]
    exact C.hRate
  have hFastRate : Real.rpow 2 (1 / 4 : ℝ) * a ≤ C.κline := by
    dsimp [a]
    exact C.hFastRate
  obtain ⟨chart, Mspec, A₀, _Lfast', Bw, hMspec, hA₀, hA₀η,
      _hspec, hstencil, hdet, hsiteMarkov, _hfastMarkov, hBw⟩ :=
    uvSectionLongNativeSelectedMarkovInputs_withSmallness_of_contracts d₀ η C.Msite
      siteRate C.Bsite Nsite lo hH hlo hη hSite hSeed S.longNativeChartCaps hStencil
      ha hRate hFastRate hFastData hExternal hWeightedRate
  have hFastDataOrig := hFastData
  have hFastCap := uvSectionLongNativeFastLine_of_selectedData d₀ hFastRate hFastDataOrig
  have hFastCap' :
      firstStepTorusWeightedNorm Γ[d₀.T] (a * Real.sqrt sc)
        (fun q => (Fintype.card X[d₀.T] : ℂ)⁻¹ *
          ∑ χ : AddChar (HexCoord ⧸ Γ[d₀.T]) ℂ,
            uvTaggedNativeFastSample d₀.G d₀.frame (S.P.O d₀.i d₀.y) 1 χ * χ (-q)) ≤
        Lfast := by
    change firstStepPlanarWeightedNorm
        ((C.κline / Real.sqrt (Real.sqrt 2)) * Real.sqrt (S.s.val / 2))
        (dressedSourceFastSpatialMatrixElement d₀.frame.family d₀.frame.member) ≤ C.Mline at hFastLineNorm
    have hline := add_le_add_right hFastLineNorm
      (8 * ((C.Ci * 4 ^ jetMaxOrder) / (S.s.val / 2)))
    have hline' :
        firstStepPlanarWeightedNorm
          ((C.κline / Real.sqrt (Real.sqrt 2)) * Real.sqrt (S.s.val / 2))
          (dressedSourceFastSpatialMatrixElement d₀.frame.family d₀.frame.member) +
          8 * ((C.Ci * 4 ^ jetMaxOrder) / (S.s.val / 2)) ≤ Lfast := by
      simpa only [Lfast, add_comm] using hline
    simpa only [a, sc, Lfast] using hFastCap.trans hline'
  have hsepSlow := uvSectionLongNativeGeometry_of_jointMember d₀
  rcases hsepSlow with ⟨hsep, hslow⟩
  have hcutWeight : (S.P.cut d₀.i).cutoff.weights = (S.P.K d₀.i).weights := by
    rw [S.P.cut_eq d₀.i]
    simpa only [firstParametersCutoff] using (S.P.weight_eq d₀.i).symm
  have hReserve : UVSectionLongNativeChartReserve (s := S.s) S.ρ η v siteRate C.extBound := by
    simpa only [UVSectionLongNativeChartReserve, η, v, siteRate] using C.hReserve
  have hRootReserve : η + 2 * ((S.ρ * Real.sqrt sc * (4 * C.extBound)) *
      (4 * Real.exp 4)) + 2 * v ≤ siteRate := by
    have h := C.hReserve
    simp only [UVSectionLongNativeChartReserve] at h
    convert h using 1 <;> dsimp [sc, η, v, siteRate] <;> ring_nf
  let leg : QuotientHexVertex (rgPeriodLattice d₀.T.basis) → ℝ≥0∞ := fun z =>
    uvWeightedLeg d₀.G d₀.frame (S.P.O d₀.i d₀.y) d₀.nativeIx (S.P.cut d₀.i)
      (d₀.receiverRadius d₀.hReceiverPoint) a sc 1
      (fun z => uvSectionOwnerDist d₀.T 0 z.1) z
  let tRoot : ℝ := 4 * S.ρ * Real.sqrt sc * C.extBound
  have htRoot : 0 < tRoot := by
    dsimp [tRoot]
    positivity [S.rho, hsc, C.hExt]
  have htRootNonneg : 0 ≤ tRoot := htRoot.le
  have htRootFactor : tRoot = S.ρ * Real.sqrt sc * (4 * C.extBound) := by
    dsimp [tRoot]
    ring
  have hRootReserve' : η + 2 * (tRoot * (4 * Real.exp 4)) + 2 * v ≤ siteRate := by
    rw [htRootFactor]
    exact hRootReserve
  have hrootRaw := uvTaggedNative_rootProfile_le_of_quotientMass_and_incidentCap_allDegrees_leg
    (η := η) (A₀ := A₀) (M := C.Msite) (s := sc) (t := tRoot) (sMax := sc)
    (a := a) (v := v) (rate := siteRate) (Lfast := Lfast)
    d₀.Q d₀.hT d₀.G (S.P.cut d₀.i) d₀.frame (S.P.O d₀.i d₀.y) (S.P.K d₀.i).weights
    hcutWeight d₀.toPhysicalDatum.receivingRadius d₀.hReceiverNonzero hsep 1 hslow
    (∅ : Finset CoefficientRgEdge) chart d₀.hGridUnit.1 d₀.hGridUnit.2.1 d₀.hGridUnit.2.2
    hη hA₀ hA₀η (hFastSample.1) hsc.le htRootNonneg le_rfl ha hv hRootReserve'
    leg (ENNReal.ofReal (C.Bsite * δ)) hFastSample.2 hstencil hdet hFastCap' hsiteMarkov
  let profile : (∀ j : Σ k : ℕ, UVSmallTupleCarrier (F.D.slice β) d₀.T k,
      Fin j.2.2.val.degree) → ℝ≥0∞ := fun slot =>
    ∑' j : Σ k : ℕ, UVSmallTupleCarrier (F.D.slice β) d₀.T k,
      ((ENNReal.ofReal (tRoot ^ j.2.2.val.degree) * ENNReal.ofReal (Real.exp
        (a * Real.sqrt (sc * j.2.2.val.regularLength (F.D.slice β) d₀.hT j.2.1)))) *
        ‖physicalT3OuterAllocatedBBFFactor (F.D.slice β) β d₀.ξ.val d₀.hT
          (S.P.cut d₀.i) d₀.G.twist
          (physicalTorusUVEffectiveSiteCovariance d₀.G d₀.frame (S.P.O d₀.i d₀.y)
            (S.P.cut d₀.i) d₀.toPhysicalDatum.receivingRadius d₀.G.sites 0)
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
          (j.2.2.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ) *
        leg (j.2.2.val.emitter (slot j)).2
  have hRoot : ∀ slot, profile slot ≤
      ((ENNReal.ofReal E * ENNReal.ofReal (C.Bsite * δ)) /
        (1 - 4 * (ENNReal.ofReal (32 * Real.exp 4 * Lfast) *
          (ENNReal.ofReal E * ENNReal.ofReal (C.Bsite * δ)) / ENNReal.ofReal v))) *
        ENNReal.ofReal C.legBound := by
    intro slot
    have hroot := hrootRaw slot
    have hcov := (uvTaggedImageData_one d₀.G d₀.frame (S.P.O d₀.i d₀.y)
      (S.P.cut d₀.i) d₀.toPhysicalDatum.receivingRadius d₀.G.sites).1
    rw [hcov] at hroot
    have hLeg' : (∑' z : QuotientHexVertex (rgPeriodLattice d₀.T.basis), leg z) ≤
        ENNReal.ofReal C.legBound := by
      simpa only [leg, a, sc, uvSectionOwnerDist] using hLeg
    have hroot' := hroot.trans (mul_le_mul' le_rfl hLeg')
    simpa only [profile, tRoot, sc, a, E, η, v, Lfast, δ, leg,
      uvSectionOwnerDist] using hroot'
  have hDsmall : 4 * ((32 * Real.exp 4 * Lfast) * (E * C.Bsite) / v) * δ ≤ 1 / 2 := by
    convert hSmall using 1 <;> simp only [a, sc, η, v, Lfast, E, δ] <;> ring
  have hRootBound : ∀ slot, profile slot ≤ ENNReal.ofReal (2 * E * C.Bsite * C.legBound * δ) :=
    s8CarrierProfile_of_rootDenominatorSmall profile (Real.exp_nonneg _) C.hBsite.le hδ
      (by dsimp [Lfast]; positivity [C.hMline, C.hCi, hsc]) hv C.hLegBound hDsmall hRoot
  have hKroot :
      2 * E * C.Bsite * C.legBound =
        2 * Real.exp (((8 * Real.sqrt 3 * S.H.val * S.κ.val)^2 * sc /
          (2 * (pressure.val / 16)))) * C.Bsite * C.legBound := by
    dsimp only [E, a, η, sc] <;> ring_nf
  have hcoeff : 2 * E * C.Bsite * C.legBound * δ =
      (2 * Real.exp (((8 * Real.sqrt 3 * S.H.val * S.κ.val)^2 * sc /
        (2 * (pressure.val / 16)))) * C.Bsite * C.legBound) * δ := by
    rw [hKroot] <;> ring_nf
  have hscale : 2 * S.κ.val * Real.sqrt (48 * S.H.val ^ 2) = a := by
    have hroot : Real.sqrt (48 * S.H.val ^ 2) = 4 * Real.sqrt 3 * S.H.val := by
      rw [show (48 : ℝ) * S.H.val ^ 2 = 3 * (4 * S.H.val)^2 by ring,
        Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
          (le_of_lt S.H.property))]
      ring
    rw [hroot]
    dsimp [a]
    ring
  intro slot
  have hresult := hRootBound slot
  have hProfileEq : profile slot =
      (∑' j : Σ k : ℕ, UVSmallTupleCarrier (F.D.slice β) d₀.T k,
        (uvSlottedLongCarrierBaseMass β d₀.ξ.val d₀.hT d₀.G d₀.nativeIx
          (S.P.cut d₀.i) d₀.toPhysicalDatum.receivingRadius tRoot d₀.frame
          (S.P.O d₀.i d₀.y) slot j * ENNReal.ofReal (Real.exp
            (a * Real.sqrt (sc * j.2.2.val.regularLength (F.D.slice β) d₀.hT j.2.1)))) *
          ENNReal.ofReal (Real.exp (a * Real.sqrt (sc *
            (uvSectionOwnerDist d₀.T 0 (j.2.2.val.emitter (slot j)).2.1 + 1))))) := by
    dsimp only [profile]
    apply tsum_congr
    intro j
    dsimp [uvSlottedLongCarrierBaseMass, uvWeightedLeg, leg]
    ac_rfl
  have hProfileEq' := hProfileEq
  simp only [tRoot, sc, UVSectionS8JointMemberDatum.toPhysicalDatum_receivingRadius]
    at hProfileEq'
  rw [hcoeff] at hresult
  unfold uvSectionNativeOmissionCarrierProfile
  simp only [UVSectionS8JointMemberDatum.toPhysicalDatum]
  rw [hscale]
  exact hProfileEq' ▸ hresult

theorem uvSectionS8SelectedCarrierProfileAfterFloor_of_familyInputs
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {hL : FreeLiquidLawExistenceInput} {hP : HoneycombTorusParitySignInput}
    (S : S8Selection F W) (pressure : {x : ℝ // 0 < x})
    (N : ℕ) (lo : ℝ) (hlo : 0 < lo)
    (_hGuards : S8SelectedReceiverGuards S pressure)
    (_hStopped : S8SelectedStoppedPreflight S hL hP pressure lo hlo)
    (_hReceiver : S8NativeSectionReceiver S N)
    (_hSite : S8SelectedSiteBudgetWithStencil S pressure N lo hlo)
    (_hSelectedCaps : S8SelectedLongNativeCaps S pressure.val)
    (C : UVSectionLongNativeFamilyMassInputs S pressure N lo hlo)
    (Abar : ℝ) (hAbar : 0 < Abar)
    (hRatio : (S.ρ * Real.sqrt (S.s.val / 2)) *
      (Abar / (4 * S.ρ * Real.sqrt (S.s.val / 2) * C.extBound)) < 1) :
    ∃ (budget : ℝ≥0) (Kroot tRoot : ℝ) (Nsite : ℝ → ℕ),
      (budget : ℝ) = uvSectionS8LongNativeFamilyBudget S pressure N lo hlo C ∧
      Kroot = 4 * C.extBound * (S.s.val / 2)^2 * (budget : ℝ) ∧
      tRoot = 4 * S.ρ * Real.sqrt (S.s.val / 2) * C.extBound ∧
      0 ≤ Kroot ∧ 0 < tRoot ∧
      (S.ρ * Real.sqrt (S.s.val / 2)) * (Abar / tRoot) < 1 ∧
      ∀ᶠ β : ℝ in Filter.atTop,
        ∀ Nseed : ℕ, max N (Nsite β) ≤ Nseed →
          ∀ x : S8ReceiverTuple S Nseed β,
            ∀ slot : (∀ j : Σ k : ℕ,
                UVSmallTupleCarrier (F.D.slice β) (s8DatumOfTuple S x).T k,
                Fin j.2.2.val.degree),
              uvSectionNativeOmissionCarrierProfile β
                (s8DatumOfTuple S x).toPhysicalDatum.ξ
                (s8DatumOfTuple S x).toPhysicalDatum.hT
                (s8DatumOfTuple S x).toPhysicalDatum.G
                (s8DatumOfTuple S x).toPhysicalDatum.nativeIx
                (S.P.cut (s8DatumOfTuple S x).i)
                (s8DatumOfTuple S x).toPhysicalDatum.receivingRadius tRoot
                (2 * S.κ.val * Real.sqrt (48 * S.H.val ^ 2)) (S.s.val / 2) 0
                (s8DatumOfTuple S x).toPhysicalDatum.frame
                (S.P.O (s8DatumOfTuple S x).i (s8DatumOfTuple S x).y) slot
                (ENNReal.ofReal
                  (Kroot * coefficientRgMovingScale S.Cd.val S.cd.val β)) := by
  classical
  obtain ⟨budget, hBudget, hMass⟩ :=
    uvSectionS8AllOrdersCarrierMassAfterFloor_of_familyInputs S pressure N lo hlo C
  let a : ℝ := 8 * Real.sqrt 3 * S.H.val * S.κ.val
  let sc : ℝ := S.s.val / 2
  let η : ℝ := pressure.val / 16
  let v : ℝ := pressure.val / 32
  let Lfast : ℝ := C.Mline + 8 * ((C.Ci * 4 ^ jetMaxOrder) / sc)
  let E : ℝ := Real.exp (a ^ 2 * sc / (2 * η))
  let δ : ℝ → ℝ := coefficientRgMovingScale S.Cd.val S.cd.val
  have hSmall : ∀ᶠ β : ℝ in Filter.atTop,
      4 * ((32 * Real.exp 4 * Lfast) * (E * C.Bsite) / v) * δ β ≤ 1 / 2 := by
    have hD : 0 ≤ 4 * ((32 * Real.exp 4 * Lfast) * (E * C.Bsite) / v) := by
      dsimp [Lfast, E, v]
      positivity [C.hMline, C.hCi, C.hBsite, pressure.property, S.s.property]
    have hlim : Tendsto
        (fun β : ℝ => 4 * ((32 * Real.exp 4 * Lfast) * (E * C.Bsite) / v) * δ β)
        atTop (𝓝 0) := by
      simpa only [δ, coefficientRgMovingScale, mul_zero] using
        (firstBulkRate_tendsto_zero S.Cd.val S.cd.val S.cd.property).const_mul
          (4 * ((32 * Real.exp 4 * Lfast) * (E * C.Bsite) / v))
    filter_upwards [((tendsto_order.1 hlim).2 _ (by norm_num : (0 : ℝ) < 1 / 2))]
      with β hβ
    exact le_of_lt hβ
  have hCaps : ∀ᶠ β : ℝ in Filter.atTop,
      ∀ hβ : β ∈ (F.D.slice β).betaRange,
        ∃ Nsite : ℕ, ∀ Nseed : ℕ, max N Nsite ≤ Nseed →
          UVSectionLongNativeSeedFloor Nsite Nseed ∧
          ∀ x : S8ReceiverTuple S Nseed β,
            UVSectionLongNativeSiteBudget (s8DatumOfTuple S x)
              (pressure.val / 16) C.Msite (pressure.val / 4) C.Bsite ∧
            UVSectionLongNativeStencilCaps (s8DatumOfTuple S x) Nsite lo
              (pressure.val / 16) S.H.property hlo (by positivity [pressure.property]) ∧
            UVSectionLongNativeFastSampleMassCap (s8DatumOfTuple S x) C.Msite ∧
            UVSectionLongNativeFastLineData (s8DatumOfTuple S x)
              C.κline C.Ci C.Cg C.Mline ∧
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
              ENNReal.ofReal C.legBound := by
    exact C.memberCaps
  let CapsFloor (β : ℝ) (n : ℕ) : Prop :=
    ∀ hβ : β ∈ (F.D.slice β).betaRange,
      ∀ Nseed : ℕ, max N n ≤ Nseed →
        UVSectionLongNativeSeedFloor n Nseed ∧
          ∀ x : S8ReceiverTuple S Nseed β,
            UVSectionLongNativeSiteBudget (s8DatumOfTuple S x)
              (pressure.val / 16) C.Msite (pressure.val / 4) C.Bsite ∧
            UVSectionLongNativeStencilCaps (s8DatumOfTuple S x) n lo
              (pressure.val / 16) S.H.property hlo (by positivity [pressure.property]) ∧
            UVSectionLongNativeFastSampleMassCap (s8DatumOfTuple S x) C.Msite ∧
            UVSectionLongNativeFastLineData (s8DatumOfTuple S x)
              C.κline C.Ci C.Cg C.Mline ∧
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
              ENNReal.ofReal C.legBound
  let MassFloor (β : ℝ) (n : ℕ) : Prop :=
    ∀ hβ : β ∈ (F.D.slice β).betaRange,
      ∀ Nseed : ℕ, max N n ≤ Nseed →
        ∀ x : S8ReceiverTuple S Nseed β, ∀ t : ℕ × Finset HexVertex,
          (∑' k : ℕ, ∑' j : FiniteVolumeJetIndex
              Γ[(s8DatumOfTuple S x).T],
            ENNReal.ofReal
              (finiteVolumeJetChartWeight Γ[(s8DatumOfTuple S x).T]
                S.κ.val S.ρ (S.s.val / 2) j *
                ‖uvSectionS8AllOrdersCarrierAt
                  (s8DatumOfTuple S x).toPhysicalDatum t k j‖)) ≤
          ENNReal.ofReal
            ((budget : ℝ) * coefficientRgMovingScale S.Cd.val S.cd.val β *
              Real.exp (-((8 * Real.sqrt 3 * S.H.val * S.κ.val /
                (2 * Real.sqrt (24 * S.H.val))) *
                Real.sqrt ((s8DatumOfTuple S x).T.scale * (S.s.val / 2)))))
  have hCapsFloor : ∀ᶠ β : ℝ in Filter.atTop, ∃ n, CapsFloor β n := by
    filter_upwards [hCaps] with β hβCaps
    by_cases hrange : ∃ hβ : β ∈ (F.D.slice β).betaRange, True
    · let hβ : β ∈ (F.D.slice β).betaRange := Classical.choose hrange
      obtain ⟨n, hn⟩ := hβCaps hβ
      refine ⟨n, ?_⟩
      intro hβ' Nseed hseed
      have heq : hβ' = hβ := Subsingleton.elim _ _
      subst hβ'
      obtain ⟨hFloor, hAll⟩ := hn Nseed hseed
      refine ⟨hFloor, ?_⟩
      intro x
      simpa only [CapsFloor] using hAll x
    · refine ⟨0, ?_⟩
      intro hβ
      exact (hrange ⟨hβ, trivial⟩).elim
  have hMassFloor : ∀ᶠ β : ℝ in Filter.atTop, ∃ n, MassFloor β n := by
    filter_upwards [hMass] with β hβMass
    by_cases hrange : ∃ hβ : β ∈ (F.D.slice β).betaRange, True
    · let hβ : β ∈ (F.D.slice β).betaRange := Classical.choose hrange
      obtain ⟨n, hn⟩ := hβMass hβ
      refine ⟨n, ?_⟩
      intro hβ' Nseed hseed x t
      have heq : hβ' = hβ := Subsingleton.elim _ _
      subst hβ'
      exact hn Nseed hseed x t
    · refine ⟨0, ?_⟩
      intro hβ
      exact (hrange ⟨hβ, trivial⟩).elim
  let JointFloor (β : ℝ) (n : ℕ) : Prop :=
    ∃ nCaps nMass, n = max nCaps nMass ∧
      CapsFloor β nCaps ∧ MassFloor β nMass
  have hJointFloor : ∀ᶠ β : ℝ in Filter.atTop, ∃ n, JointFloor β n := by
    filter_upwards [hCapsFloor, hMassFloor] with β hCapsβ hMassβ
    obtain ⟨nCaps, hnCaps⟩ := hCapsβ
    obtain ⟨nMass, hnMass⟩ := hMassβ
    exact ⟨max nCaps nMass, nCaps, nMass, rfl, hnCaps, hnMass⟩
  let Nsite : ℝ → ℕ := fun β =>
    if h : ∃ n, JointFloor β n then Classical.choose h else 0
  have hNsite : ∀ᶠ β : ℝ in Filter.atTop, JointFloor β (Nsite β) := by
    filter_upwards [hJointFloor] with β hβ
    dsimp [Nsite]
    rw [dif_pos hβ]
    exact Classical.choose_spec hβ
  let Kroot : ℝ := 4 * C.extBound * sc^2 * (budget : ℝ)
  let tRoot : ℝ := 4 * S.ρ * Real.sqrt sc * C.extBound
  have hBudgetEq :
      Kroot = 2 * E * C.Bsite * C.legBound := by
    dsimp [Kroot, uvSectionS8LongNativeFamilyBudget] at hBudget ⊢
    dsimp [sc, E, a, η]
    rw [hBudget]
    field_simp [ne_of_gt S.s.property, ne_of_gt C.hExt]
  have hKroot : 0 ≤ Kroot := by
    rw [hBudgetEq]
    positivity [C.hBsite, C.hLegBound]
  have htRoot : 0 < tRoot := by
    dsimp [tRoot, sc]
    positivity [S.rho, S.s.property, C.hExt]
  have hRatio' : (S.ρ * Real.sqrt sc) * (Abar / tRoot) < 1 := by
    simpa only [tRoot, sc] using hRatio
  refine ⟨budget, Kroot, tRoot, Nsite, hBudget, ?_, rfl, hKroot, htRoot, ?_, ?_⟩
  · rfl
  · simpa only [sc, tRoot] using hRatio'
  · filter_upwards [hNsite, hSmall] with β hFloor hSmallβ
    intro Nseed hseed x
    rcases hFloor with ⟨nCaps, nMass, hnJoint, hCapsAtFloor, hMassAtFloor⟩
    have hseedJoint : max nCaps nMass ≤ Nseed := by
      rw [← hnJoint]
      exact le_trans (Nat.le_max_right N (Nsite β)) hseed
    have hseedMax : max N (max nCaps nMass) ≤ Nseed := by
      rw [← hnJoint]
      exact hseed
    have hseedCaps : max N nCaps ≤ Nseed := by
      have hle : max N nCaps ≤ max N (max nCaps nMass) := by
        apply max_le
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
      exact le_trans hle hseedMax
    have hseedMass : max N nMass ≤ Nseed := by
      have hle : max N nMass ≤ max N (max nCaps nMass) := by
        apply max_le
        · exact le_max_left _ _
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      exact le_trans hle hseedMax
    rcases hCapsAtFloor x.p.hβ Nseed hseedCaps with ⟨hSeedCaps, hCapsFor⟩
    have hSeed : UVSectionLongNativeSeedFloor (Nsite β) Nseed := by
      change Nsite β ≤ Nseed
      rw [hnJoint]
      exact hseedJoint
    have _hMassAtDatum := hMassAtFloor x.p.hβ Nseed hseedMass x (0, ∅)
    rcases hCapsFor x with ⟨hSite, hStencil, hFastSample, hFastData,
      hExternal, hWeightedRate, hFastLineNorm, hLeg⟩
    have hStencilJoint :
        UVSectionLongNativeStencilCaps (s8DatumOfTuple S x) (Nsite β) lo
          (pressure.val / 16) S.H.property hlo (by positivity [pressure.property]) := by
      rcases hStencil with ⟨hStencilCap, hStencilSize⟩
      refine ⟨hStencilCap, ?_⟩
      have hN : (nCaps : ℝ) ≤ (Nsite β : ℝ) := by
        exact_mod_cast (by rw [hnJoint]; exact Nat.le_max_left _ _)
      exact hStencilSize.trans
        (mul_le_mul_of_nonneg_right hN (by positivity [S.s.property]))
    have hProfile := s8SelectedCarrierProfileAtDatum_of_familyInputs S pressure N lo hlo C
      (s8DatumOfTuple S x) hSeed hSite hStencilJoint hFastSample hFastData hExternal
      hWeightedRate hFastLineNorm hLeg (by
        convert hSmallβ using 1 <;> simp only [Lfast, E, v, δ] <;> ring)
    have hKrootEq : Kroot = 2 * Real.exp
        (((8 * Real.sqrt 3 * S.H.val * S.κ.val)^2 * sc /
          (2 * (pressure.val / 16)))) * C.Bsite * C.legBound := by
      rw [hBudgetEq]
    have hscale :
        2 * S.κ.val * Real.sqrt (48 * S.H.val ^ 2) =
          8 * Real.sqrt 3 * S.H.val * S.κ.val := by
      have hroot : Real.sqrt (48 * S.H.val ^ 2) = 4 * Real.sqrt 3 * S.H.val := by
        rw [show (48 : ℝ) * S.H.val ^ 2 = 3 * (4 * S.H.val)^2 by ring,
          Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
            (le_of_lt S.H.property))]
        ring
      rw [hroot]
      ring
    simpa only [hKrootEq, hscale, tRoot, sc] using hProfile

end TiltedIsing.Impl.RG.Packet3
