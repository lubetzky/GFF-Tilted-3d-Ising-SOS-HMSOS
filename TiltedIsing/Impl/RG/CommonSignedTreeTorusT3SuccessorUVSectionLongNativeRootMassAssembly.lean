-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeCarrierLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeContracts
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowGenAllOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVReceivingConstCaps
import Mathlib.Tactic

/-! # The selected-member all-orders long-native mass -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

local notation "Window" => ℕ × Finset HexVertex
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The chart absorption clause exported by the S-8 rate selection. -/
@[expose] def UVSectionLongNativeChartAbsorption (κchart H a : ℝ) : Prop :=
  κchart * Real.sqrt (48 * H ^ 2) ≤ a / 2

/-- The receiver cap bounds the two compensator coefficient groups on the same physical setup. -/
theorem uvSectionLongNativeCompensatorCaps_of_jointMember
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ}
    {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (hSmall : (sourceFastSetup d.frame.family d.frame.member).s0.val ≤ 1)
    (hY : ‖(sourceFastSetup d.frame.family d.frame.member).y‖ ≤
      b * (sourceFastSetup d.frame.family d.frame.member).s0.val) :
    (∀ w : Fin 2, ‖lastMode_compensatingJetCoefficient
      (sourceFastSetup d.frame.family d.frame.member) w none‖ ≤ 6 * b * s.val) ∧
    (∀ w : Fin 2, ‖lastMode_compensatingJetCoefficient
      (sourceFastSetup d.frame.family d.frame.member) w (some 0)‖ +
      ‖lastMode_compensatingJetCoefficient
        (sourceFastSetup d.frame.family d.frame.member) w (some 1)‖ ≤ 12 * b * s.val) := by
  classical
  let setup := sourceFastSetup d.frame.family d.frame.member
  have hScale : setup.s0.val = s.val := by
    change (sourceFastSetup d.frame.family d.frame.member).s0.val = s.val
    rw [uvSectionLongNativeFrameSetup_eq_packetSource d]
    rfl
  have hMass := uvPrincipalCompensatorCoefficient_mass_le setup hSmall
  have hsingle (w : Fin 2) (a : Option (Fin 2)) :
      ‖lastMode_compensatingJetCoefficient setup w a‖ ≤
        ∑ k : Fin 2 × Option (Fin 2),
          ‖lastMode_compensatingJetCoefficient setup k.1 k.2‖ := by
    exact Finset.single_le_sum
      (s := Finset.univ)
      (f := fun k : Fin 2 × Option (Fin 2) =>
        ‖lastMode_compensatingJetCoefficient setup k.1 k.2‖)
      (fun k hk => norm_nonneg _) (Finset.mem_univ (w, a))
  constructor
  · intro w
    calc
      _ ≤ ∑ k : Fin 2 × Option (Fin 2),
          ‖lastMode_compensatingJetCoefficient setup k.1 k.2‖ := hsingle w none
      _ ≤ 6 * ‖setup.y‖ := hMass
      _ ≤ 6 * (b * s.val) := by
        calc
          _ ≤ 6 * (b * setup.s0.val) := mul_le_mul_of_nonneg_left hY (by norm_num)
          _ = _ := by rw [hScale]
      _ = 6 * b * s.val := by ring
  · intro w
    have h0 : ‖lastMode_compensatingJetCoefficient setup w (some 0)‖ ≤ 6 * b * s.val := by
      calc
        _ ≤ ∑ k : Fin 2 × Option (Fin 2),
            ‖lastMode_compensatingJetCoefficient setup k.1 k.2‖ := hsingle w (some 0)
        _ ≤ 6 * ‖setup.y‖ := hMass
        _ ≤ 6 * (b * s.val) := by
          calc
            _ ≤ 6 * (b * setup.s0.val) := mul_le_mul_of_nonneg_left hY (by norm_num)
            _ = _ := by rw [hScale]
        _ = 6 * b * s.val := by ring
    have h1 : ‖lastMode_compensatingJetCoefficient setup w (some 1)‖ ≤ 6 * b * s.val := by
      calc
        _ ≤ ∑ k : Fin 2 × Option (Fin 2),
            ‖lastMode_compensatingJetCoefficient setup k.1 k.2‖ := hsingle w (some 1)
        _ ≤ 6 * ‖setup.y‖ := hMass
        _ ≤ 6 * (b * s.val) := by
          calc
            _ ≤ 6 * (b * setup.s0.val) := mul_le_mul_of_nonneg_left hY (by norm_num)
            _ = _ := by rw [hScale]
        _ = 6 * b * s.val := by ring
    nlinarith

/-- The spectral fast-sample bound used in the all-orders theorem must use the same mass
parameter as the selected site budget. -/
@[expose] def UVSectionLongNativeFastSampleMassCap
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ}
    {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (M : ℝ) : Prop :=
  0 ≤ M ∧
    let V := (Fintype.card X[d.T] : ℝ)
    let χs := AddChar (HexCoord ⧸ Γ[d.T]) ℂ
    let symbol := uvTaggedNativeFastSample d.G d.frame (P.O d.i d.y) 1
    V⁻¹ * (∑ χ : χs, ‖symbol χ‖) ≤ M

/-- The all-orders long-native chart mass on a selected datum. The site budget, seed floor,
native and jet chart caps, and the selector stencil cap are passed by name; the fast-line,
weighted-leg, external-column, reserve, and absorption inputs remain on this same datum. The
result is the full connected-order mass in the consumer's pinned-length carrier. -/
theorem uvSectionS8AllOrdersRawChartMassAt_le_of_selectedContracts
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ}
    {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (t : Window) (η Msite Bsite rate : ℝ) (Nsite : ℕ) (lo : ℝ)
    (hH : 0 < H) (hlo : 0 < lo) (hη : 0 < η)
    (hSite : UVSectionLongNativeSiteBudget d η Msite rate Bsite)
    (hSeed : UVSectionLongNativeSeedFloor Nsite Nseed)
    (hChart : UVSectionLongNativeChartCaps d)
    (hFastSampleMass : UVSectionLongNativeFastSampleMassCap d Msite)
    (hStencil : UVSectionLongNativeStencilCaps d Nsite lo η hH hlo hη)
    {κline Ci Cg Mline a c₁ : ℝ}
    (ha : 0 ≤ a) (hFloor : a ≤ floorRate)
    (hFastRate : Real.rpow 2 (1 / 4 : ℝ) * a ≤ κline)
    (hFastData : UVSectionLongNativeFastLineData d κline Ci Cg Mline)
    (hReceiverLine : UVSectionLongNativeReceiverLineCoefficientCap Ci c₁)
    (hExternal : UVSectionLongNativeExternalRate d)
    (hWeightedRate : UVSectionLongNativeWeightedLegRateCap d a)
    (κchart ρ v extBound : ℝ)
    (hκchart : 0 ≤ κchart) (hρ : 0 < ρ) (hv : 0 < v)
    (hc₁ : 0 < c₁) (hExt : 0 < extBound)
    (hReserve : UVSectionLongNativeChartReserve (s := s) ρ η v rate extBound)
    (hReceiverCap : b ≤ 1 / (256 * (Fintype.card JetMultiIndex : ℝ) * c₁))
    (hColumn : ∀ (i : W.weights) (_z : DressedSourceParameter s.val b)
      (T : RGTorusShape) (twist : Fin 3 → ℂ),
      uvExternalL1 T (P.cut i) twist *
        uvReceivingColumnConst c₁ s.val (6 * b * s.val) (12 * b * s.val) ≤ 4 * extBound)
    (hAbsorb : UVSectionLongNativeChartAbsorption κchart H a)
    (hFastLineNorm : UVSectionLongNativeFastLineNormCap d κline Mline)
    (hLongRadius : (d.T.scale : ℝ) / (24 * H) ≤ vacuumTreeSystole d.T / 4) :
    ∃ (Mspec A₀ Lfast : ℝ) (Bw : ℝ≥0∞),
      let V := (Fintype.card X[d.T] : ℝ)
      let χs := AddChar (HexCoord ⧸ Γ[d.T]) ℂ
      let symbol := uvTaggedNativeFastSample d.G d.frame (P.O d.i d.y) 1
      0 ≤ Mspec ∧ 0 ≤ A₀ ∧ Real.sqrt A₀ ≤ η / 4 ∧
      V⁻¹ * (∑ χ : χs, ‖symbol χ‖) ≤ Mspec ∧
      V⁻¹ * (∑ χ : χs,
        ‖kasteleynSymbol (P.K d.i).weights
          (torusFirstStepActualModeMomentum d.G.twist χ) * symbol χ - 1‖) ≤ A₀ ∧
      (∑' x : QuotientHexVertex (rgPeriodLattice d.T.basis),
        uvWeightedLeg d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i)
          (d.receiverRadius d.hReceiverPoint) a (s.val / 2) 1
          (fun x => uvSectionOwnerDist d.T 0 x.1) x) ≤ Bw ∧
      firstStepPlanarWeightedNorm
        ((κline / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s.val / 2))
        (dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member) ≤ Mline ∧
      uvSectionS8AllOrdersRawChartMassAt d.toPhysicalDatum t κchart ρ (s.val / 2) ≤
        ENNReal.ofReal ((s.val / 2)⁻¹ ^ 2 * (4 * extBound)⁻¹ *
          Real.exp (-(a / 2) * Real.sqrt ((s.val / 2) * (vacuumTreeSystole d.T / 4)))) *
          (((ENNReal.ofReal (Real.exp (a^2 * (s.val / 2) / (2 * η))) *
              ENNReal.ofReal (Bsite * coefficientRgMovingScale Cd cd β)) /
            (1 - 4 * ((ENNReal.ofReal (32 * Real.exp 4 * Lfast) *
              (ENNReal.ofReal (Real.exp (a^2 * (s.val / 2) / (2 * η))) *
                ENNReal.ofReal (Bsite * coefficientRgMovingScale Cd cd β))) /
                ENNReal.ofReal v))) * Bw) := by
  obtain ⟨chart, _, A₀, Lfast, Bw, hMarkov⟩ :=
    uvSectionLongNativeSelectedMarkovInputs_withSmallness_of_contracts d η Msite rate Bsite
      Nsite lo hH hlo hη hSite hSeed hChart hStencil ha hFloor hFastRate hFastData hExternal
      hWeightedRate
  rcases hMarkov with ⟨_, hA₀, hA₀η, _, hstencil, hdet, hsite, hfast, hBw⟩
  obtain ⟨κShell, ρShell, δShell, CiShell, CgShell, CpShell, Ci'Shell, Cg'Shell,
    Cp'Shell, hCaps, hShell, hInverse⟩ := uvSectionS8JointMemberPlanarReserves d
  rcases hShell with ⟨hCorrection, hNative, _, _⟩
  rcases hCorrection with ⟨hC⟩
  rcases hFastData with ⟨_, hDiagonalBase, _, _, _⟩
  have hDiagonal : Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κline s.val c₁ Cg) :=
    hDiagonalBase.map (fun Hdiag => Hdiag.monoConst hReceiverLine le_rfl)
  rcases hDiagonal with ⟨hDiagonal⟩
  have ⟨hsep, hslow⟩ := uvSectionLongNativeGeometry_of_jointMember d
  have ⟨hq, hColumnHere⟩ := uvSectionLongNativeEntryColumnAndCompensator_of_receiverCap
    d c₁ extBound hc₁ hReceiverCap hColumn
  let setup := sourceFastSetup d.frame.family d.frame.member
  have hsetupScale : setup.s0.val = s.val := by
    change (sourceFastSetup d.frame.family d.frame.member).s0.val = s.val
    rw [uvSectionLongNativeFrameSetup_eq_packetSource d]
    rfl
  have hsetupSmall : setup.s0.val ≤ 1 := by rw [hsetupScale]; exact hCaps.scale
  have hsetupY : ‖setup.y‖ ≤ b * setup.s0.val := by
    change ‖(sourceFastSetup d.frame.family d.frame.member).y‖ ≤
      b * (sourceFastSetup d.frame.family d.frame.member).s0.val
    rw [uvSectionLongNativeFrameSetup_eq_packetSource d]
    rw [show (sourceFastSetup (P.fast d.i) d.y).y = d.y.val by rfl,
      show (sourceFastSetup (P.fast d.i) d.y).s0.val = s.val by rfl]
    exact (vacuumPlanar_memberParameter_norm_le d.y.val).trans d.y.property
  have ⟨hk0, hk1⟩ := uvSectionLongNativeCompensatorCaps_of_jointMember d hsetupSmall hsetupY
  let cut := P.cut d.i
  let w := (P.K d.i).weights
  have hw : cut.cutoff.weights = w := by
    dsimp only [cut, w]
    rw [P.cut_eq d.i]
    simpa only [firstParametersCutoff] using (P.weight_eq d.i).symm
  have hFastMassCap :
      firstStepPlanarWeightedNorm
        ((κline / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s.val / 2))
        (dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member) ≤ Mline :=
    hFastLineNorm
  let Rlong := vacuumTreeSystole d.T / 4
  have hT := d.hT
  have hRlong : (d.T.scale : ℝ) / (24 * H) ≤ Rlong := hLongRadius
  have hR : VacuumPlanarMemberInverseReserves
      (sourceFastSetup d.frame.family d.frame.member) (P.O d.i d.y)
      (CpShell + Cp'Shell + floorRate / 320) := by
    rw [uvSectionLongNativeFrameSetup_eq_packetSource d]
    exact hInverse
  have hC' := hC
  have hAbar : 0 < 4 * extBound := by positivity
  have hA : uvExternalL1 d.T cut d.G.twist *
      uvReceivingColumnConst c₁ s.val (6 * b * s.val) (12 * b * s.val) ≤ 4 * extBound := by
    simpa only [cut] using hColumnHere
  have hη' : 0 < η := hη
  have hReserve' : η + 2 * ((ρ * Real.sqrt (s.val / 2) * (4 * extBound)) *
      (4 * Real.exp 4)) + 2 * v ≤ rate := by
    change η + 2 * ((ρ * Real.sqrt (s.val / 2) * (4 * extBound)) *
      (4 * Real.exp 4)) + 2 * v ≤ rate at hReserve
    exact hReserve
  have hAbsorb' : κchart * Real.sqrt (48 * H ^ 2) ≤ a / 2 := hAbsorb
  have hUnit := d.hGridUnit
  let lenF : ∀ k n, Fin (n + 2) → UVNativeFieldHistory d.T k → Option ℝ :=
    fun k n i h => uvSectionConsumerCarrierLength (F.D.slice β) d.hT 0 i h
  obtain ⟨hdom, hlen⟩ := uvSectionLongNativeConsumerLengthContracts d Rlong
  let V := uvSectionEndpoints (F.D.slice β) d.T 0 (uvSectionS8WindowPatch t)
  have hgeneric := PhysicalT3Successor.uvSlottedLong_chartMass_allOrders_tsum_le_of_rootProfile
    (F.D.slice β) (β := β) (hβ := d.hβ) (ξ := d.ξ.val) (hξ := d.hξ) d.Q
    d.hT d.G d.frame (P.O d.i d.y)
    hR hC' hDiagonal hCaps.scale hk0 hk1 hq d.nativeIx cut
      (r := d.receiverRadius d.hReceiverPoint) d.hReceiverNonzero
    V lenF Rlong 1 (uvSectionEmitterDistance d.T 0)
      (fun x => momentumNorm_nonneg _)
    (by norm_num) hdom hlen (κc := κchart) (sc := s.val / 2) (Hs := H) (ρ := ρ) hρ
    hκchart (half_pos s.property) (by linarith [hCaps.scale]) hH d.hTShape hAbar hA w hw
    hsep hslow chart hUnit.1 hUnit.2.1 hUnit.2.2
    (η := η) (A₀ := A₀) (M := Msite) (sMax := s.val / 2) (a := a) (v := v)
    (rate := rate) (Lfast := Lfast) hη' hA₀ hA₀η hFastSampleMass.1 (by rfl) ha hv hReserve'
    (ENNReal.ofReal (Bsite * coefficientRgMovingScale Cd cd β)) Bw hBw hAbsorb' hRlong
    hFastSampleMass.2 hstencil hdet hfast hsite
  refine ⟨Msite, A₀, Lfast, Bw, hFastSampleMass.1, hA₀, hA₀η, ?_, ?_, hBw, hFastMassCap, ?_⟩
  · simpa only [V] using hFastSampleMass.2
  · simpa only [V] using hstencil
  · convert hgeneric using 1 <;>
      simp only [uvSectionS8AllOrdersRawChartMassAt, uvSectionS8AllOrdersRawCoefficientAt,
        lenF, cut, Rlong, V, UVSectionS8JointMemberDatum.toPhysicalDatum,
        Function.comp_apply, neg_mul] <;> rfl

end TiltedIsing.Impl.RG.Packet3
