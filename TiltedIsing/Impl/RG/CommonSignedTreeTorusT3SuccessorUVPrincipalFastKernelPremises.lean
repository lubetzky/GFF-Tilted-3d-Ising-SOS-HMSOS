-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalShellUniform
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberInverses
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedFastLineCircle
import Mathlib.Tactic

/-! # The premises `hM` and `hb` of the fast sample line mass hold for the physical family

The summability of the spatially weighted planar kernel (`hb` of
`uvTaggedNativeFastSample_lineMass_uniform_on_disc`) follows from the envelope of the family data
and a smallness of the scale; the inverse reserves (`hM`) are the conclusion of the member
inverse-reserve theorem at constants that depend on the support bound alone. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Filter

/-- The kernel of the family covariance is summable against every spatial weight whose exponent is
at most the row exponent of the family. -/
theorem uvPrincipalFamilyKernel_weightedSummable
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (member : ι)
    {a : ℝ} (ha : 0 ≤ a) (haRow : a ≤ C.rowExponent) :
    Summable (fun x : ℤ × ℤ => firstIntegrationSpatialWeight a x *
      ‖K.covariance.kernel member x‖) := by
  have hrow : 0 ≤ C.rowExponent := ha.trans haRow
  refine (K.envelope_summable).of_nonneg_of_le (fun x => ?_) (fun x => ?_)
  · exact mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  · have h1 : firstIntegrationSpatialWeight a x ≤ firstIntegrationTreeSpatialWeight C.rowExponent x := by
      unfold firstIntegrationSpatialWeight firstIntegrationTreeSpatialWeight
      refine Real.exp_le_exp.mpr ?_
      calc a * Real.sqrt (momentumNorm (x.1, x.2))
          ≤ C.rowExponent * Real.sqrt (momentumNorm (x.1, x.2)) :=
            mul_le_mul_of_nonneg_right haRow (Real.sqrt_nonneg _)
        _ ≤ C.rowExponent * Real.sqrt (1 + momentumNorm (x.1, x.2)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hrow
    exact (mul_le_mul h1 (K.ordinary_le member x) (norm_nonneg _)
      (Real.exp_nonneg _)).trans_eq' rfl

/-- `hb` of the fast sample line mass: the dressed fast spatial matrix element of the member is
summable against the weight of exponent `(κ' / √√2) √(s₀' / 2)`, provided this exponent is at most
the row exponent of the family data whose kernel is that matrix element. -/
theorem uvPrincipalFastKernel_hb
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (member : ι)
    (Fd : DressedDispersionSourceFastFamily) (zF : DressedSourceParameter Fd.s₀.val Fd.bStar)
    (hK : ∀ x, K.covariance.kernel member x = dressedSourceFastSpatialMatrixElement Fd zF x)
    {κ' s₀' : ℝ} (hκ : 0 ≤ κ') (hs : 0 ≤ s₀')
    (hexp : (κ' / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s₀' / 2) ≤ C.rowExponent) :
    Summable (fun x => firstIntegrationSpatialWeight
      ((κ' / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s₀' / 2)) x *
      ‖dressedSourceFastSpatialMatrixElement Fd zF x‖) := by
  have h0 : 0 ≤ (κ' / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s₀' / 2) := by positivity
  have h := uvPrincipalFamilyKernel_weightedSummable K member h0 hexp
  simpa only [hK] using h

/-- The exponent condition of `uvPrincipalFastKernel_hb` holds for every small enough scale. -/
theorem uvPrincipal_hbExponent_of_scale (κ' rowExp : ℝ) (hκ : 0 ≤ κ') (hrow : 0 < rowExp) :
    ∃ sStar : ℝ, 0 < sStar ∧ ∀ s₀ : ℝ, 0 ≤ s₀ → s₀ ≤ sStar →
      (κ' / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s₀ / 2) ≤ rowExp := by
  have h1 : 0 < κ' + 1 := by linarith
  refine ⟨2 * (rowExp / (κ' + 1)) ^ 2, by positivity, fun s₀ hs₀ hs => ?_⟩
  have hs2 : s₀ / 2 ≤ (rowExp / (κ' + 1)) ^ 2 := by linarith
  have h2 : Real.sqrt (s₀ / 2) ≤ rowExp / (κ' + 1) := by
    calc Real.sqrt (s₀ / 2) ≤ Real.sqrt ((rowExp / (κ' + 1)) ^ 2) := Real.sqrt_le_sqrt hs2
      _ = rowExp / (κ' + 1) := Real.sqrt_sq (by positivity)
  have h3 : 1 ≤ Real.sqrt (Real.sqrt 2) := by
    rw [Real.one_le_sqrt]
    rw [Real.one_le_sqrt]
    norm_num
  calc (κ' / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s₀ / 2) ≤ κ' * Real.sqrt (s₀ / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        exact div_le_self hκ h3
    _ ≤ κ' * (rowExp / (κ' + 1)) := mul_le_mul_of_nonneg_left h2 hκ
    _ ≤ rowExp := by
        rw [mul_div_assoc', div_le_iff₀ h1]
        nlinarith

/-- The Fourier band premise of the member inverse reserves follows from the `hinside` premise of
the principal long mass. -/
theorem uvPrincipal_band_of_hinside (w : LiquidHoneycombWeights)
    (Fd : DressedDispersionSourceFastFamily)
    (hchart : Fd.source.chart = kasteleynFamilyChart w) {x : ℝ}
    (hinside : ∀ v : Fin 2, ‖Complex.equivRealProd (Fd.source.chart.p v)‖ + x < Real.pi) :
    x + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi := by
  have h0 := hinside 0
  have h1 := hinside 1
  rw [hchart] at h0 h1
  have e0 : ‖Complex.equivRealProd ((kasteleynFamilyChart w).p 0)‖ = ‖liquidRootPlus w‖ := by
    simp [kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex]
  have e1 : ‖Complex.equivRealProd ((kasteleynFamilyChart w).p 1)‖ = ‖liquidRootMinus w‖ := by
    simp [kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex]
  rw [e0] at h0
  rw [e1] at h1
  rcases le_total ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

/-- `hM` of the fast sample line mass: the member inverse reserves hold with one constant `M`, and
for every family of source scale at most one cap, both depending on the support bound alone (and on
the degree parameter `ε` and the pressure bound `p`). -/
theorem uvPrincipal_memberInverseReserves_uniform (ε : ConditionalRGDegreeParameter)
    (support p : ℝ) (hSupport : 0 < support) (hp : 0 < p) :
    ∃ sCap M : ℝ, 0 < sCap ∧ 0 ≤ M ∧
      ∀ (D : FirstStepFamilyConstants) (w : LiquidHoneycombWeights)
        (F : DressedDispersionSourceFastFamily)
        (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData)
        (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) D) (d : ℝ),
        F.source.chart = kasteleynFamilyChart w →
        firstStepFamilyMovingSupportConstant F.source ≤ support →
        firstStepFamilyMovingSupportConstant F.source * F.s₀.val ≤ d →
        d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi → F.s₀.val ≤ sCap →
        S2PhysicalChart F z O →
        (∀ x, K.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x) →
        VacuumPlanarMemberInverseReserves (sourceFastSetup F z) O M := by
  obtain ⟨capInv, hcapInv, hInv⟩ := vacuumPlanar_memberInverseReserves_of_supportBound support p
    hSupport hp
  obtain ⟨sCap, κ, ρ, δ, Ci, Cg, Cp, Ci', Cg', Cp', hsCap, hsCapLe, hκ, hρ, hδ, hCi, hCg, hCp,
    hCi', hCg', hCp', hCaps, hShell⟩ :=
    vacuumPlanar_memberScaleCaps_of_supportBound ε support hSupport capInv hcapInv
  refine ⟨sCap, Cp + Cp' + p / 320, hsCap, by positivity, ?_⟩
  intro D w F z O K d hchart hsup hscale hband hs hO hK
  have hb1 : F.bStar ≤ 1 := F.bStar_small.trans (dressedSourceFastScale_spec F.source).2.2.2.2
  exact hInv D ⟨F.s₀.val, F.s₀.property⟩ (hs.trans hsCapLe) w F z O K d hchart hsup hscale hband
    (Subtype.ext rfl) hO hK ε κ ρ δ Ci Cg Cp Ci' Cg' Cp' hκ.le hCp.le hCp'.le
    (hCaps F.s₀.val F.bStar F.s₀.property hs hb1) (hShell w F hchart hsup hs z O hO)

end TiltedIsing.Impl.RG.Packet3
