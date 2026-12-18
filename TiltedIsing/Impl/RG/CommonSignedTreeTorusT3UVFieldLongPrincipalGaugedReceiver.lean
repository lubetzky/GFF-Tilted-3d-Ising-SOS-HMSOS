-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalSlottedGauge
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionSlottedIdentity

/-! # The ordered receiver on the kept physical section emitters -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The reciprocal gauge cancels the scale factors in the exterior lifts of
the matrix-inverse receiver. The half-margin gives a bound independent of
the field units and of the finite section. -/
theorem uvFieldSection_gaugedKeptSlottedReceiver_weightedRow_le_of_rate
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b)
    (i : W.weights) (y : DressedSourceParameter s.val b)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (patch : Finset HexVertex) {n m : ℕ} {V : Finset Pt} (ix : Fin m ≃ JetLeg × V)
    (loc : HexVertex → Fin n) (x : Fin n → Pt)
    (hsite : ∀ v ∈ patch, x (loc v) = torusFirstStepModeCoordinates v.1)
    {a κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O i y) (vacuumPlanarSectionDiagonal (P.O i y) 0))
      κ (sourceFastSetup (P.fast i) y).s0.val Ci Cg)
    (ha : 0 ≤ a) (hExt : a ≤ P.C.externalExponent)
    (hrate : 2*a ≤ κ * Real.sqrt (sourceFastSetup (P.fast i) y).s0.val)
    (hsmall : 6 * Fintype.card JetLeg * Ci * ‖(sourceFastSetup (P.fast i) y).y‖ ≤ 1 / 2) :
    let P₀ := sourceFastSetup (P.fast i) y
    let O := P.O i y
    let J := vacuumPlanarSpatial_windowCompensator P₀ V ix
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let A := 1 + J.transpose * C
    let R := firstStepGaussianLinearGeneratorMap
      ((1 + C * J.transpose)⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      (A.transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ)
    let B := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
      (fun u v => (Real.sqrt P.C.scale : ℂ) * (P.K i).externalKernel y (x u - v.val))
    let W := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
      (fun u v => (Real.sqrt P.C.scale : ℂ)⁻¹ * (P.K i).externalKernel y (v.val - x u))
    let lift := uvSectionOwners T 0 ∘ rgBerezinCoordinateIndex T
    let B₀ (j : Fin (Fintype.card X[T])) (l : Fin n) :=
      if l = loc (whiteVertex (lift j)) then torusFirstTreesWhiteSiteGauge G.twist (lift j) else 0
    let W₀ (j : Fin (Fintype.card X[T])) (l : Fin n) :=
      if l = loc (blackVertex (lift j)) then torusFirstTreesBlackSiteGauge G.twist (lift j) else 0
    let emit (p : Fin (Fintype.card X[T]) × Fin 2) :=
      (if p.2 = 0 then blackVertex else whiteVertex) (lift p.1)
    let receive (p : Fin (Fintype.card X[T]) × Fin 2) (u : JetLeg × V) :=
      if emit p ∈ patch then
        ((R.comp (firstStepGaussianLinearGeneratorMap B W)).comp
          (firstStepGaussianLinearGeneratorMap B₀ W₀))
          (physicalTorusOuterWordVector p) (uvResidualSectionSlot ix u)
      else 0
    let gauge (p : Fin (Fintype.card X[T]) × Fin 2) :=
      if p.2 = 0 then (Real.sqrt P.C.scale : ℂ) else (Real.sqrt P.C.scale : ℂ)⁻¹
    ∀ p, ∑ z : JetLeg × V, ‖gauge p * receive p z‖ * P₀.s0.val ^ z.1.2.order *
        firstIntegrationSpatialWeight a (torusFirstStepModeCoordinates (lift p.1) - z.2.val) ≤
      2 * Fintype.card JetLeg * P.C.externalMass := by
  intro P₀ O J C A R B W lift B₀ W₀ emit receive gauge p
  let v : ℂ := Real.sqrt P.C.scale
  have hv : v ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 P.C.scale_pos).ne'
  have hsmall' : 6 * Fintype.card JetLeg * Ci * ‖P₀.y‖ < 1 :=
    hsmall.trans_lt (by norm_num)
  have hInv : (1 - 6 * Fintype.card JetLeg * Ci * ‖P₀.y‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (sub_pos.mpr hsmall') (by norm_num : (0 : ℝ) < 2)]
    exact (by norm_num : (2 : ℝ)⁻¹ = 1 - 1 / 2).le.trans (sub_le_sub_left hsmall 1)
  have hmode : ‖torusFirstStepModeGauge G.twist‖ = 1 := by
    simp [torusFirstStepModeGauge, Complex.norm_exp, Complex.mul_re]
  have hgW (l : Fin (Fintype.card X[T])) : ‖torusFirstTreesBlackSiteGauge G.twist (lift l)‖ = 1 := by
    rw [torusFirstTreesBlackSiteGauge, norm_mul, hmode, torusFirstStepOrientationCharacter_norm, mul_one]
  have hgB (l : Fin (Fintype.card X[T])) : ‖torusFirstTreesWhiteSiteGauge G.twist (lift l)‖ = 1 := by
    rw [torusFirstTreesWhiteSiteGauge, norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hg (z : JetLeg × V) := uvFieldSection_gaugedSlottedReceive_eq_of_liftWeights ix O.shell.p B₀ W₀
    (fun j w => (P.K i).externalKernel y (x j - w.val))
    (fun j w => (P.K i).externalKernel y (w.val - x j)) R v hv p
    (uvResidualSectionSlot ix z) (emit p ∈ patch)
  have hg' (z : JetLeg × V) : gauge p * receive p z =
      if emit p ∈ patch then
        (R.comp (firstStepGaussianLinearGeneratorMap
          (vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
            (fun j w => (P.K i).externalKernel y (x j - w.val)))
          (vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
            (fun j w => (P.K i).externalKernel y (w.val - x j))))).comp
          (firstStepGaussianLinearGeneratorMap B₀ W₀)
          (physicalTorusOuterWordVector p) (uvResidualSectionSlot ix z)
      else 0 := by
    simpa only [v, gauge, receive, B, W, one_mul] using hg z
  simp_rw [hg']
  by_cases hp : emit p ∈ patch
  · have hemit : x (loc (emit p)) = torusFirstStepModeCoordinates (lift p.1) := by
      rw [hsite _ hp]
      congr 1
      dsimp only [emit]
      split <;> rfl
    have hl : x ((if p.2 = 0 then (fun j => loc (blackVertex (lift j)))
          else (fun j => loc (whiteVertex (lift j)))) p.1) = x (loc (emit p)) := by
      dsimp only [emit]
      split <;> rfl
    have hbound := uvFieldSection_physicalReceiver_weightedRow_le_of_rate (P.K i) y P₀ O H ha hExt
      hrate hsmall' ix x (fun j => loc (whiteVertex (lift j))) (fun j => loc (blackVertex (lift j)))
      (fun j => torusFirstTreesWhiteSiteGauge G.twist (lift j))
      (fun j => torusFirstTreesBlackSiteGauge G.twist (lift j)) hgB hgW 1 p
    rw [hl, hemit] at hbound
    simp only [ite_eq_left hp, one_mul, inv_one, norm_one, max_self] at hbound ⊢
    calc
      _ ≤ (Fintype.card JetLeg * P.C.externalMass) *
          (1 - 6 * Fintype.card JetLeg * Ci * ‖P₀.y‖)⁻¹ := hbound
      _ ≤ _ := by
        calc
          _ ≤ (Fintype.card JetLeg * P.C.externalMass) * 2 :=
            mul_le_mul_of_nonneg_left hInv (mul_nonneg (Nat.cast_nonneg _) P.C.externalMass_pos.le)
          _ = _ := by ring
  · simp only [ite_eq_right hp, norm_zero, zero_mul, Finset.sum_const_zero]
    positivity [P.C.externalMass_pos]

end TiltedIsing.Impl.RG.Packet3
