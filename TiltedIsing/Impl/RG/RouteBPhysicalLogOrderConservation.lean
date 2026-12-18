-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalWindowLogOrderSum
import all TiltedIsing.Impl.RG.SelectedFiniteWindowScalarOrderConservation
import all TiltedIsing.Impl.RG.FiniteWindowMarkedModeConservation
import all TiltedIsing.Impl.RG.FiniteWindowMarkedModeBlocks
import all TiltedIsing.Impl.RG.FiniteWindowModeSum
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTransferCovariance
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedResummation
import all TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOrderReadout

/-! # Transfer conservation at every physical logarithmic order -/

public section

open scoped BigOperators SchwartzMap TiltedIsing.Impl.RG.FirstSourceGaussianBanach
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract

/-- One logarithmic order as a function of the full retained source amplitudes. -/
@[expose] noncomputable def routeBPhysicalScalarLogOrder (w : Window) (g : ℝ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j n : ℕ)
    (A : Fin m → PilotEntry w → ℂ) : ℂ :=
  let c := packet7InitialRadius w.D
  let P := packet7C3Parameters w.D
  let z := zAt w g j
  let X := gmt20NativeShellInput P c w.L z (logNormalized (packet9PilotAmplitudeHistory w g J A j))
  scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z) (substitute X) n)

section

attribute [local instance] Packet7R1.resumFinite Packet7R1.resumNormed Packet7R1.resumAlgebra

/-- The full amplitude function of a logarithmic order is analytic near zero. -/
theorem routeBPhysicalScalarLogOrder_analyticAt (w : Window) (g : ℝ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j n : ℕ) (hj : j < jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    AnalyticAt ℂ (routeBPhysicalScalarLogOrder w g J j n) 0 := by
  let c := packet7InitialRadius w.D
  let : IsTopologicalAddGroup (Alg (irDim c w.L)) := SeminormedAddCommGroup.toIsTopologicalAddGroup
  let : IsBoundedSMul ℂ (Alg (irDim c w.L)) :=
    IsBoundedSMul.of_norm_smul_le (Packet7R1.resumAlgebra (irDim c w.L)).norm_smul_le
  let : ContinuousSMul ℂ (Alg (irDim c w.L)) := IsBoundedSMul.continuousSMul
  let P := packet7C3Parameters w.D
  let z := zAt w g j
  let X (A : Fin m → PilotEntry w → ℂ) := substitute (gmt20NativeShellInput P c w.L z
    (logNormalized (packet9PilotAmplitudeHistory w g J A j)))
  let b := basis (irDim c w.L)
  let : FiniteDimensional ℂ (Alg (irDim c w.L)) := Module.Finite.of_basis b
  have hV := packet9PilotAmplitudeHistory_algCoordsAnalytic w g J hreg j hj.le
  have hv := packet9PilotAmplitudeVacuum_ne_zero w g J hreg j hj.le
  have hPrep := packet9PilotAmplitudeShellInput_algCoordsAnalytic w g J j hV hv
  have hX : Packet9FiniteWindowAlgCoordsAnalytic X 0 :=
    packet9PilotCoordsLinearMap substitute.toLinearMap hPrep
  have hXA : AnalyticAt ℂ X 0 := by
    have hb : X = fun v => ∑ u, b.coord u (X v) • b u :=
      funext fun v => (b.sum_repr (X v)).symm
    rw [hb]
    refine Finset.analyticAt_fun_sum Finset.univ fun u _ => ?_
    let C : ℂ →L[ℂ] Alg (irDim c w.L) := (ContinuousLinearMap.id ℂ ℂ).smulRight (b u)
    exact (C.analyticAt _).comp (hX u)
  let F := (partialWick (P.shellCovariance c w.L j z)).toContinuousLinearMap
  have hlog := Packet3.vacuumPlanarSpatial_logOrder_analyticAt F hXA n
  let read : Alg (irDim c w.L) →L[ℂ] ℂ := (scalarPart : Alg (irDim c w.L) →ₗ[ℂ] ℂ).toContinuousLinearMap
  exact (read.analyticAt _).comp hlog

end

private theorem routeBPhysicalScalarLogOrder_translate (w : Window) (g : ℝ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j n : ℕ)
    (A : Fin m → PilotEntry w → ℂ) (x : ℝ × ℝ)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L) :
    routeBPhysicalScalarLogOrder w g J j n
      (fun i e => finiteWindowTransferCharacter w.L x (e.2.1.val - e.1.val) * A i e) =
      routeBPhysicalScalarLogOrder w g J j n A := by
  unfold routeBPhysicalScalarLogOrder
  dsimp only
  rw [← finiteWindow_amplitudeHistory_translate w g J A j w.L x hModes,
    ← FiniteWindow.translate_logShellInput, ← nativeOrdinaryTranslate_stepLogCoefficient, scalar_translate]

/-- At a regular finite window each scalar logarithmic order annihilates every labelled block whose
ordered incoming transfers have nonzero sum. The chirality filter is independent of
the translation and may be imposed on each slot. -/
theorem routeBPhysicalLogOrder_mixedDerivative_eq_zero_of_nonconserving
    (w : Window) (g : ℝ) {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (j n : ℕ) (hj : j < jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (q : Fin m → ℤ × ℤ) (hq : ∑ i, q i ≠ 0) (χ : Fin m → Bool) :
    gmt20MixedDerivative (packet9MarkedScalarLogOrder w g J
      (fun i e => if decide (e.2.2 = 1) = χ i ∧ e.2.1.val - e.1.val = q i then 1 else 0) j n) = 0 := by
  classical
  let p : Fin m → PilotEntry w → ℂ := fun i e =>
    if decide (e.2.2 = 1) = χ i ∧ e.2.1.val - e.1.val = q i then 1 else 0
  let f := routeBPhysicalScalarLogOrder w g J j n
  let L := modeAmplitudeAllLinearMap p
  let F (t : Fin m → ℂ) := f (L t)
  have hF : AnalyticAt ℂ F 0 := by
    have h := routeBPhysicalScalarLogOrder_analyticAt w g J j n hj hreg
    exact ((map_zero L).symm ▸ h).comp (L.analyticAt 0)
  obtain ⟨x,hx⟩ := markedTransferProduct_ne_one_of_sum_ne_zero w.L w.pos q hq
  let a (i : Fin m) := finiteWindowTransferCharacter w.L x (q i)
  let scale : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) :=
    ({ toFun := fun t i => a i * t i
       map_add' := by intro t v; ext i; exact mul_add _ _ _
       map_smul' := by intro k t; ext i; exact mul_left_comm _ _ _ } :
      (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ)).toContinuousLinearMap
  have hTranslate (b : Fin m → PilotEntry w → ℂ) :=
    routeBPhysicalScalarLogOrder_translate w g J j n b x hModes
  have hEq (t : Fin m → ℂ) : F (scale t) = F t := by
    unfold F f
    rw [← hTranslate (L t)]
    congr 1
    funext i e
    by_cases h : decide (e.2.2 = 1) = χ i ∧ e.2.1.val - e.1.val = q i
    · simp [L, p, modeAmplitudeAllLinearMap, scale, a, h]
    · simp [L, p, modeAmplitudeAllLinearMap, scale, h]
  have hs (i : Fin m) : scale (Pi.single i 1) = a i • Pi.single i (1 : ℂ) := by
    ext k
    by_cases hk : k = i <;> simp [scale, hk]
  have hD := congrArg gmt20MixedDerivative (funext hEq)
  rw [markedMixedDerivative_comp_linear scale F hF] at hD
  simp_rw [hs] at hD
  rw [ContinuousMultilinearMap.map_smul_univ] at hD
  change (∏ i, a i) * gmt20MixedDerivative F = gmt20MixedDerivative F at hD
  have hZero : gmt20MixedDerivative F = 0 := by
    by_contra hNonzero
    exact hx (mul_right_cancel₀ hNonzero (hD.trans (one_mul _).symm))
  exact hZero

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
