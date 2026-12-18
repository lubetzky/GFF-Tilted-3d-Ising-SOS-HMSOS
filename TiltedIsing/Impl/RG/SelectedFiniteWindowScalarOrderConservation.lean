-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarLogSum
public import TiltedIsing.Impl.RG.SelectedFiniteWindowExteriorConservation
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOrderReadout
import all TiltedIsing.Impl.RG.SelectedFiniteWindowExteriorConservation
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTransferCovariance
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTransferFibre
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import all TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedResummation
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge

/-! # Transfer conservation at each signed scalar logarithmic order -/

public section

open scoped BigOperators SchwartzMap TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem nativeOrdinaryTranslate_stepLogCoefficient (c L T : ℝ) (x : ℝ × ℝ)
    (C : Fin (irDim c L) → ℂ) (X : Alg (irDim c L)) (n : ℕ) :
    nativeOrdinaryTranslate c L T x (stepLogCoefficient C (substitute X) n) =
      stepLogCoefficient C (substitute (nativeOrdinaryTranslate c L T x X)) n := by
  unfold stepLogCoefficient
  rw [firstSourceOrdinaryLogCoefficient_map, firstSourceExternalMomentSeries_map]
  unfold firstSourceExternalMomentSeries
  congr 1
  congr 1
  funext k
  unfold nativeOrdinaryTranslate translationWeights
  rw [charge_partialWick _ (fun _ => translationPhase_ne_zero _ _ _), map_pow, charge_substitute]

private noncomputable def scalarOrderRead (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j n : ℕ)
    (A : Fin 2 → PilotEntry w → ℂ) : ℂ :=
  let c := packet7InitialRadius w.D
  let P := packet7C3Parameters w.D
  let z := zAt w g j
  let X := gmt20NativeShellInput P c w.L z (logNormalized (packet9PilotAmplitudeHistory w g J A j))
  scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z) (substitute X) n)

section

attribute [local instance] Packet7R1.resumFinite Packet7R1.resumNormed Packet7R1.resumAlgebra

private theorem scalarOrderRead_analyticAt (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j n : ℕ) (hj : j < jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    AnalyticAt ℂ (scalarOrderRead w g J j n) 0 := by
  let c := packet7InitialRadius w.D
  let : IsTopologicalAddGroup (Alg (irDim c w.L)) := SeminormedAddCommGroup.toIsTopologicalAddGroup
  let : IsBoundedSMul ℂ (Alg (irDim c w.L)) :=
    IsBoundedSMul.of_norm_smul_le (Packet7R1.resumAlgebra (irDim c w.L)).norm_smul_le
  let : ContinuousSMul ℂ (Alg (irDim c w.L)) := IsBoundedSMul.continuousSMul
  let P := packet7C3Parameters w.D
  let z := zAt w g j
  let X (A : Fin 2 → PilotEntry w → ℂ) := substitute (gmt20NativeShellInput P c w.L z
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

private theorem scalarOrderRead_translate (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j n : ℕ)
    (A : Fin 2 → PilotEntry w → ℂ) (x : ℝ × ℝ)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L) :
    scalarOrderRead w g J j n
      (fun i e => finiteWindowTransferCharacter w.L x (e.2.1.val - e.1.val) * A i e) =
      scalarOrderRead w g J j n A := by
  unfold scalarOrderRead
  dsimp only
  rw [← finiteWindow_amplitudeHistory_translate w g J A j w.L x hModes,
    ← FiniteWindow.translate_logShellInput, ← nativeOrdinaryTranslate_stepLogCoefficient, scalar_translate]

private theorem scalarLogOrder_modePair_eq_zero_of_nonconserving (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j n : ℕ) (hj : j < jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (r : Fin 2 → PilotEntry w) :
    let tr (i : Fin 2) := (r i).2.1.val - (r i).1.val
    tr 0 + tr 1 ≠ 0 →
    gmt20MixedDerivative (fun t => scalarOrderRead w g J j n (fun i e => if e = r i then t i else 0)) = 0 := by
  classical
  intro tr hne
  let F (t : Fin 2 → ℂ) := scalarOrderRead w g J j n (fun i e => if e = r i then t i else 0)
  obtain ⟨x, hx⟩ : ∃ x, finiteWindowTransferCharacter w.L x (tr 0) *
      finiteWindowTransferCharacter w.L x (tr 1) ≠ 1 := by
    by_contra! h
    exact hne (scalar_character_separates w.L w.pos _ _ h)
  let a (i : Fin 2) := finiteWindowTransferCharacter w.L x (tr i)
  have hF : AnalyticAt ℂ F 0 := by
    let S : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → PilotEntry w → ℂ) :=
      ({ toFun := fun t i e => if e = r i then t i else 0
         map_add' := by intro v t; ext i e; by_cases he : e = r i <;> simp [he]
         map_smul' := by intro z t; ext i e; by_cases he : e = r i <;> simp [he] } :
        (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → PilotEntry w → ℂ)).toContinuousLinearMap
    have ha : AnalyticAt ℂ (scalarOrderRead w g J j n) (S 0) := by
      rw [map_zero]
      exact scalarOrderRead_analyticAt w g J j n hj hreg
    exact ha.comp (S.analyticAt 0)
  have ht (t : Fin 2 → ℂ) : F (fun i => t i * a i) = F t := by
    unfold F
    rw [← scalarOrderRead_translate w g J j n (fun i e => if e = r i then t i else 0) x hModes]
    congr 1
    funext i e
    by_cases he : e = r i
    · subst e; simp [a, tr, mul_comm]
    · simp [he]
  have h := congrArg gmt20MixedDerivative (funext ht)
  rw [mixedDerivative_scaleSlots _ _ hF, Fin.prod_univ_two] at h
  by_contra hFne
  apply hx
  exact mul_right_cancel₀ hFne (h.trans (one_mul _).symm)

/-- On each scalar logarithmic order, fixing the second transfer also
fixes the opposite first transfer. This identifies the two filters before
summing over orders, with the same amplitudes and incoming ratio. -/
theorem finiteWindowScalarLogOrder_oppositeTransfers_eq_second
    (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j n : ℕ)
    (hj : j < jointStop w) (q : ℤ × ℤ)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L) :
    let tr (e : PilotEntry w) := e.2.1.val - e.1.val
    let a (i : Fin 2) (e : PilotEntry w) : ℂ := if tr e = (if i = 0 then q else -q) then 1 else 0
    let b (i : Fin 2) (e : PilotEntry w) : ℂ := if i = 0 ∨ tr e = -q then 1 else 0
    gmt20MixedDerivative (finiteWindowScalarLogOrder w g J a j n) =
      gmt20MixedDerivative (finiteWindowScalarLogOrder w g J b j n) := by
  classical
  intro tr a b
  let F := scalarOrderRead w g J j n
  have ha := scalarOrderRead_analyticAt w g J j n hj hreg
  have h (u : Fin 2 → PilotEntry w → ℂ) (r : Fin 2 → PilotEntry w) :
      gmt20MixedDerivative (fun t => F (fun i e => if e = r i then t i * u i e else 0)) =
        (u 0 (r 0) * u 1 (r 1)) *
          gmt20MixedDerivative (fun t => F (fun i e => if e = r i then t i else 0)) := by
    let S : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → PilotEntry w → ℂ) :=
      ({ toFun := fun t i e => if e = r i then t i else 0
         map_add' := by intro v t; ext i e; by_cases he : e = r i <;> simp [he]
         map_smul' := by intro z t; ext i e; by_cases he : e = r i <;> simp [he] } :
        (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → PilotEntry w → ℂ)).toContinuousLinearMap
    have hS : AnalyticAt ℂ (fun t => F (S t)) 0 :=
      ((map_zero S).symm ▸ ha).comp (S.analyticAt 0)
    have he (t : Fin 2 → ℂ) :
        (fun i e => if e = r i then t i * u i e else 0) = S (fun i => t i * u i (r i)) := by
      funext i e
      by_cases he : e = r i
      · subst e; rfl
      · change (if e = r i then _ else _) = if e = r i then _ else _
        simp [he]
    simp_rw [he]
    rw [mixedDerivative_scaleSlots _ _ hS, Fin.prod_univ_two]
    rfl
  change gmt20MixedDerivative (fun t => F (fun i e => t i * a i e)) =
    gmt20MixedDerivative (fun t => F (fun i e => t i * b i e))
  rw [gmt20MixedDerivative_modeAmplitude_sum F a ha, gmt20MixedDerivative_modeAmplitude_sum F b ha]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [h, h]
  by_cases h₁ : tr (r 1) = -q
  · by_cases h₀ : tr (r 0) = q
    · simp [a, b, h₀, h₁]
    · have hn : tr (r 0) + tr (r 1) ≠ 0 := by
        rw [h₁, ← sub_eq_add_neg]
        exact sub_ne_zero.mpr h₀
      rw [scalarLogOrder_modePair_eq_zero_of_nonconserving w g J j n hj hreg hModes r hn]
      simp
  · simp [a, b, h₁]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
