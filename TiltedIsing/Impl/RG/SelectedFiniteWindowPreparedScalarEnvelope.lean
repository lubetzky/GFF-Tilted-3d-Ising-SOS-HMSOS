-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarLogSum
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedVacuumGuard
public import TiltedIsing.Impl.RG.SelectedFiniteWindowActivitySeriesInverse
public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarActivityEnvelope
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedResummation
import TiltedIsing.Impl.RG.FiniteWindowTelescopeAlgebra
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOrderReadout
import all TiltedIsing.Impl.Reference.ReceivingParity
import all TiltedIsing.Impl.RG.GaussianUVYStep1MarkedReadouts
import all TiltedIsing.Impl.Reference.SelectedOrdinarySuccessor
import all TiltedIsing.Impl.RG.FiniteWindowTwoVertexHistoryParity
import TiltedIsing.Impl.RG.SharpTwoEdgeWardScaleZeroReadout
import Mathlib.Analysis.Normed.Operator.Basic
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryUVPrepared
import all TiltedIsing.Impl.RG.FiniteWindowMarksOfCenter
import all TiltedIsing.Impl.Reference.ReceivingScalar
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge

/-! # Logarithmic order values on an amplitude ball -/

public section

open Filter Metric PowerSeries
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

attribute [local instance] packet9CenterAlgFinite packet9CenterAlgNormedRing
  packet9CenterAlgNormedAlgebra packet9CenterAlgScalarTower packet9CenterAlgNormOne
  packet9CenterNormedCommRing packet9CenterNormedAlgebra packet9CenterModule
  packet9CenterNormedSpace packet9CenterScalarTower packet9CenterNormOne
  packet9CenterRationalAlgebra packet9CenterComplete

private theorem log_of_finiteMoments {A : Type*} [TopologicalSpace A] {t₀ : A}
    {B : Type*} [NormedCommRing B] [NormOneClass B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [Algebra ℚ B] [IsScalarTower ℚ ℂ B]
    (F : A → PowerSeries B) (K : ℕ)
    (hOne : ∀ t, constantCoeff (F t) = 1)
    (hTop : ∀ᶠ t in 𝓝 t₀, ∀ n, K < n → coeff n (F t) = 0)
    (hCont : ∀ n, ContinuousAt (fun t => coeff n (F t)) t₀)
    (hLog : Summable (fun n => ‖firstSourceOrdinaryLogCoefficient (F t₀) n‖)) :
    ∃ E : ℕ → ℝ, Summable E ∧
      ∀ᶠ t in 𝓝 t₀, ∀ n, ‖firstSourceOrdinaryLogCoefficient (F t) n‖ ≤ E n := by
  obtain ⟨I,hI,hIs⟩ := firstSourceMomentSeries_inverse_of_summableLog (F t₀) (hOne t₀) hLog
  obtain ⟨ε,hε,h⟩ := firstSourceLog_envelope_of_coefficientPerturbation (F t₀) I (hOne t₀) hI hIs hLog
  let d (n : ℕ) := if n < K+1 then ε / (K+1 : ℕ) else 0
  have hd (n : ℕ) : 0 ≤ d n := by
    dsimp only [d]
    split
    · positivity
    · exact le_rfl
  have hdSum : Summable d := summable_of_ne_finset_zero (s := Finset.range (K+1))
    (fun n hn => if_neg (by simpa only [Finset.mem_range] using hn))
  have hdMass : (∑' n, d n) = ε := by
    rw [tsum_eq_sum (s := Finset.range (K+1))
      (fun n hn => if_neg (by simpa only [Finset.mem_range] using hn))]
    simp only [d, ← Finset.mem_range, Finset.sum_ite_mem, Finset.inter_self,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  obtain ⟨E,hE,hBound⟩ := h d hd hdSum hdMass.le
  have hNear : ∀ᶠ t in 𝓝 t₀, ∀ n : Fin (K+1),
      ‖coeff n.val (F t) - coeff n.val (F t₀)‖ < ε / (K+1 : ℕ) := by
    apply eventually_all.mpr
    intro n
    have hε' : 0 < ε / (K+1 : ℕ) := by positivity
    simpa only [dist_eq_norm] using
      (Metric.tendsto_nhds.mp (hCont n.val) _ hε')
  have hBase := hTop.self_of_nhds
  refine ⟨E,hE,?_⟩
  filter_upwards [hTop,hNear] with t ht hn
  apply hBound (F t) (hOne t)
  intro n
  rw [map_sub]
  by_cases hsmall : n < K+1
  · exact (hn ⟨n,hsmall⟩).le.trans_eq (if_pos hsmall).symm
  · have hlarge : K < n := by omega
    rw [ht n hlarge, hBase n hlarge, sub_zero, norm_zero, show d n = 0 from ite_eq_right hsmall]

private theorem shellLog_envelope_of_zeroVacuumSummable
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {M : ℕ} (C : Fin M → ℂ) (X : A → Alg M)
    (hAt : Packet9FiniteWindowAlgCoordsAnalytic X 0)
    (hScalar : ∀ᶠ t in 𝓝 0, scalarPart (X t) = 0)
    (hEven : ∀ t, Packet9ReferenceEven (X t))
    (hSum : Summable (fun n => ‖scalarPart (stepLogCoefficient C (X 0) n)‖)) :
    ∃ E : Finset (Fin (4*M)) → ℕ → ℝ, (∀ u, Summable (E u)) ∧
      ∀ᶠ t in 𝓝 0, ∀ n u, ‖(basis M).coord u (stepLogCoefficient C (X t) n)‖ ≤ E u n := by
  letI : NormedSpace ℂ (Alg M) := (packet9CenterAlgNormedAlgebra M).toNormedSpace
  letI : IsBoundedSMul ℂ (Alg M) := NormedSpace.toIsBoundedSMul (𝕜 := ℂ) (E := Alg M)
  letI : ContinuousSMul ℂ (Alg M) := IsBoundedSMul.continuousSMul
  letI : IsTopologicalAddGroup (Alg M) := SeminormedAddCommGroup.toIsTopologicalAddGroup
  let S := Subalgebra.center ℂ (Alg M)
  let B := ↥S
  letI centerNorm : NormedCommRing B := packet9CenterNormedCommRing M
  letI centerAlgebra : NormedAlgebra ℂ B := packet9CenterNormedAlgebra M
  letI centerOne : NormOneClass B := packet9CenterNormOne M
  letI centerComplete : CompleteSpace B := packet9CenterComplete M
  letI centerRat : Algebra ℚ B := packet9CenterRationalAlgebra M
  letI centerTower : IsScalarTower ℚ ℂ B := IsScalarTower.of_algebraMap_eq' rfl
  let W (t : A) (n : ℕ) :=
    ((n.factorial : ℂ)⁻¹) • partialWick C (X t ^ n)
  have hCenter (t : A) (n : ℕ) : W t n ∈ S := by
    apply packet8UV_even_mem_center
    have hPow : Packet9ReferenceEven (X t ^ n) := by
      change parityMap _ (X t ^ n) = X t ^ n
      rw [map_pow, hEven t]
    have hWick := packet9ReferenceWick_even C hPow
    change parityMap _ (W t n) = W t n
    rw [show W t n = ((n.factorial : ℂ)⁻¹) • partialWick C (X t ^ n) from rfl, map_smul, hWick]
  let F (t : A) : PowerSeries B := PowerSeries.mk (fun n => ⟨W t n,hCenter t n⟩)
  have hOne (t : A) : constantCoeff (F t) = 1 := by
    simp only [← coeff_zero_eq_constantCoeff_apply, F, coeff_mk]
    apply Subtype.ext
    change W t 0 = 1
    simp [W, partialWick_one]
  have hTop : ∀ᶠ t : A in 𝓝 0, ∀ n, 4*M < n → coeff n (F t) = 0 :=
    hScalar.mono fun t ht n hn => by
      simp only [F, coeff_mk]
      apply Subtype.ext
      change W t n = 0
      simp only [W, pow_eq_zero_of_scalarPart_eq_zero_of_le ht (by omega : 4*M+1 ≤ n),
        map_zero, smul_zero]
  have hCont (n : ℕ) : ContinuousAt (fun t => coeff n (F t)) 0 := by
    simp only [F, coeff_mk]
    change ContinuousAt (fun t => (⟨W t n,hCenter t n⟩ : B)) 0
    apply ContinuousAt.codRestrict
    have hp := packet9PilotCoordsLinearMap (partialWick C) (packet9PilotCoordsPow hAt n)
    have hw := packet9PilotCoordsSmul (analyticAt_const (v := ((n.factorial : ℂ)⁻¹))) hp
    have hEq : (fun t => W t n) = fun t =>
        ∑ u, (basis M).coord u (W t n) • basis M u :=
      funext fun t => ((basis M).sum_repr (W t n)).symm
    rw [hEq]
    apply AnalyticAt.continuousAt (𝕜 := ℂ)
    apply Finset.analyticAt_fun_sum
    intro u _
    let L : ℂ →L[ℂ] Alg M := (ContinuousLinearMap.id ℂ ℂ).smulRight (basis M u)
    change AnalyticAt ℂ (L ∘ fun t => (basis M).coord u (W t n)) 0
    exact (L.analyticAt _).comp (hw u)
  have hMap (t : A) :
      PowerSeries.map S.val.toRingHom (F t) = firstSourceExternalMomentSeries (partialWick C) (X t) := by
    ext n
    simp only [coeff_map, F, coeff_mk, firstSourceExternalMomentSeries]
    rfl
  have hEq (t : A) (n : ℕ) :
      (S.val (firstSourceOrdinaryLogCoefficient (F t) n)) = stepLogCoefficient C (X t) n := by
    rw [firstSourceOrdinaryLogCoefficient_map_algHom, hMap]
    rfl
  have hX₀ : scalarPart (X 0) = 0 := hScalar.self_of_nhds
  have hSplitEven : parityMap _ (splitAlg (X 0)) = splitAlg (X 0) := by
    unfold splitAlg
    rw [Packet7R1.parityMap_exteriorMap, hEven 0]
  have hLog : Summable (fun n => ‖firstSourceOrdinaryLogCoefficient (F 0) n‖) := by
    exact (summable_norm_stepLogCoefficient_of_vacuumLog C hX₀ hSplitEven hSum).congr
      (fun n => (congrArg (fun x : Alg M => ‖x‖) (hEq 0 n)).symm)
  obtain ⟨E,hE,hEnv⟩ := @log_of_finiteMoments A inferInstance 0 B centerNorm centerOne
    centerAlgebra centerComplete centerRat centerTower F (4*M) hOne hTop hCont hLog
  let read (u : Finset (Fin (4*M))) : Alg M →L[ℂ] ℂ :=
    ((basis M).coord u).toContinuousLinearMap
  choose Bnd hBnd hRead using fun u => (read u).bound
  refine ⟨fun u n => Bnd u * E n, fun u => hE.mul_left _, ?_⟩
  filter_upwards [hEnv] with t ht n u
  have hNorm : ‖stepLogCoefficient C (X t) n‖ ≤ E n := by
    rw [← hEq]
    exact ht n
  exact (hRead u (stepLogCoefficient C (X t) n)).trans
    (mul_le_mul_of_nonneg_left hNorm (hBnd u).le)

/-- At zero amplitude the prepared history is independent of the
number and profiles of its source slots. -/
theorem finiteWindowAmplitudeHistory_zero_eq_ordinaryAmplitudeHistory
    (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) :
    packet9PilotAmplitudeHistory w g J 0 j =
      packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j := by
  induction j with
  | zero => simp only [TwoRun.pilotAmplitudeHistory_zero_at_uv]
  | succ j ih => simp only [packet9PilotAmplitudeHistory, ih]

section

attribute [local instance] resumFinite resumNormed resumAlgebra

private theorem shellLog_analyticDisc_of_analyticInput {n m : ℕ}
    (C : Fin n → ℂ) (X : (Fin m → ℂ) → Alg n)
    (hX : Packet9FiniteWindowAlgCoordsAnalytic X 0) :
    ∃ R > 0, ∀ r u, AnalyticOnNhd ℂ (fun t => (basis n).coord u
      (stepLogCoefficient C (X t) r)) (ball 0 R) := by
  let : IsTopologicalAddGroup (Alg n) := SeminormedAddCommGroup.toIsTopologicalAddGroup
  let : IsBoundedSMul ℂ (Alg n) := IsBoundedSMul.of_norm_smul_le (resumAlgebra n).norm_smul_le
  let : ContinuousSMul ℂ (Alg n) := IsBoundedSMul.continuousSMul
  let : FiniteDimensional ℂ (Alg n) := Module.Finite.of_basis (basis n)
  have he : ∀ᶠ t : Fin m → ℂ in 𝓝 0, ∀ u : Finset (Fin (4*n)),
      AnalyticAt ℂ (fun v => (basis n).coord u (X v)) t :=
    eventually_all.mpr fun u => (hX u).eventually_analyticAt
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨R, hR, fun r u t ht => ?_⟩
  have hXA : AnalyticAt ℂ X t := by
    have hb : X = fun v => ∑ u, (basis n).coord u (X v) • basis n u := by
      funext v
      exact ((basis n).sum_repr (X v)).symm
    rw [hb]
    refine Finset.analyticAt_fun_sum Finset.univ fun u _ => ?_
    let L : ℂ →L[ℂ] Alg n := (ContinuousLinearMap.id ℂ ℂ).smulRight (basis n u)
    exact (L.analyticAt _).comp (hball ht u)
  let F := (partialWick C).toContinuousLinearMap
  let read := ((basis n).coord u).toContinuousLinearMap
  exact (read.analyticAt _).comp (Packet3.vacuumPlanarSpatial_logOrder_analyticAt F hXA r)

end

/-- At a fixed receiving window, absolute summability of the
zero-amplitude vacuum log gives analytic orders and summable envelopes
for all logarithmic coordinates on one amplitude ball. Moment polynomials
use the dummy activity variable and the actual shell covariance throughout. -/
theorem finiteWindowPreparedLogOrder_envelope_of_zeroVacuumSummable_and_vacuumPrefix
    (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin m → PilotEntry w → ℂ) (j : ℕ)
    (hVacPrefix : ∀ k ≤ j, scalarPart (packet9PilotAmplitudeHistory w g J 0 k) ≠ 0) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let C := P.shellCovariance c w.L j z
    let V (t : Fin m → ℂ) := packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j
    let X (t : Fin m → ℂ) := substitute (gmt20NativeShellInput P c w.L z (logNormalized (V t)))
    let X₀ := substitute (gmt20NativeShellInput P c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))
    Summable (fun n => ‖scalarPart (stepLogCoefficient C X₀ n)‖) →
    ∃ R > 0, ∃ E : Finset (Fin (4*irDim c w.L)) → ℕ → ℝ, (∀ u, Summable (E u)) ∧
      (∀ n u, AnalyticOnNhd ℂ (fun t => (basis _).coord u (stepLogCoefficient C (X t) n))
        (ball 0 R)) ∧ ∀ t ∈ ball (0 : Fin m → ℂ) R, scalarPart (V t) ≠ 0 ∧
        ∀ n u, ‖(basis _).coord u (stepLogCoefficient C (X t) n)‖ ≤ E u n := by
  intro c P z C V X X₀ hSum
  have hX₀ : X 0 = X₀ := by
    unfold X X₀ V
    have hA : (fun (i : Fin m) (e : PilotEntry w) => (0 : Fin m → ℂ) i * a i e) = 0 := by
      funext i e
      exact zero_mul _
    rw [hA, finiteWindowAmplitudeHistory_zero_eq_ordinaryAmplitudeHistory w g J j]
  rw [← hX₀] at hSum
  let A : (Fin m → ℂ) →L[ℂ] (Fin m → PilotEntry w → ℂ) :=
    ({ toFun := fun t i e => t i * a i e
       map_add' := by intro x y; ext i e; exact add_mul _ _ _
       map_smul' := by intro k x; ext i e; exact mul_assoc _ _ _ } :
      (Fin m → ℂ) →ₗ[ℂ] (Fin m → PilotEntry w → ℂ)).toContinuousLinearMap
  have hV := packet9PilotAmplitudeHistory_algCoordsAnalytic_of_vacuumPrefix w g J j
    (fun k hk => hVacPrefix k hk.le)
  have hv := hVacPrefix j le_rfl
  have hZero : A 0 = 0 := map_zero A
  have hPrep := packet9PilotAmplitudeShellInput_algCoordsAnalytic w g J j hV hv
  have hAt : Packet9FiniteWindowAlgCoordsAnalytic X 0 := by
    intro u
    have hx := packet9PilotCoordsLinearMap substitute.toLinearMap hPrep u
    have hcenter : AnalyticAt ℂ (fun Y => (basis _).coord u
        (substitute (gmt20NativeShellInput P c w.L z
          (logNormalized (packet9PilotAmplitudeHistory w g J Y j))))) (A 0) := hZero.symm ▸ hx
    exact hcenter.comp (A.analyticAt 0)
  have hVac : ∀ᶠ t : Fin m → ℂ in 𝓝 0, scalarPart (V t) ≠ 0 := by
    have hc : AnalyticAt ℂ (fun Y => scalarPart (packet9PilotAmplitudeHistory w g J Y j)) (A 0) :=
      hZero.symm ▸ hV ∅
    apply (hc.comp (A.analyticAt 0)).continuousAt.eventually_ne
    simpa only [Function.comp_apply, hZero] using hv
  have hScalar : ∀ᶠ t : Fin m → ℂ in 𝓝 0, scalarPart (X t) = 0 := hVac.mono fun t ht => by
    unfold X
    rw [scalarPart_substitute]
    exact gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero P c w.L z _
      (scalarPart_logNormalized ht)
  have hEven (t : Fin m → ℂ) : Packet9ReferenceEven (X t) := by
    apply packet9ReferenceSubstitute_even
    apply packet9ReferenceShellInput_even
    exact packet9HistoryLogNormalized_even
      (packet8_finiteWindowAmplitudeHistory_even w g J (fun i e => t i * a i e) j)
  obtain ⟨E,hE,hEnv⟩ := shellLog_envelope_of_zeroVacuumSummable C X hAt hScalar hEven hSum
  obtain ⟨R₁,hR₁,hBall⟩ := Metric.mem_nhds_iff.mp (hVac.and hEnv)
  obtain ⟨R₂,hR₂,hAnalytic⟩ := shellLog_analyticDisc_of_analyticInput C X hAt
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, E, hE, ?_, ?_⟩
  · exact fun n u t ht => hAnalytic n u t (ball_subset_ball (min_le_right ..) ht)
  · exact fun t ht => hBall (ball_subset_ball (min_le_left ..) ht)

/-- At a fixed regular receiving window, absolute summability of the
zero-amplitude vacuum log gives summable envelopes for all logarithmic
coordinates on one amplitude ball. Moment polynomials use the dummy
activity variable and the actual shell covariance throughout. -/
theorem finiteWindowPreparedLogOrder_envelope_of_zeroVacuumSummable
    (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin m → PilotEntry w → ℂ) (j : ℕ) (hj : j < jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let C := P.shellCovariance c w.L j z
    let V (t : Fin m → ℂ) := packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j
    let X (t : Fin m → ℂ) := substitute (gmt20NativeShellInput P c w.L z (logNormalized (V t)))
    let X₀ := substitute (gmt20NativeShellInput P c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))
    Summable (fun n => ‖scalarPart (stepLogCoefficient C X₀ n)‖) →
    ∃ R > 0, ∃ E : Finset (Fin (4*irDim c w.L)) → ℕ → ℝ, (∀ u, Summable (E u)) ∧
      ∀ t ∈ ball (0 : Fin m → ℂ) R, scalarPart (V t) ≠ 0 ∧
        ∀ n u, ‖(basis _).coord u (stepLogCoefficient C (X t) n)‖ ≤ E u n := by
  intro c P z C V X X₀ hSum
  obtain ⟨R,hR,E,hE,_,hVal⟩ :=
    finiteWindowPreparedLogOrder_envelope_of_zeroVacuumSummable_and_vacuumPrefix w g J a j
      (fun k hk => packet9PilotAmplitudeVacuum_ne_zero w g J hreg k (hk.trans hj.le)) hSum
  exact ⟨R,hR,E,hE,hVal⟩

/-- One ball supplies the vacuum guard, analytic orders and summable
value bounds required by the divided marked successor. At the scalar
coordinate the divisor contributes the zeroth power. -/
theorem finiteWindowPreparedDividedLogOrder_ballEnvelope_of_zeroVacuumSummable_and_vacuumPrefix
    (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin m → PilotEntry w → ℂ) (j : ℕ)
    (hVacPrefix : ∀ k ≤ j, scalarPart (packet9PilotAmplitudeHistory w g J 0 k) ≠ 0) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let ζ := 1 + zAt w g (j+1)
    let C := P.shellCovariance c w.L j z
    let V (t : Fin m → ℂ) := packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j
    let X (t : Fin m → ℂ) := substitute (gmt20NativeShellInput P c w.L z (logNormalized (V t)))
    let X₀ := substitute (gmt20NativeShellInput P c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))
    let L (r : ℕ) (u : Finset (Fin (4*irDim c w.L))) (t : Fin m → ℂ) :=
      (basis _).coord u (stepLogCoefficient C (X t) (r+1))
    Summable (fun n => ‖scalarPart (stepLogCoefficient C X₀ n)‖) →
    ∃ R > 0, ∃ E : Finset (Fin (4*irDim c w.L)) → ℕ → ℝ, (∀ u, Summable (E u)) ∧
      (∀ᶠ t : Fin m → ℂ in 𝓝 0, scalarPart (V t) ≠ 0 ∧
        Summable (fun n => ‖scalarPart (stepLogCoefficient C (X t) n)‖)) ∧
      ∀ r u, AnalyticOnNhd ℂ (L r u) (ball 0 R) ∧
        ∀ t ∈ ball (0 : Fin m → ℂ) R, ‖ζ⁻¹ ^ (u.card/2) * L r u t‖ ≤ E u r := by
  intro c P z ζ C V X X₀ L hSum
  obtain ⟨R,hR,E,hE,hAnalytic,hVal⟩ :=
    finiteWindowPreparedLogOrder_envelope_of_zeroVacuumSummable_and_vacuumPrefix
      w g J a j hVacPrefix hSum
  let E' (u : Finset (Fin (4*irDim c w.L))) (r : ℕ) := ‖ζ⁻¹ ^ (u.card/2)‖ * E u (r+1)
  refine ⟨R,hR,E',fun u => ((summable_nat_add_iff 1).2 (hE u)).mul_left _,?_,?_⟩
  · filter_upwards [ball_mem_nhds (0 : Fin m → ℂ) hR] with t ht
    refine ⟨(hVal t ht).1, (hE ∅).of_nonneg_of_le (fun _ => norm_nonneg _) ?_⟩
    exact fun n => (hVal t ht).2 n ∅
  · intro r u
    refine ⟨hAnalytic (r+1) u, fun t ht => ?_⟩
    unfold L E'
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hVal t ht).2 (r+1) u) (norm_nonneg _)

/-- One ball supplies the vacuum guard, analytic orders and summable
value bounds required by the divided marked successor. At the scalar
coordinate the divisor contributes the zeroth power. -/
theorem finiteWindowPreparedDividedLogOrder_ballEnvelope_of_zeroVacuumSummable
    (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin m → PilotEntry w → ℂ) (j : ℕ) (hj : j < jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let ζ := 1 + zAt w g (j+1)
    let C := P.shellCovariance c w.L j z
    let V (t : Fin m → ℂ) := packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j
    let X (t : Fin m → ℂ) := substitute (gmt20NativeShellInput P c w.L z (logNormalized (V t)))
    let X₀ := substitute (gmt20NativeShellInput P c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))
    let L (r : ℕ) (u : Finset (Fin (4*irDim c w.L))) (t : Fin m → ℂ) :=
      (basis _).coord u (stepLogCoefficient C (X t) (r+1))
    Summable (fun n => ‖scalarPart (stepLogCoefficient C X₀ n)‖) →
    ∃ R > 0, ∃ E : Finset (Fin (4*irDim c w.L)) → ℕ → ℝ, (∀ u, Summable (E u)) ∧
      (∀ᶠ t : Fin m → ℂ in 𝓝 0, scalarPart (V t) ≠ 0 ∧
        Summable (fun n => ‖scalarPart (stepLogCoefficient C (X t) n)‖)) ∧
      ∀ r u, AnalyticOnNhd ℂ (L r u) (ball 0 R) ∧
        ∀ t ∈ ball (0 : Fin m → ℂ) R, ‖ζ⁻¹ ^ (u.card/2) * L r u t‖ ≤ E u r := by
  exact finiteWindowPreparedDividedLogOrder_ballEnvelope_of_zeroVacuumSummable_and_vacuumPrefix
    w g J a j (fun k hk => packet9PilotAmplitudeVacuum_ne_zero w g J hreg k (hk.trans hj.le))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
