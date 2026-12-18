-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedModeBlocks
import all TiltedIsing.Impl.RG.FiniteWindowMarkedModeBlocks
import all TiltedIsing.Impl.RG.FiniteWindowModeSum
import all TiltedIsing.Impl.RG.FiniteWindowMarkedModeShape
import all TiltedIsing.Impl.RG.FiniteWindowMarkedTestModes
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTransferCovariance
import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea

public section

open MeasureTheory
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock
open TwoRun TwoRun.PlaneContract

private theorem markedTransferProduct_ne_one_of_sum_ne_zero {m : ℕ} (T : ℝ) (hT : 0 < T)
    (q : Fin m → ℤ × ℤ) (hq : ∑ i, q i ≠ 0) :
    ∃ x, (∏ i, finiteWindowTransferCharacter T x (q i)) ≠ 1 := by
  classical
  letI : Fact (0 < T) := ⟨hT⟩
  by_contra! h
  have hPhase (z : ReferenceUVSquareTorus T) :
      referenceUV_densityPhase T (-(∑ i, q i)) z = 1 := by
    have he := congrArg Inv.inv (h (referenceUV_squareCellLift T z))
    rw [← Finset.prod_inv_distrib, inv_one] at he
    simp_rw [markedTransferCharacter_eq_densityPhase, referenceUV_squareCellLift_quotient] at he
    rwa [markedDensityPhase_prod, Finset.sum_neg_distrib] at he
  have he := referenceUV_densityPhase_integral T (-(∑ i, q i))
  simp_rw [hPhase] at he
  rw [ite_eq_right (neg_ne_zero.mpr hq), integral_const, Measure.real_def,
    referenceUV_squareTorus_haarArea T hT, ENNReal.toReal_ofReal (sq_nonneg T),
    Complex.real_smul, mul_one, Complex.ofReal_pow] at he
  exact (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hT.ne')) he

/-- At a regular finite window the scalar shell annihilates every labelled block whose
ordered incoming transfers have nonzero sum. The chirality filter is independent of
the translation and may be imposed on each slot. -/
theorem packet9WindowShell_mixedDerivative_eq_zero_of_nonconserving
    (w : Window) (g : ℝ) {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (j : ℕ) (hj : j < jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (q : Fin m → ℤ × ℤ) (hq : ∑ i, q i ≠ 0) (χ : Fin m → Bool) :
    gmt20MixedDerivative (fun t => packet9PilotAmplitudeShell w g J j
      (fun i e => if decide (e.2.2 = 1) = χ i ∧ e.2.1.val - e.1.val = q i then t i else 0)) = 0 := by
  classical
  let p : Fin m → PilotEntry w → ℂ := fun i e =>
    if decide (e.2.2 = 1) = χ i ∧ e.2.1.val - e.1.val = q i then 1 else 0
  let f := packet9PilotAmplitudeShell w g J j
  let L := modeAmplitudeAllLinearMap p
  let F (t : Fin m → ℂ) := f (L t)
  have hF : AnalyticAt ℂ F 0 := by
    have h := packet9PilotAmplitudeShell_analyticAt_of_regular w g J hreg j
    exact ((map_zero L).symm ▸ h).comp (L.analyticAt 0)
  obtain ⟨x,hx⟩ := markedTransferProduct_ne_one_of_sum_ne_zero w.L w.pos q hq
  let a (i : Fin m) := finiteWindowTransferCharacter w.L x (q i)
  let scale : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) :=
    ({ toFun := fun t i => a i * t i
       map_add' := by intro t v; ext i; exact mul_add _ _ _
       map_smul' := by intro k t; ext i; exact mul_left_comm _ _ _ } :
      (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ)).toContinuousLinearMap
  have hScalar (V : Alg (irDim (packet7InitialRadius w.D) w.L)) :
      scalarPart (nativeOrdinaryTranslate (packet7InitialRadius w.D) w.L w.L x V) = scalarPart V := by
    unfold nativeOrdinaryTranslate
    rw [show scalarPart = (basis _).coord ∅ from rfl]
    simp only [Module.Basis.coord_apply, repr_torus, Finset.prod_empty, one_mul]
  have hTranslate (b : Fin m → PilotEntry w → ℂ) :
      f (fun i e => finiteWindowTransferCharacter w.L x (e.2.1.val - e.1.val) * b i e) = f b := by
    have hHist (k : ℕ) := finiteWindow_amplitudeHistory_translate w g J b k w.L x hModes
    unfold f packet9PilotAmplitudeShell
    simp only [ite_eq_left hj]
    rw [← hHist (j+1), ← hHist j, ← translate_logShellInput, hScalar, hScalar]
  have hEq (t : Fin m → ℂ) : F (scale t) = F t := by
    unfold F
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
  simpa [F, f, L, modeAmplitudeAllLinearMap, p, mul_ite] using hZero

/-- The ordered transfer-and-chirality expansion of the actual scalar shell retains
only zero-total-transfer blocks, as in the single-Haar profile read. -/
theorem packet9WindowShell_mixedDerivative_eq_conservingBlocks
    (w : Window) (g : ℝ) {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (j : ℕ) (hj : j < jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L) :
    let label (e : PilotEntry w) := (decide (e.2.2 = 1), e.2.1.val - e.1.val)
    let S : Finset (Bool × (ℤ × ℤ)) := Finset.univ.image label
    gmt20MixedDerivative (shell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j) =
      ∑ q ∈ (Fintype.piFinset (fun _ : Fin m => S)).filter (fun q => ∑ i, (q i).2 = 0),
        gmt20MixedDerivative (fun t => packet9PilotAmplitudeShell w g J j
          (fun i e => if label e = q i then t i else 0)) := by
  classical
  intro label S
  let eval (q : Fin m → Bool × (ℤ × ℤ)) :=
    gmt20MixedDerivative (fun t => packet9PilotAmplitudeShell w g J j
      (fun i e => if label e = q i then t i else 0))
  let I := Fintype.piFinset (fun _ : Fin m => S)
  change _ = ∑ q ∈ I.filter (fun q => ∑ i, (q i).2 = 0), eval q
  have hAll : gmt20MixedDerivative (shell w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j) =
      ∑ q ∈ I, eval q :=
    packet9WindowShell_mixedDerivative_eq_transferChirality_sum w g J j hj hreg
  have hZero (q : Fin m → Bool × (ℤ × ℤ)) (hq : ∑ i, (q i).2 ≠ 0) : eval q = 0 := by
    let A (t : Fin m → ℂ) (i : Fin m) (e : PilotEntry w) :=
      if label e = q i then t i else 0
    let B (t : Fin m → ℂ) (i : Fin m) (e : PilotEntry w) :=
      if decide (e.2.2 = 1) = (q i).1 ∧ e.2.1.val - e.1.val = (q i).2 then t i else 0
    have hAB : A = B := by
      funext t i e
      have hPair : label e = q i ↔
          decide (e.2.2 = 1) = (q i).1 ∧ e.2.1.val - e.1.val = (q i).2 := Prod.ext_iff
      exact if_congr hPair rfl rfl
    change gmt20MixedDerivative (fun t => packet9PilotAmplitudeShell w g J j (A t)) = 0
    rw [hAB]
    exact packet9WindowShell_mixedDerivative_eq_zero_of_nonconserving w g J j hj hreg hModes
        (fun i => (q i).2) hq (fun i => (q i).1)
  rw [hAll, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : ∑ i, (q i).2 = 0
  · rw [ite_eq_left hq]
  · rw [ite_eq_right hq, hZero q hq]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
