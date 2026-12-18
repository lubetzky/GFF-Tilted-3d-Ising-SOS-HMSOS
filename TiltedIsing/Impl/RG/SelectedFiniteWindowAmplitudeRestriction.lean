-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAllocatedVertexRead
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! # Restricting the physical amplitude history to selected source slots -/

public section

open scoped BigOperators SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private noncomputable def extendAmplitude {m n : ℕ} (σ : Fin n → Fin m) :
    (Fin n → ℂ) →L[ℂ] (Fin m → ℂ) :=
  ∑ l, (ContinuousLinearMap.proj l : (Fin n → ℂ) →L[ℂ] ℂ).smulRight (Pi.single (σ l) 1)

private theorem extendAmplitude_apply {m n : ℕ} (σ : Fin n → Fin m)
    (t : Fin n → ℂ) (i : Fin m) :
    extendAmplitude σ t i = ∑ l, if σ l = i then t l else 0 := by
  classical
  simp only [extendAmplitude, sum_apply, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  exact Finset.sum_congr rfl fun l _ => by
    by_cases h : σ l = i
    · simp [h]
    · simp [h, Ne.symm h]

private theorem extendAmplitude_inside {m n : ℕ} (σ : Fin n → Fin m)
    (hσ : Function.Injective σ) (t : Fin n → ℂ) (l : Fin n) :
    extendAmplitude σ t (σ l) = t l := by
  classical
  rw [extendAmplitude_apply, Finset.sum_eq_single l]
  · simp
  · intro k _ hk
    exact ite_eq_right fun h => hk (hσ h)
  · simp

private theorem extendAmplitude_single {m n : ℕ} (σ : Fin n → Fin m) (l : Fin n) :
    extendAmplitude σ (Pi.single l 1) = Pi.single (σ l) 1 := by
  classical
  ext i
  simp only [extendAmplitude_apply, Pi.single_apply]
  rw [Finset.sum_eq_single l]
  · by_cases h : i = σ l
    · simp [h]
    · simp [h, Ne.symm h]
  · intro k _ hk
    simp [hk]
  · simp

private theorem pilotAmplitudeHistory_extend {m n : ℕ} (w : Window) (g : ℝ)
    (σ : Fin n → Fin m) (hσ : Function.Injective σ)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (A : Fin m → PilotEntry w → ℂ) (t : Fin n → ℂ) (j : ℕ) :
    packet9PilotAmplitudeHistory w g J (fun i e => extendAmplitude σ t i * A i e) j =
    packet9PilotAmplitudeHistory w g (J ∘ σ) (fun l e => t l * A (σ l) e) j := by
  classical
  induction j with
  | zero =>
    let f (i : Fin m) := ∑ e : PilotEntry w,
      ((extendAmplitude σ t i * A i e) * (packet9InitialDensity w.D g e.2.2)⁻¹) •
        packet9Actual21ModeTerm w.D w.L w.M J i e.1 e.2.1 e.2.2
    let s := Finset.univ.image σ
    have hf (i : Fin m) (hi : i ∉ s) : f i = 0 := by
      have hZero : extendAmplitude σ t i = 0 := by
        rw [extendAmplitude_apply]
        apply Finset.sum_eq_zero
        intro l hl
        have hn : σ l ≠ i := fun h => hi (Finset.mem_image.mpr ⟨l,hl,h⟩)
        exact ite_eq_right hn
      simp [f, hZero]
    have hSum : (∑ i, f i) = ∑ l, f (σ l) := by
      rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hf i hi)]
      exact Finset.sum_image (fun a _ b _ h => hσ h)
    have hSources : (∑ i, f i) = ∑ l : Fin n, ∑ e : PilotEntry w,
        ((t l * A (σ l) e) * (packet9InitialDensity w.D g e.2.2)⁻¹) •
          packet9Actual21ModeTerm w.D w.L w.M (J ∘ σ) l e.1 e.2.1 e.2.2 := by
      rw [hSum]
      apply Finset.sum_congr rfl
      intro l _
      simp only [f, extendAmplitude_inside σ hσ]
      rfl
    unfold packet9PilotAmplitudeHistory packet9PilotUVModeWeight
    dsimp only
    rw [show (∑ i, ∑ e : PilotEntry w,
        ((extendAmplitude σ t i * A i e) * (packet9InitialDensity w.D g e.2.2)⁻¹) •
          packet9Actual21ModeTerm w.D w.L w.M J i e.1 e.2.1 e.2.2) = ∑ i, f i from rfl,
      hSources]
  | succ j ih =>
    simp only [packet9PilotAmplitudeHistory, ih]

/-- The masked sector jet of an amplitude history equals the jet formed
with only the chosen source slots. Directions, profiles and mode
amplitudes are all restricted through the same injection. -/
theorem finiteWindowPartialAmplitudeJet_eq_restricted
    (w : Window) (g : ℝ) (j : ℕ) {m n : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (A : Fin m → PilotEntry w → ℂ) (σ : Fin n → Fin m) (hσ : Function.Injective σ)
    (read : Alg (irDim (packet7InitialRadius w.D) w.L) → ℂ) :
    let c := packet7InitialRadius w.D
    let z := zAt w g j
    let prep := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L z
    let X (t : Fin m → ℂ) := read (prep
      (logNormalized (packet9PilotAmplitudeHistory w g J (fun i e => t i * A i e) j)))
    AnalyticAt ℂ X 0 →
    iteratedFDeriv ℂ n X 0 (fun l => Pi.single (σ l) 1) =
      gmt20MixedDerivative (fun t : Fin n → ℂ => read (prep (logNormalized
        (packet9PilotAmplitudeHistory w g (J ∘ σ) (fun l e => t l * A (σ l) e) j)))) := by
  intro c z prep X hX
  let L := extendAmplitude σ
  have hComp : (fun t : Fin n → ℂ => read (prep (logNormalized
      (packet9PilotAmplitudeHistory w g (J ∘ σ) (fun l e => t l * A (σ l) e) j)))) = X ∘ L :=
    funext fun t => congrArg (read ∘ prep ∘ logNormalized)
      (pilotAmplitudeHistory_extend w g σ hσ J A t j).symm
  obtain ⟨p,r,hp⟩ := hX
  have hp' : HasFPowerSeriesOnBall X p (L 0) r := by simpa only [map_zero] using hp
  have hc := HasFPowerSeriesOnBall.compContinuousLinearMap (u := L) (x := 0) hp'
  rw [hComp, gmt20MixedDerivative, hp.iteratedFDeriv_eq_sum_of_completeSpace,
    hc.iteratedFDeriv_eq_sum_of_completeSpace]
  apply Finset.sum_congr rfl
  intro e _
  simp only [FormalMultilinearSeries.compContinuousLinearMap, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    L, extendAmplitude_single]

/-- Signed prepared rows for the restrictions of the physical history
supply all mixed allocations used in the scalar shell. -/
theorem finiteWindowGroupedMixedAllocation_hasSum_of_restrictedJets
    (w : Window) (g : ℝ) (j k : ℕ) (hj : j ≤ jointStop w) (U : SelectedPlaneWords)
    (col : Fin 2 → Fin 3) (q : Fin 2 → ℤ × ℤ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (A : Fin 2 → PilotEntry w → ℂ)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    let prep := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
    let X (t : Fin 2 → ℂ) := prep
      (logNormalized (packet9PilotAmplitudeHistory w g J (fun i e => t i * A i e) j))
    (∀ (n : ℕ) (σ : Fin n → Fin 2), StrictMono σ → ∀ u,
      HasSum (fun p : SelectedScalarInputWord => b.coord u (Q
        (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
          (q ∘ σ) (U p.1.val n p.2 (col ∘ σ)))))
        (gmt20MixedDerivative (fun t : Fin n → ℂ => b.coord u (Q (prep (logNormalized
          (packet9PilotAmplitudeHistory w g (J ∘ σ) (fun l e => t l * A (σ l) e) j))))))) →
    ∀ (i l h : Fin k) u, HasSum (fun p : SelectedScalarInputWord => b.coord u
      (Q (finiteWindowAllocatedTransferWord w U col q (![l,i] : Fin 2 → Fin k) h p)))
      (b.coord u (Q (finiteWindowGroupedMixedVertex k X i l h))) := by
  intro c Q b prep X hReads
  let L : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → PilotEntry w → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun e =>
      A i e • ContinuousLinearMap.proj i
  have hL (t : Fin 2 → ℂ) (i : Fin 2) (e : PilotEntry w) : L t i e = t i * A i e := by
    change A i e * t i = t i * A i e
    exact mul_comm _ _
  let Y (A' : Fin 2 → PilotEntry w → ℂ) :=
    prep (logNormalized (packet9PilotAmplitudeHistory w g J A' j))
  have hPrep : Packet9FiniteWindowAlgCoordsAnalytic Y 0 :=
    packet9PilotAmplitudeShellInput_algCoordsAnalytic w g J j
      (packet9PilotAmplitudeHistory_algCoordsAnalytic w g J hreg j hj)
      (packet9PilotAmplitudeVacuum_ne_zero w g J hreg j hj)
  have hMasked := packet9PilotCoordsLinearMap Q.toLinearMap hPrep
  have hEq (t) : X t = Y (L t) := by
    have hAmp : L t = fun i e => t i * A i e := funext fun i => funext (hL t i)
    rw [hAmp]
  have hX (u) : AnalyticAt ℂ (fun t => b.coord u (Q (X t))) 0 := by
    simp only [hEq]
    exact (hMasked u).comp_of_eq (L.analyticAt 0) L.map_zero
  apply finiteWindowGroupedMixedAllocation_hasSum_of_sectorJets w j k U col q X
  intro n σ hσ u
  rw [finiteWindowPartialAmplitudeJet_eq_restricted w g j J A σ hσ.injective
    (fun Y => b.coord u (Q Y)) (hX u)]
  exact hReads n σ hσ u

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
