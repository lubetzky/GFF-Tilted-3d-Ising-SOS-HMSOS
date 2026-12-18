-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedTransfer
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPeriodicFixedColour
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import all TiltedIsing.Impl.Reference.C3WardUVScalarRiemann
import TiltedIsing.Impl.RG.ReferenceDensityShellConvolution

/-! # Independent source-slot weights in the Route B finite-window read -/

public section

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

private theorem pilotAmplitudeShell_eq_of_modeCoefficients
    (w : Window) (g : ℝ) (j : ℕ)
    (J K : Fin 2 → Bool → 𝓢(Pl, ℂ)) (A B : Fin 2 → PilotEntry w → ℂ)
    (h : ∀ i (e : PilotEntry w), A i e *
      packet9Actual21ModeCoefficient w.D w.L J i e.1 e.2.1 e.2.2 =
      B i e * packet9Actual21ModeCoefficient w.D w.L K i e.1 e.2.1 e.2.2) :
    packet9PilotAmplitudeShell w g J j A = packet9PilotAmplitudeShell w g K j B := by
  classical
  have hist (A B : Fin 2 → PilotEntry w → ℂ)
      (h : ∀ i (e : PilotEntry w), A i e *
        packet9Actual21ModeCoefficient w.D w.L J i e.1 e.2.1 e.2.2 =
        B i e * packet9Actual21ModeCoefficient w.D w.L K i e.1 e.2.1 e.2.2)
      (k : ℕ) : packet9PilotAmplitudeHistory w g J A k =
        packet9PilotAmplitudeHistory w g K B k := by
    induction k with
    | zero =>
        let source (J : Fin 2 → Bool → 𝓢(Pl, ℂ)) (A : Fin 2 → PilotEntry w → ℂ) :=
          ∑ i : Fin 2, ∑ e : PilotEntry w, (A i e * (packet9InitialDensity w.D g e.2.2)⁻¹) •
            packet9Actual21ModeTerm w.D w.L w.M J i e.1 e.2.1 e.2.2
        have hSource : source J A = source K B := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro e _
          simp only [packet9Actual21ModeTerm, smul_smul]
          rw [mul_right_comm _ ((packet9InitialDensity w.D g e.2.2)⁻¹), h i e,
            mul_right_comm]
        let P := packet7C3Parameters w.D
        let c := packet7InitialRadius w.D
        let run (X : Alg (irDim (gmt20NativeUVRadius w.M) w.L)) :=
          gmt20NativeRestrictModes (gmt20NativeUVRadius w.M) c w.L
            (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c w.L w.M)
              (expTrunc (substitute
                (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (g : ℂ) w.L w.M + X))))
        change run (source J A) = run (source K B)
        exact congrArg run hSource
    | succ k ih =>
        simp only [packet9PilotAmplitudeHistory, ih]
  have hZero (k : ℕ) : packet9PilotAmplitudeHistory w g J 0 k =
      packet9PilotAmplitudeHistory w g K 0 k :=
    hist 0 0 (by intro i e; simp) k
  simp only [packet9PilotAmplitudeShell, hist A B h, hZero]

/-- The two source slots split independently on a flat finite-window
probe. The calibrated amplitude of a colour is its own profile Fourier
value times its chirality coefficient, including at a zero total mode. -/
theorem routeB_mixedShell_eq_sum_orderedColourProfiles
    (w : Window) (g : ℝ) (j : ℕ) (hj : j < jointStop w)
    (c : Fin 3 → Bool → ℂ) (a : Profiles 2) (F : 𝓢(Pl, ℂ)) :
    let p (e : PilotEntry w) := (packet7C3Parameters w.D).modeMomentum w.L e.2.1.val -
      (packet7C3Parameters w.D).modeMomentum w.L e.1.val
    let J₀ (_ : Fin 2) (_ : Bool) := F
    let Jcol (col : Colour) := packet8CoupledProfiles (c (col 0)) (c (col 1))
      (a 0 (col 0)) (a 1 (col 1))
    (∀ e, packet8ProfileFourier F (p e) = 1) →
    ScalarHistoryRegularity w g (packet9BareProfileFourier J₀ (packet9InitialDensity w.D g))
      (jointStop w) →
    gmt20MixedDerivative (shell w g
      (packet9BareProfileFourier (coupled c a) (packet9InitialDensity w.D g)) j) =
    ∑ col : Colour, gmt20MixedDerivative
      (shell w g (packet9BareProfileFourier (Jcol col) (packet9InitialDensity w.D g)) j) := by
  classical
  intro p J₀ Jcol hFlat hReg
  let A (i : Fin 2) (k : Fin 3) (e : PilotEntry w) :=
    c k (decide (e.2.2 = 1)) * packet8ProfileFourier (a i k) (p e)
  let d (e : PilotEntry w) : ℂ := (((packet7C3Parameters w.D).Z : ℂ) * (w.L : ℂ)^4)⁻¹
  have hCoeff (J : Fin 2 → Bool → 𝓢(Pl, ℂ)) (i : Fin 2) (e : PilotEntry w) :
      packet9Actual21ModeCoefficient w.D w.L J i e.1 e.2.1 e.2.2 =
        d e * packet8ProfileFourier (J i (decide (e.2.2 = 1))) (p e) := by
    rw [packet9Actual21ModeCoefficient, packet9AdaptedSpatialFourierAt_eq_bare w.D w.pos]
    simp only [d, p, packet9BareProfileFourier, inv_one, one_mul, packet8ProfileFourier]
  have hBase (i : Fin 2) (e : PilotEntry w) :
      packet9Actual21ModeCoefficient w.D w.L J₀ i e.1 e.2.1 e.2.2 = d e := by
    rw [hCoeff, show J₀ i (decide (e.2.2 = 1)) = F from rfl, hFlat, mul_one]
  have hFourierSum (i : Fin 2) (e : PilotEntry w) :
      packet8ProfileFourier (coupled c a i (decide (e.2.2 = 1))) (p e) = ∑ k, A i k e := by
    simp only [A, packet8ProfileFourier, coupled, ← SchwartzMap.fourier_coe,
      ← SchwartzMap.fourierTransformCLM_apply ℂ, map_sum, map_smul,
      sum_apply, smul_apply, smul_eq_mul]
  have hFourierCol (col : Colour) (i : Fin 2) (e : PilotEntry w) :
      packet8ProfileFourier (Jcol col i (decide (e.2.2 = 1))) (p e) = A i (col i) e := by
    have hSlot : Jcol col i (decide (e.2.2 = 1)) =
        c (col i) (decide (e.2.2 = 1)) • a i (col i) := by
      fin_cases i <;> rfl
    rw [hSlot]
    simp only [A, packet8ProfileFourier, ← SchwartzMap.fourier_coe,
      ← SchwartzMap.fourierTransformCLM_apply ℂ, map_smul,
      smul_apply, smul_eq_mul]
  have hShell (J : Fin 2 → Bool → 𝓢(Pl, ℂ)) (β : Fin 2 → PilotEntry w → ℂ)
      (hβ : ∀ i e, packet8ProfileFourier (J i (decide (e.2.2 = 1))) (p e) = β i e) :
      (fun t : Fin 2 → ℂ => packet9PilotAmplitudeShell w g J₀ j (fun i e => t i * β i e)) =
        shell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j := by
    funext t
    have h := pilotAmplitudeShell_eq_of_modeCoefficients w g j J₀ J
      (fun i e => t i * β i e) (fun i _ => t i) (by
        intro i e
        rw [hBase, hCoeff, hβ]
        ring)
    have hOne := packet8PilotAmplitudeShell_eq_shell_of_transferMultiplier w g J
      (fun _ _ _ => 1) t j hj
    exact h.trans (by simpa only [mul_one, one_mul] using hOne)
  let F₀ := packet9PilotAmplitudeShell w g J₀ j
  let L (x : Fin 2 → Fin 3 → ℂ) (i : Fin 2) (e : PilotEntry w) :=
    ∑ k, x i k * A i k e
  have hL : AnalyticAt ℂ L 0 := by
    refine AnalyticAt.pi fun i => AnalyticAt.pi fun e => ?_
    refine Finset.analyticAt_fun_sum Finset.univ fun k _ => ?_
    let read := (ContinuousLinearMap.proj k : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj i : (Fin 2 → Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ))
    exact (read.analyticAt _).mul analyticAt_const
  have hL₀ : L 0 = 0 := by ext i e; simp [L]
  have hF₀ : AnalyticAt ℂ F₀ 0 :=
    packet9PilotAmplitudeShell_analyticAt_of_regular w g J₀ hReg j
  have hSplit := gmt20MixedDerivative_modeAmplitude_sum (fun x => F₀ (L x))
    (fun _ _ => 1) ((hL₀.symm ▸ hF₀).comp hL)
  have hAll (t : Fin 2 → ℂ) : L (fun i _ => t i * 1) = fun i e => t i * ∑ k, A i k e := by
    funext i e
    simp only [L, mul_one, Finset.mul_sum]
  have hOne (col : Colour) (t : Fin 2 → ℂ) :
      L (fun i k => if k = col i then t i * 1 else 0) = fun i e => t i * A i (col i) e := by
    funext i e
    simp [L, ite_mul]
  simp only [hAll, hOne, F₀, hShell (coupled c a) _ hFourierSum,
    fun col => hShell (Jcol col) _ (hFourierCol col)] at hSplit
  exact hSplit

/-- The two-slot scalar read is the sum over the ordered colour
occurrences once the corresponding fixed-colour reads are known. -/
theorem routeB_colourWindowRead_of_orderedProfileReads
    (w : Window) (g : ℝ) (j : ℕ) (hj : j < jointStop w)
    (U : SelectedPlaneWords) (c : Fin 3 → Bool → ℂ) (a : Profiles 2) (F : 𝓢(Pl, ℂ)) :
    let p (e : PilotEntry w) := (packet7C3Parameters w.D).modeMomentum w.L e.2.1.val -
      (packet7C3Parameters w.D).modeMomentum w.L e.1.val
    let s := packet7InitialRadius w.D / 2
    let Q := packet7C3Parameters w.D
    let J₀ (_ : Fin 2) (_ : Bool) := F
    let Jcol (col : Colour) := packet8CoupledProfiles (c (col 0)) (c (col 1))
      (a 0 (col 0)) (a 1 (col 1))
    let T (col : Colour) (x : Pos 0 2) := packet8PeriodicShellTest s w.L
      (fun q => packet8ProfileFourier (a 0 (col 0)) (Q.chart q) *
        packet8ProfileFourier (a 1 (col 1)) (-Q.chart q)) (x (.inr 0) - x (.inr 1))
    (∀ e, packet8ProfileFourier F (p e) = 1) →
    ScalarHistoryRegularity w g (packet9BareProfileFourier J₀ (packet9InitialDensity w.D g))
      (jointStop w) →
    (∀ col, HasSum (fun o : SelectedP180ShapeHistory => (s : ℂ)^2 *
      ∫ᵛ x, T col x ∂[Bmul; selectedP180FiniteWindowOccurrenceTerm w g j U ⟨col,o⟩])
      (gmt20MixedDerivative (shell w g (packet9BareProfileFourier (Jcol col)
        (packet9InitialDensity w.D g)) j))) →
    HasSum (fun o : SelectedP180ScalarOccurrence => (s : ℂ)^2 *
      ∫ᵛ x, T o.1 x ∂[Bmul; selectedP180FiniteWindowOccurrenceTerm w g j U o])
      (gmt20MixedDerivative (shell w g (packet9BareProfileFourier (coupled c a)
        (packet9InitialDensity w.D g)) j)) := by
  intro p s Q J₀ Jcol T hFlat hReg hCol
  let : Countable SelectedP180ShapeHistory := selectedP180ShapeHistory_countable
  rw [routeB_mixedShell_eq_sum_orderedColourProfiles w g j hj c a F hFlat hReg]
  exact selectedP180OccurrenceColourReadoutSum
    (fun o col (_ : Pl) => (s : ℂ)^2 *
      ∫ᵛ x, T col x ∂[Bmul; selectedP180FiniteWindowOccurrenceTerm w g j U ⟨col,o⟩])
    (fun col _ => gmt20MixedDerivative (shell w g (packet9BareProfileFourier (Jcol col)
      (packet9InitialDensity w.D g)) j)) (0 : Pl) hCol

/-- One flat probe covers the actual pilot transfers and both signed
transfers of each colour-supported mode. The two ordered sector jets
then read the full finite-window shell for the coupled profiles. -/
theorem routeB_colourWindowRead_of_sectorJets_and_bandTests
    (w : Window) (g : ℝ) (j : ℕ) (hj : j < jointStop w)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (U : SelectedPlaneWords) (c : Fin 3 → Bool → ℂ) (a : Profiles 2) {ρ : ℝ}
    (ha : ∀ i, Packet9SourceBandTest ρ (a i))
    (hJets : P267ConservingSectorJetsAt w g j U c)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (hV : ∀ f m β col, Even f → 0 < f → m ≤ 2 → IsFiniteMeasure (U f m β col).variation)
    (hReg : ∀ J : Fin 2 → Bool → 𝓢(Pl, ℂ), ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    let r := packet7InitialRadius w.D
    let s := r / 2
    let Q := packet7C3Parameters w.D
    let X₀ := substitute (gmt20NativeShellInput Q r w.L (zAt w g j)
      (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(Pl, ℂ)) 0 j)))
    let T (col : Colour) (x : Pos 0 2) := packet8PeriodicShellTest s w.L
      (fun q => packet8ProfileFourier (a 0 (col 0)) (Q.chart q) *
        packet8ProfileFourier (a 1 (col 1)) (-Q.chart q)) (x (.inr 0) - x (.inr 1))
    Summable (fun n => ‖scalarPart (stepLogCoefficient (Q.shellCovariance r w.L j (zAt w g j)) X₀ n)‖) →
    (∑' o, (selectedP180FiniteWindowOccurrenceTerm w g j U o).variation univ) ≠ ⊤ →
    HasSum (fun o : SelectedP180ScalarOccurrence => (s : ℂ)^2 *
      ∫ᵛ x, T o.1 x ∂[Bmul; selectedP180FiniteWindowOccurrenceTerm w g j U o])
      (gmt20MixedDerivative (shell w g (packet9BareProfileFourier (coupled c a)
        (packet9InitialDensity w.D g)) j)) := by
  classical
  intro r s Q X₀ T hVac hMass
  let φ (col : Colour) (q : ℝ × ℝ) := packet8ProfileFourier (a 0 (col 0)) (Q.chart q) *
    packet8ProfileFourier (a 1 (col 1)) (-Q.chart q)
  let e : (ℝ × ℝ) ≃ₜ Pl := Q.chartCLE.toHomeomorph.trans
    (packet8Coords.symm.toHomeomorph.trans
      (Homeomorph.smulOfNeZero _ (show ((2 * Real.pi : ℝ)⁻¹) ≠ 0 by positivity)))
  have hCompact (col : Colour) : HasCompactSupport (φ col) := by
    have h : HasCompactSupport (fun q => packet8ProfileFourier (a 0 (col 0)) (Q.chart q)) :=
      ((ha 0 (col 0)).1.comp_homeomorph e)
    exact h.mul_right
  choose S hS using fun col => wardUVGrid_finite w.L w.pos (φ col) (hCompact col)
  let I := PilotEntry w ⊕ ((Σ col : Colour, ↥(S col)) × Fin 2)
  let q : I → ℤ × ℤ
    | .inl e => e.2.1.val - e.1.val
    | .inr (p,i) => if i = 0 then p.2.val else -p.2.val
  let p (i : I) := Q.chart (packet7C3WardPeriodicMode w.L (q i))
  have hAll : ∀ᶠ n : ℕ in atTop, ∀ i, referenceDensityPlanarCumulativeCutoff (n : ℤ) (p i) = 1 :=
    eventually_all.mpr fun i => referenceDensityPlanarCumulativeCutoff_eventually_one (p i)
  obtain ⟨n, hn⟩ := hAll.exists
  let F := referenceDensityPlanarCutoffSchwartz (n : ℤ)
  have hF (i : I) : packet8ProfileFourier F (p i) = 1 := by
    change packet8ProfileFourier (referenceDensityPlanarCutoffSchwartz (n : ℤ)) (p i) = 1
    rw [packet8ProfileFourier, ← SchwartzMap.fourier_coe, referenceDensityPlanarCutoffSchwartz_fourier]
    rw [smul_smul, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_smul]
    exact_mod_cast hn i
  have hPilot (e : PilotEntry w) :
      packet8ProfileFourier F (Q.modeMomentum w.L e.2.1.val - Q.modeMomentum w.L e.1.val) = 1 := by
    rw [packet9_modeMomentum_sub Q]
    exact hF (.inl e)
  apply routeB_colourWindowRead_of_orderedProfileReads w g j hj U c a F hPilot (hReg _)
  intro col
  exact packet8_periodicOccurrence_hasSum_atColour_of_sectorJets
    w g j hj U c col (a 0 (col 0)) (a 1 (col 1)) F (S col) hJets hModes hV (hS col)
    (fun e => hF (.inl e)) (fun k hk i => hF (.inr (⟨col,k,hk⟩,i)))
    (hReg _) hVac hMass

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
