-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedTransfer
public import TiltedIsing.Impl.RG.RouteBSelectedPeriodicProfileOrder
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarColourLog
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import all TiltedIsing.Impl.Reference.C3WardUVScalarRiemann
import TiltedIsing.Impl.RG.ReferenceDensityShellConvolution

/-! # Independent source-slot weights at each logarithmic order -/

public section

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

/-- At each fixed logarithmic order the two source slots split independently
on a flat finite-window probe. The calibrated amplitude of a colour is its own profile Fourier
value times its chirality coefficient, including at a zero total mode. -/
theorem routeB_logOrder_eq_sum_orderedColourProfiles
    (w : Window) (g : ℝ) (j n : ℕ) (hj : j < jointStop w)
    (c : Fin 3 → Bool → ℂ) (a : Profiles 2) (F : 𝓢(Pl, ℂ)) :
    let p (e : PilotEntry w) := (packet7C3Parameters w.D).modeMomentum w.L e.2.1.val -
      (packet7C3Parameters w.D).modeMomentum w.L e.1.val
    let J₀ (_ : Fin 2) (_ : Bool) := F
    let Jcol (col : Colour) := packet8CoupledProfiles (c (col 0)) (c (col 1))
      (a 0 (col 0)) (a 1 (col 1))
    (∀ e, packet8ProfileFourier F (p e) = 1) →
    ScalarHistoryRegularity w g (packet9BareProfileFourier J₀ (packet9InitialDensity w.D g))
      (jointStop w) →
    gmt20MixedDerivative (routeBWindowShellLogOrder w g
      (packet9BareProfileFourier (coupled c a) (packet9InitialDensity w.D g)) j n) =
    ∑ col : Colour, gmt20MixedDerivative
      (routeBWindowShellLogOrder w g (packet9BareProfileFourier (Jcol col) (packet9InitialDensity w.D g)) j n) := by
  classical
  intro p J₀ Jcol hFlat hReg
  let A (i : Fin 2) (k : Fin 3) (e : PilotEntry w) :=
    c k (decide (e.2.2 = 1)) * packet8ProfileFourier (a i k) (p e)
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
  have hOrder (J : Fin 2 → Bool → 𝓢(Pl, ℂ)) (β : Fin 2 → PilotEntry w → ℂ)
      (hβ : ∀ i e, packet8ProfileFourier (J i (decide (e.2.2 = 1))) (p e) = β i e) :
      routeBWindowShellLogOrder w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j n =
        finiteWindowScalarLogOrder w g J₀ β j n := by
    rw [← routeB_finiteWindowScalarLogOrder_allModes w g J j n]
    funext t
    have hSamples (i : Fin 2) (e : PilotEntry w) :
        packet9AdaptedSpatialFourierAt w.D w.L J i e.2.2 e.1.val e.2.1.val =
          β i e * packet9AdaptedSpatialFourierAt w.D w.L J₀ i e.2.2 e.1.val e.2.1.val := by
      simp only [packet9AdaptedSpatialFourierAt_eq_bare w.D w.pos, packet9BareProfileFourier,
        inv_one, one_mul]
      change packet8ProfileFourier (J i (decide (e.2.2 = 1))) (p e) =
        β i e * packet8ProfileFourier (J₀ i (decide (e.2.2 = 1))) (p e)
      rw [hβ, show J₀ i (decide (e.2.2 = 1)) = F from rfl, hFlat, mul_one]
    have hHist := packet9PilotAmplitudeHistory_eq_of_profileSamples w g J J₀ β
      (fun i _ => t i) hSamples j
    simp only [finiteWindowScalarLogOrder, mul_one, hHist]
  rw [hOrder (coupled c a) _ hFourierSum]
  simp_rw [fun col => hOrder (Jcol col) _ (hFourierCol col)]
  exact finiteWindowScalarLogOrder_mixedDerivative_sum_colours w g J₀ j n hj hReg A

/-- One flat probe covers the actual pilot transfers and both signed
transfers of each colour-supported mode. The two ordered sector jets
then read one connected order for the coupled profiles. -/
theorem routeB_colourProfileOrder_hasSum_of_sectorJets_and_bandTests
    (w : Window) (g : ℝ) (j r : ℕ) (hj : j < jointStop w)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (U : SelectedPlaneWords) (c : Fin 3 → Bool → ℂ) (a : Profiles 2) {ρ : ℝ}
    (ha : ∀ i, Packet9SourceBandTest ρ (a i))
    (hJets : P267ConservingSectorJetsAt w g j U c)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (hV : ∀ f m β col, Even f → 0 < f → m ≤ 2 → IsFiniteMeasure (U f m β col).variation)
    (hReg : ∀ J : Fin 2 → Bool → 𝓢(Pl, ℂ), ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    let s := packet7InitialRadius w.D / 2
    let Q := packet7C3Parameters w.D
    let T (col : Colour) (x : Pos 0 2) := packet8PeriodicShellTest s w.L
      (fun q => packet8ProfileFourier (a 0 (col 0)) (Q.chart q) *
        packet8ProfileFourier (a 1 (col 1)) (-Q.chart q)) (x (.inr 0) - x (.inr 1))
    (∑' o, (selectedP180FiniteWindowOccurrenceTerm w g j U o).variation univ) ≠ ⊤ →
    HasSum (fun o : {o : SelectedP180ScalarOccurrence // o.2.1.r + 1 = r+1} =>
      (s : ℂ)^2 * ∫ᵛ x, T o.val.1 x
      ∂[Bmul; selectedP180FiniteWindowOccurrenceTerm w g j U o.val])
      (gmt20MixedDerivative (routeBWindowShellLogOrder w g
        (packet9BareProfileFourier (coupled c a) (packet9InitialDensity w.D g)) j (r+1))) := by
  classical
  intro s Q T hMass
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
  rw [routeB_logOrder_eq_sum_orderedColourProfiles w g j (r+1) hj c a F hPilot (hReg _)]
  let I₀ := {o : SelectedP180ShapeHistory // o.1.r + 1 = r+1}
  let e₀ : (Σ _ : Colour, I₀) ≃ {o : SelectedP180ScalarOccurrence // o.2.1.r + 1 = r+1} :=
    { toFun := fun ⟨col,o⟩ => ⟨⟨col,o.val⟩,o.property⟩
      invFun := fun o => ⟨o.val.1,⟨o.val.2,o.property⟩⟩
      left_inv := fun ⟨_,_⟩ => rfl
      right_inv := fun ⟨⟨_,_⟩,_⟩ => rfl }
  let f (col : Colour) (o : I₀) :=
    (s : ℂ)^2 * ∫ᵛ x, T col x ∂[Bmul; selectedP180FiniteWindowOccurrenceTerm w g j U ⟨col,o.val⟩]
  have H (col : Colour) := routeB_periodicProfileOrder_hasSum_atColour_of_sectorJets
    w g j r hj U c col (a 0 (col 0)) (a 1 (col 1)) F (S col) hJets hModes hV (hS col)
    (fun e => hF (.inl e)) (fun k hk i => hF (.inr (⟨col,k,hk⟩,i))) (hReg _) hMass
  have hAbs : Summable (fun p : Σ _ : Colour, I₀ => ‖f p.1 p.2‖) :=
    (summable_sigma_of_nonneg fun _ => norm_nonneg _).2
      ⟨fun col => (H col).summable.norm, Summable.of_finite⟩
  exact e₀.hasSum_iff.mp ((hasSum_fintype _).sigma_of_hasSum H hAbs.of_norm)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
