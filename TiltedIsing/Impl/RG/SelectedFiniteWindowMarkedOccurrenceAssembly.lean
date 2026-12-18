-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPeriodicFixedColour

/-! # Signed periodic occurrence rows restricted to an ordered colour pair -/

public section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Extend the signed exterior read from the selected ordered colour pair
to the occurrence carrier while retaining every history of that pair. -/
theorem packet8_periodicOccurrence_hasSum_restrictColour_of_wardTests
    (w : Window) (g : ℝ) (j : ℕ) (hj : j < jointStop w)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (U : SelectedPlaneWords) (a : Fin 3 → Bool → ℂ) (col : Fin 2 → Fin 3)
    {Ω : Set (ℝ × ℝ)} {ψ : ℝ × ℝ → ℝ} {J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)}
    (hJ : Packet8WardTestProfiles Ω ψ J₁ J₂)
    (h : PlaneContract.P267ConservingSectorJetsAt w g j U a)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (hV : ∀ f m β col, Even f → 0 < f → m ≤ 2 → IsFiniteMeasure (U f m β col).variation) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let s := c/2
    let φ (q : ℝ × ℝ) := packet8ProfileFourier J₁ (P.chart q) *
      packet8ProfileFourier J₂ (-P.chart q)
    let J := packet8CoupledProfiles (a (col 0)) (a (col 1)) J₁ J₂
    let X₀ := substitute (gmt20NativeShellInput P c w.L (zAt w g j)
      (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))
    (∀ B : 𝓢(ReferenceSamplingPlane, ℂ), ScalarHistoryRegularity w g
      (packet9BareProfileFourier (fun i χ => a (col i) χ • ((w.L : ℂ) • B))
        (packet9InitialDensity w.D g)) (jointStop w)) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c w.L j (zAt w g j)) X₀ n)‖) →
    (∑' o, (selectedP180FiniteWindowOccurrenceTerm w g j U o).variation univ) ≠ ⊤ →
    HasSum (fun o : SelectedP180ScalarOccurrence => (s : ℂ)^2 * ∫ᵛ x,
      packet8PeriodicShellTest s w.L φ (x (.inr 0) - x (.inr 1))
      ∂[ContinuousLinearMap.mul ℝ ℂ; if o.1 = col then selectedP180FiniteWindowOccurrenceTerm w g j U o else 0])
      (gmt20MixedDerivative (shell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j)) := by
  classical
  intro c P s φ J X₀ hReg hVac hMass
  have hRead := packet8_periodicOccurrence_hasSum_atColour_of_wardTests w g j hj U a col hJ
    h hModes hV hReg hVac hMass
  let embed (o : SelectedP180ShapeHistory) : SelectedP180ScalarOccurrence := ⟨col,o⟩
  have hEmbed : Function.Injective embed := fun _ _ h =>
    congrArg (fun o : SelectedP180ScalarOccurrence => o.2) h
  rw [← hasSum_extend_zero hEmbed] at hRead
  refine hRead.congr_fun ?_
  intro o
  by_cases ho : o.1 = col
  · obtain ⟨d,o⟩ := o
    change d = col at ho
    subst d
    rw [show (⟨col,o⟩ : SelectedP180ScalarOccurrence) = embed o from rfl,
      hEmbed.extend_apply]
    simp only [embed,ite_true] <;> rfl
  · rw [Function.extend_apply' _ _ _ (by
      rintro ⟨p,hp⟩
      exact ho ((congrArg (fun o : SelectedP180ScalarOccurrence => o.1) hp).symm))]
    rw [ite_eq_right ho,VectorMeasure.integral_zero_vectorMeasure,mul_zero,Pi.zero_apply]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
