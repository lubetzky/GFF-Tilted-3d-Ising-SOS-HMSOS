-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedProfileTransferOrder
public import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedExteriorProbe
public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarAllocatedNormalization
import TiltedIsing.Impl.RG.SelectedFiniteWindowTestedExterior

/-! # Periodic testing at the ordered source colours and at fixed connected order -/

public section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The signed logarithmic order on the coupled profiles is the periodic
test on the corresponding ordered colour and connected-order fibre. The full
vector integral includes histories with coincident sources. -/
theorem routeB_periodicProfileOrder_hasSum_atColour_of_sectorJets
    (w : Window) (g : ℝ) (j r : ℕ) (hj : j < jointStop w)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (U : SelectedPlaneWords) (a : Fin 3 → Bool → ℂ) (col : Fin 2 → Fin 3)
    (J₁ J₂ B : 𝓢(ReferenceSamplingPlane, ℂ)) (S : Finset (ℤ × ℤ))
    (h : PlaneContract.P267ConservingSectorJetsAt w g j U a)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (hV : ∀ f m β col, Even f → 0 < f → m ≤ 2 → IsFiniteMeasure (U f m β col).variation) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let s := c/2
    let p (q : ℤ × ℤ) := P.chart (packet7C3WardPeriodicMode w.L q)
    let φ (q : ℝ × ℝ) := packet8ProfileFourier J₁ (P.chart q) *
      packet8ProfileFourier J₂ (-P.chart q)
    let J := packet8CoupledProfiles (a (col 0)) (a (col 1)) J₁ J₂
    let K (i : Fin 2) (χ : Bool) := a (col i) χ • ((w.L : ℂ) • B)
    let μ (o : SelectedP180ShapeHistory) := selectedP180FiniteWindowOccurrenceTerm w g j U ⟨col,o⟩
    (∀ q ∉ S, φ (packet7C3WardPeriodicMode w.L q) = 0) →
    (∀ e : PilotEntry w, packet8ProfileFourier B (p (e.2.1.val - e.1.val)) = 1) →
    (∀ q ∈ S, ∀ i : Fin 2, packet8ProfileFourier B (p (if i = 0 then q else -q)) = 1) →
    ScalarHistoryRegularity w g
      (packet9BareProfileFourier K (packet9InitialDensity w.D g)) (jointStop w) →
    (∑' o, (selectedP180FiniteWindowOccurrenceTerm w g j U o).variation univ) ≠ ⊤ →
    HasSum (fun o : {o : SelectedP180ShapeHistory // o.1.r + 1 = r+1} =>
      (s : ℂ)^2 * ∫ᵛ x, packet8PeriodicShellTest s w.L φ (x (.inr 0) - x (.inr 1))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ o.val])
      (gmt20MixedDerivative (routeBWindowShellLogOrder w g
        (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j (r+1))) := by
  classical
  intro c P s p φ J K μ hS hB hBS hReg hMass
  let u (i : Fin 2) (q : ℤ × ℤ) :=
    (w.L : ℂ)⁻¹ * packet8ProfileFourier (if i = 0 then J₁ else J₂) (p q)
  have hK : packet8CoupledProfiles (a (col 0)) (a (col 1)) ((w.L : ℂ) • B) ((w.L : ℂ) • B) = K := by
    funext i χ
    fin_cases i <;> rfl
  have hSamples := packet8_finiteWindow_coupledProfileSamples_of_flatProbe w
    (a (col 0)) (a (col 1)) J₁ J₂ B hB
  change (∀ i (e : PilotEntry w), _) ∧ (∀ q, u 0 q * u 1 (-q) = _) at hSamples
  rw [hK] at hSamples
  obtain ⟨hSample,hWeight'⟩ := hSamples
  have hWeight (q : ℤ × ℤ) :
      u 0 q * u 1 (-q) = ((w.L : ℂ)^2)⁻¹ * φ (packet7C3WardPeriodicMode w.L q) := hWeight' q
  have hOff (q : ℤ × ℤ) (hq : q ∉ S) : u 0 q * u 1 (-q) = 0 := by
    rw [hWeight, hS q hq, mul_zero]
  have hRead := routeB_windowLogOrder_eq_weightedOppositeTransfers_of_profileSamples
    w g J K j (r+1) hj hModes hReg S u hOff hSample
  simp_rw [hWeight] at hRead
  rw [hRead]
  let weight (q : ℤ × ℤ) := ((w.L : ℂ)^2)⁻¹ * φ (packet7C3WardPeriodicMode w.L q)
  let phase (q : ℤ × ℤ) (x : Pos 0 2) :=
    Complex.exp (Complex.I * (dot (packet7C3WardPeriodicMode w.L q)
      (s⁻¹ • (x (.inr 0) - x (.inr 1))) : ℂ))
  have hPhase (x : Pos 0 2) :
      packet8PeriodicShellTest s w.L φ (x (.inr 0) - x (.inr 1)) =
        ∑ q ∈ S, weight q * phase q x := by
    unfold packet8PeriodicShellTest
    rw [tsum_eq_sum (s := S) (fun q hq => by simp [hS q hq]), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    let v := packet7C3WardPeriodicMode w.L q
    let y := x (.inr 0) - x (.inr 1)
    have he : (v.1 * y.1 + v.2 * y.2) / s = dot v (s⁻¹ • y) := by
      simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,div_eq_mul_inv]
      ring
    rw [← mul_assoc]
    exact congrArg (fun t : ℝ => weight q * Complex.exp (Complex.I * (t : ℂ))) he
  have hInt (o : SelectedP180ShapeHistory) (q : ℤ × ℤ) :
      (μ o).Integrable (fun x => weight q * phase q x) := by
    letI : IsFiniteMeasure (μ o).variation := ⟨ENNReal.lt_top_of_tsum_ne_top hMass ⟨col,o⟩⟩
    have hm : Continuous (fun x => weight q * phase q x) := by
      unfold phase dot
      fun_prop
    apply Integrable.of_bound hm.aestronglyMeasurable ‖weight q‖
    exact .of_forall fun x => by rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  have hTest (o : SelectedP180ShapeHistory) :
      (∫ᵛ x, packet8PeriodicShellTest s w.L φ (x (.inr 0) - x (.inr 1))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ o]) =
        ∑ q ∈ S, weight q * ∫ᵛ x, phase q x ∂[ContinuousLinearMap.mul ℝ ℂ; μ o] := by
    simp_rw [hPhase]
    rw [VectorMeasure.integral_finsetSum S (fun q _ => hInt o q)]
    exact Finset.sum_congr rfl fun q _ => referenceTorus_vectorIntegral_const_mul _ _ _
  have hmode (q : ℤ × ℤ) (hq : q ∈ S) :=
    routeB_flatTransferOrder_hasSum_atColour_of_sectorJets w g j r hj U a col q B
      h (hBS q hq) hModes hV hReg hMass
  apply (hasSum_sum fun q hq => (hmode q hq).mul_left (weight q)).congr_fun
  intro o
  simp only [hTest,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
