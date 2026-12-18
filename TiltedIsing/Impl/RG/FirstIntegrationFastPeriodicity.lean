-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationFastSymbolJets
import Mathlib.Tactic

/-! # Boundary jets of the fast multiplier

The Fourier interval has periodic boundary conditions. For sufficiently
small cutoff balls χ vanishes near its boundary, so the fast multiplier
has the same boundary jets as the periodic reciprocal of μ.
-/

public section
open Classical Filter
open scoped ContDiff Topology
namespace TiltedIsing.Impl.RG

/-- The actual honeycomb symbol is periodic in both momentum coordinates. -/
theorem kasteleynSymbol_integer_periods (w : LiquidHoneycombWeights) :
    ∀ (q : ℝ × ℝ) (m n : ℤ),
      kasteleynSymbol w (q+(2*Real.pi*(m : ℝ),2*Real.pi*(n : ℝ))) = kasteleynSymbol w q := by
  have he (t : ℝ) (n : ℤ) : Complex.exp (Complex.I*((t+2*Real.pi*(n : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I*(t : ℂ)) := by
    rw [show Complex.I*((t+2*Real.pi*(n : ℝ) : ℝ) : ℂ) =
      Complex.I*(t : ℂ)+(n : ℂ)*(2*Real.pi*Complex.I) by push_cast; ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  intro q m n
  simp only [kasteleynSymbol,Prod.fst_add,Prod.snd_add,he]

/-- Directional differentiation preserves any additive period, including
for totalized functions which are not differentiable everywhere. -/
theorem firstIntegrationDirectionalJet_periodic {f : ℝ × ℝ → ℂ}
    (b : ℝ × ℝ) (hp : ∀ q, f (q+b) = f q) (v : ℝ × ℝ) (n : ℕ) :
    ∀ q, infraredDirectionalJet v n f (q+b) = infraredDirectionalJet v n f q := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    intro q
    have he : (fun y => infraredDirectionalJet v n f (y+b)) = infraredDirectionalJet v n f :=
      funext ih
    have hh := congrArg (fun g : (ℝ × ℝ → ℂ) => fderiv ℝ g q) he
    rw [fderiv_comp_add_right] at hh
    exact congrArg (fun A => A v) hh

/-- Outside both support balls the fast multiplier agrees locally with
the periodic reciprocal. All derivatives can therefore be compared. -/
theorem firstIntegrationFastMultiplier_eventually_inv (D : FirstIntegrationCutoff)
    (k : ℝ × ℝ)
    (hp : 2*D.d.1 < momentumNorm (k-liquidRootPlus D.weights))
    (hm : 2*D.d.1 < momentumNorm (k-liquidRootMinus D.weights)) :
    firstIntegrationFastMultiplier D =ᶠ[𝓝 k] (fun q => (kasteleynSymbol D.weights q)⁻¹) := by
  have hc (p : ℝ × ℝ) : Continuous (fun q : ℝ × ℝ => momentumNorm (q-p)) := by fun_prop [momentumNorm]
  have ho : IsOpen {q : ℝ × ℝ |
      2*D.d.1 < momentumNorm (q-liquidRootPlus D.weights) ∧
      2*D.d.1 < momentumNorm (q-liquidRootMinus D.weights)} :=
    (isOpen_lt continuous_const (hc (liquidRootPlus D.weights))).inter
      (isOpen_lt continuous_const (hc (liquidRootMinus D.weights)))
  filter_upwards [ho.mem_nhds ⟨hp,hm⟩] with q hq
  have hz : D.chi q = 0 := by
    by_contra hn
    rcases D.chi_support q hn with hh | hh
    · exact (not_le.mpr hq.1) hh
    · exact (not_le.mpr hq.2) hh
  simp [firstIntegrationFastMultiplier,hz]

/-- Across opposite square boundaries every directional jet agrees as
soon as both endpoints are outside the cutoff support balls. -/
theorem firstIntegrationFastMultiplier_boundary_jet (D : FirstIntegrationCutoff)
    (m n : ℤ) (k : ℝ × ℝ)
    (hp : 2*D.d.1 < momentumNorm (k-liquidRootPlus D.weights))
    (hm : 2*D.d.1 < momentumNorm (k-liquidRootMinus D.weights))
    (hp' : 2*D.d.1 < momentumNorm
      (k+(2*Real.pi*(m : ℝ),2*Real.pi*(n : ℝ))-liquidRootPlus D.weights))
    (hm' : 2*D.d.1 < momentumNorm
      (k+(2*Real.pi*(m : ℝ),2*Real.pi*(n : ℝ))-liquidRootMinus D.weights))
    (v : ℝ × ℝ) (r : ℕ) :
    infraredDirectionalJet v r (firstIntegrationFastMultiplier D)
        (k+(2*Real.pi*(m : ℝ),2*Real.pi*(n : ℝ))) =
      infraredDirectionalJet v r (firstIntegrationFastMultiplier D) k := by
  rw [(infraredDirectionalJet_congr v r
    (firstIntegrationFastMultiplier_eventually_inv D _ hp' hm')).eq_of_nhds,
    (infraredDirectionalJet_congr v r
      (firstIntegrationFastMultiplier_eventually_inv D _ hp hm)).eq_of_nhds]
  apply firstIntegrationDirectionalJet_periodic
  intro q
  rw [kasteleynSymbol_integer_periods D.weights q m n]

end TiltedIsing.Impl.RG
