-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSymbol
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic

/-!
# Differentiating the pinned Fourier series

§5.4.1 [`sec:infrared-scales`]. The first spatial moment is the
dominating series for the momentum derivative. This module keeps the
Fourier-series calculation independent of the finite derivative-label sum.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A Fourier series with summable first moment can be differentiated
term by term along any fixed real momentum direction. -/
theorem jetFourier_hasDerivAt {ι : Type*} (c : ι → ℂ) (v : ι → ℝ)
    (hc : Summable (fun i => ‖c i‖))
    (hv : Summable (fun i => ‖c i‖ * |v i|)) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ∑' i, c i * Complex.exp (Complex.I * (u * v i : ℝ)))
      (∑' i, c i * (Complex.I * (v i : ℂ)) *
        Complex.exp (Complex.I * (t * v i : ℝ))) t := by
  have hd (i : ι) (u : ℝ) : HasDerivAt
      (fun u : ℝ => c i * Complex.exp (Complex.I * (u * v i : ℝ)))
      (c i * (Complex.I * (v i : ℂ)) *
        Complex.exp (Complex.I * (u * v i : ℝ))) u := by
    have hr := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id u).mul_const (v i))).const_mul Complex.I
    convert (hr.cexp.const_mul (c i)) using 1 <;> simp <;> ring
  have hb (i : ι) (u : ℝ) :
      ‖c i * (Complex.I * (v i : ℂ)) *
        Complex.exp (Complex.I * (u * v i : ℝ))‖ ≤ ‖c i‖ * |v i| := by
    simp [norm_mul, Complex.norm_exp]
  have h0 : Summable (fun i => c i * Complex.exp (Complex.I * ((0 : ℝ) * v i : ℝ))) := by
    simpa using hc.of_norm
  exact hasDerivAt_tsum hv hd hb h0 t

/-- At the origin the momentum derivative is exactly the signed first
moment, with the factor i retained. -/
theorem jetFourier_deriv_zero {ι : Type*} (c : ι → ℂ) (v : ι → ℝ)
    (hc : Summable (fun i => ‖c i‖))
    (hv : Summable (fun i => ‖c i‖ * |v i|)) :
    deriv (fun u : ℝ => ∑' i, c i * Complex.exp (Complex.I * (u * v i : ℝ))) 0 =
      ∑' i, c i * (Complex.I * (v i : ℂ)) := by
  simpa using (jetFourier_hasDerivAt c v hc hv 0).deriv

/-- The first moment bounds the derivative without taking absolute
values before the exact Fourier identity. -/
theorem jetFourier_norm_deriv_zero_le {ι : Type*} (c : ι → ℂ) (v : ι → ℝ)
    (hc : Summable (fun i => ‖c i‖))
    (hv : Summable (fun i => ‖c i‖ * |v i|)) :
    ‖deriv (fun u : ℝ => ∑' i, c i * Complex.exp (Complex.I * (u * v i : ℝ))) 0‖ ≤
      ∑' i, ‖c i‖ * |v i| := by
  rw [jetFourier_deriv_zero c v hc hv]
  have hn (i : ι) : ‖c i * (Complex.I * (v i : ℂ))‖ = ‖c i‖ * |v i| := by
    simp [norm_mul]
  have hs : Summable (fun i => ‖c i * (Complex.I * (v i : ℂ))‖) := by
    simpa only [hn] using hv
  simpa only [hn] using norm_tsum_le_tsum_norm hs

/-- The momentum along an affine Fourier line in a fixed sector. -/
@[expose] noncomputable def jetFourierDirection {n : ℕ}
    (α : Fin n → Fin 4) (q : Fin n → ℝ × ℝ) (x : Fin n → ℤ × ℤ) : ℝ :=
  ∑ i, jetLabelSign (α i) * momentumPairing (q i) (rgIntegerDisplacement (x i))

/-- The Fourier factor along a real line is an ordinary one-variable
exponential, before its derivative is taken. -/
theorem jetFourierDirection_smul {n : ℕ} (α : Fin n → Fin 4)
    (q : Fin n → ℝ × ℝ) (x : Fin n → ℤ × ℤ) (t : ℝ) :
    jetFourierDirection α (fun i => t • q i) x = t * jetFourierDirection α q x := by
  simp only [jetFourierDirection, momentumPairing, sourceMomentumDot,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A sector Fourier series has the expected first momentum derivative.
The assumptions here are summability of the actual coefficient and its
first moment, rather than a differentiability assumption on the symbol. -/
theorem JetKernel.fourierLine_hasDerivAt {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (n : ℕ) (a : Fin (n + 1) → JetLeg)
    (q : Fin (n + 1) → ℝ × ℝ)
    (hc : Summable (fun x : RGAnchoredPositionTuple n => ‖K.value (n + 1) a x.val‖))
    (hv : Summable (fun x : RGAnchoredPositionTuple n =>
      ‖K.value (n + 1) a x.val‖ * |jetFourierDirection (fun i => (a i).1) q x.val|))
    (t : ℝ) :
    HasDerivAt (fun u : ℝ => ∑' x : RGAnchoredPositionTuple n,
      K.value (n + 1) a x.val * Complex.exp (Complex.I *
        (jetFourierDirection (fun i => (a i).1) (fun i => u • q i) x.val : ℂ)))
      (∑' x : RGAnchoredPositionTuple n,
        K.value (n + 1) a x.val *
          (Complex.I * (jetFourierDirection (fun i => (a i).1) q x.val : ℂ)) *
          Complex.exp (Complex.I *
            (t * jetFourierDirection (fun i => (a i).1) q x.val : ℝ))) t := by
  simp only [jetFourierDirection_smul]
  exact jetFourier_hasDerivAt _ _ hc hv t

end TiltedIsing.Impl.RG
