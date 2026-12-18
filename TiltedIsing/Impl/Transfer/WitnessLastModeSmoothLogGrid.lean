-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeSmoothGrid
public import TiltedIsing.Impl.Transfer.WitnessLastModeSmoothLogJets
import Mathlib.Tactic

/-! # Summable centered-cell error for the smooth shell logarithm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Set MeasureTheory Topology

/-- The real part of the smooth logarithm in the proof of Proposition 5.37 [`prop:last-mode-source-formula`] has
reciprocal grid error of order `‖z‖/(Ns)` on one cutoff chart.
This rate suffices for the scalar normalization because the shell sum
of `(Ns)⁻¹` is bounded by the stopping rule. -/
theorem witnessLastMode_smoothLog_gridError_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : RGTorusShape) {H : ℝ},
      rgTorusShapeNorm T ≤ H → 0 < H → 2*H < (T.scale : ℝ) →
      ∀ (θ : ℝ × ℝ) (p : FourierTorus) {R s B cstar : ℝ},
        0 ≤ R → 0 < s → 0 < B → 0 < cstar → cstar ≤ (T.scale : ℝ)*s →
      ∀ (χ : FourierTorus → ℂ),
        ContDiff ℝ 3 (χ ∘ rgFourierProjection) →
        (∀ k, ‖χ k‖ ≤ 1) →
        (∀ k, R*s < dist k p → χ k = 0) →
        (∀ (i : ℕ), 1 ≤ i → i ≤ 3 → ∀ x,
          ‖iteratedFDeriv ℝ i (χ ∘ rgFourierProjection) x‖ ≤ (B/s)^i) →
      ∀ z : ℂ, ‖z‖ ≤ 1/2 →
      letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
      let f := fun k => (Complex.log (1 + z * χ k)).re
      let d := min (Real.pi / (3*H)) Real.pi
      let L := 2*Real.pi*H
      |(∑ k ∈ rgMomentumGrid T.basis θ, f k) -
        ((rgTorusVolume T : ℝ) / (2*Real.pi)^2) * ∫ k : FourierTorus, f k| ≤
        C * B^3 * (L^3 * ((R + (L+d)/cstar)/d)^2) * (‖z‖ / ((T.scale : ℝ)*s)) := by
  obtain ⟨C, hC, hjet⟩ := witnessLastMode_smoothLog_thirdDerivative_le
  refine ⟨C, hC, ?_⟩
  intro T H hT hH hn θ p R s B cstar hR hs hB hcstar hstop χ hχ hχ₀ hsupp hχjet z hz
  letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  intro fT d L
  let f := fT ∘ rgFourierProjection
  obtain ⟨hf, hsize⟩ := hjet (χ ∘ rgFourierProjection) hχ
    (fun x => hχ₀ (rgFourierProjection x)) z hz (B/s) (div_pos hB hs) hχjet
  have hproj : Continuous rgFourierProjection := by
    have hc : Continuous fun t : ℝ => (t : AddCircle (2*Real.pi)) := continuous_quotient_mk'
    exact (hc.comp continuous_fst).prodMk (hc.comp continuous_snd)
  have hout (x : ℝ × ℝ) (hx : R*s < dist (rgFourierProjection x) p) :
      iteratedFDeriv ℝ 3 f x = 0 := by
    let O := {v : ℝ × ℝ | R*s < dist (rgFourierProjection v) p}
    have hO : IsOpen O := isOpen_lt continuous_const (hproj.dist continuous_const)
    have hzero : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hO.mem_nhds hx] with v hv
      change (Complex.log (1 + z * χ (rgFourierProjection v))).re = _
      rw [hsupp _ hv, mul_zero, add_zero, Complex.log_one, Complex.zero_re]
    rw [(hzero.iteratedFDeriv ℝ 3).eq_of_nhds, iteratedFDeriv_const_of_ne (by norm_num)]
    rfl
  have hsize' (x : ℝ × ℝ) : ‖iteratedFDeriv ℝ 3 f x‖ ≤ (C*‖z‖*B^3) / s^3 := by
    refine (hsize x).trans_eq ?_
    rw [div_pow]
    ring
  refine (witnessLastMode_localizedPeriodicGridError_le T hT hH hn θ fT f hf (fun _ => rfl)
    p hR hs (by positivity) hcstar hstop hsize' hout).trans_eq ?_
  ring

end TiltedIsing.Impl.Transfer
