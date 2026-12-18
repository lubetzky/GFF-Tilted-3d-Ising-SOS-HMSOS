-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredShellProfile
public import TiltedIsing.Impl.RG.DensityTransferSampling
import TiltedIsing.Impl.RG.DensityTransferIndexedChildReadout
import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingPhase
import Mathlib.Tactic.Ring

/-! # Pointwise and tested normalization of the same anchored Ward shell -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- At the rounded opposite transfer the inverse-area singleton shell
converges to the same anchored Fourier profile as the tested shell.
The factor (4\pi^2) converts the tested Lebesgue normalization back
to the pointwise momentum normalization. -/
theorem wardAnchoredShell_sampledVolumeLimit
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (p : ℝ × ℝ)
    (μ : ℝ → VectorMeasure (Pos 0 2) ℂ) (ν : VectorMeasure (Pos 0 2) ℂ)
    [∀ L, IsFiniteMeasure (μ L).variation] [IsFiniteMeasure ν.variation]
    (hμ : Tendsto (fun L => (μ L).etvDist ν) atTop (𝓝 0)) :
    let s := packet7InitialRadius D / 2
    let z (L : ℝ) (n : ℤ × ℤ) := ((L : ℂ)^2)⁻¹ *
      packet7C3WardTestedShellScalar D g L w w (Pi.single (-n) 1) (Pi.single n 1) j
    (∀ᶠ L : ℝ in atTop, ∀ n : ℤ × ℤ,
      let q := packet7C3WardPeriodicMode (s * L) n
      z L n = p8IndexedFourierChildReadout (μ L) (Sum.elim Fin.elim0 fun l =>
        if l = 0 then -q else q)) →
    Tendsto (fun L => z L (packet8RoundedTransfer L p)) atTop
      (𝓝 (((4 * Real.pi^2 : ℝ) : ℂ) * packet8AnchoredWardShellProfile s ν p)) := by
  intro s z hRead
  let mode (L : ℝ) := packet7C3WardPeriodicMode (s*L) (packet8RoundedTransfer L p)
  let pair (q : ℝ × ℝ) : Pos 0 2 := Sum.elim Fin.elim0 fun l => if l = 0 then -q else q
  have hmode : Tendsto mode atTop (𝓝 (s⁻¹ • p)) := by
    refine ((tendsto_packet8RoundedTransfer_modes p).1.const_smul s⁻¹).congr fun L => ?_
    ext <;> simp only [mode, packet7C3WardPeriodicMode, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, div_eq_mul_inv, mul_inv_rev] <;> ring
  have hPair (i : Fin 0 ⊕ Fin 2) : Tendsto (fun L => pair (mode L) i) atTop (𝓝 (pair (s⁻¹ • p) i)) := by
    rcases i with i | i
    · exact Fin.elim0 i
    · by_cases hi : i = 0
      · simpa only [pair, Sum.elim_inr, ite_eq_left hi] using hmode.neg
      · simpa only [pair, Sum.elim_inr, ite_eq_right hi] using hmode
  have hFourier := p8IndexedFourierChildReadout_tendsto μ ν hμ _ _ hPair
  have hProfile : p8IndexedFourierChildReadout ν (pair (s⁻¹ • p)) =
      ((4 * Real.pi^2 : ℝ) : ℂ) * packet8AnchoredWardShellProfile s ν p := by
    unfold p8IndexedFourierChildReadout packet8AnchoredWardShellProfile
    have hNorm : (((4 * Real.pi^2 : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (ne_of_gt (show 0 < 4 * Real.pi^2 by positivity [Real.pi_pos]))
    rw [← mul_assoc, mul_inv_cancel₀ hNorm, one_mul]
    apply VectorMeasure.integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    have h₁ : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fintype.prod_sum_type, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      Fin.prod_univ_two, pair, Sum.elim_inr, ite_true, ite_eq_right h₁, o4WardSamplingPhase,
      ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    apply congrArg (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)))
    simp only [momentumPairing, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hProfile] at hFourier
  exact hFourier.congr' (hRead.mono fun L hL => (hL (packet8RoundedTransfer L p)).symm)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
