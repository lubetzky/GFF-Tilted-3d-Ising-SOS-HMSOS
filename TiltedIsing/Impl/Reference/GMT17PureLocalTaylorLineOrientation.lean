-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorShellDecay
import TiltedIsing.Impl.Reference.GMT17PureLocalOnsiteCovariance
import Mathlib.Tactic

/-! # The orientation of a selected reference BBF line

The black-to-white displacement can run against the parent-to-child
direction. Reflection gives the same parity phase on the torus and
on the plane, so reversing a selected line preserves the modulus of
the signed grouped defect.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG MeasureTheory

variable (c0 : ℝ)

private theorem shellInverseFourierInterpolation_neg_of_parity (m : ℝ × ℝ → ℂ) (s : ℂ)
    (hm : ∀ q, m (-q) = s * m q) (x : ℝ × ℝ) :
    shellInverseFourierInterpolation m (-x) = s * shellInverseFourierInterpolation m x := by
  unfold shellInverseFourierInterpolation
  have hchange :
      ∫ q : ℝ × ℝ,
          m q * Complex.exp (Complex.I * (momentumPairing q (-x) : ℂ))
          ∂(volume.prod volume) =
        ∫ q : ℝ × ℝ,
          m (-q) * Complex.exp (Complex.I * (momentumPairing (-q) (-x) : ℂ))
          ∂(volume.prod volume) := by
    simpa using (Measure.measurePreserving_neg (volume.prod volume)).integral_comp
      measurableEmbedding_neg
      (fun q : ℝ × ℝ => m (-q) * Complex.exp (Complex.I * (momentumPairing (-q) (-x) : ℂ)))
  rw [hchange]
  simp_rw [hm, mul_assoc, show ∀ q : ℝ × ℝ, momentumPairing (-q) (-x) = momentumPairing q x
    from fun q => by simp [momentumPairing]]
  rw [integral_const_mul, mul_smul_comm]

private theorem torusProbeKernel_neg_of_parity (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    (m : ℝ × ℝ → ℂ) (s : ℂ) (hm : ∀ q, m (-q) = s * m q) (x : ℝ × ℝ) :
    torusProbeKernel c0 L m (-x) = s * torusProbeKernel c0 L m x := by
  classical
  let f (n : ℤ × ℤ) : ℤ × ℤ := (-n.1 - 1, -n.2 - 1)
  have hf : Function.Involutive f := fun n => Prod.ext (by simp [f]) (by simp [f])
  have hmode (n : ℤ × ℤ) : adaptedMode L (f n) = -adaptedMode L n := by
    apply Prod.ext <;> simp [adaptedMode, f] <;> ring
  have hmem (n : ℤ × ℤ) (hn : n ∈ irModes c0 L) : f n ∈ irModes c0 L := by
    by_contra h
    have hl := le_planeNorm_of_not_mem_irModes hc hL h
    rw [hmode, show planeNorm (-adaptedMode L n) = planeNorm (adaptedMode L n) by
      simp [planeNorm]] at hl
    exact (not_lt_of_ge hl) ((Finset.mem_filter.mp hn).2)
  have hsum :
      (∑ n ∈ irModes c0 L, m (adaptedMode L n) *
        Complex.exp (Complex.I * (momentumPairing (adaptedMode L n) (-x) : ℂ))) =
      ∑ n ∈ irModes c0 L, s * (m (adaptedMode L n) *
        Complex.exp (Complex.I * (momentumPairing (adaptedMode L n) x : ℂ))) := by
    symm
    refine Finset.sum_bij (fun n _ => f n) hmem
      (fun n _ n' _ h => hf.injective h) (fun n hn => ⟨f n, hmem n hn, hf n⟩) ?_
    intro n _
    rw [hmode, show momentumPairing (-adaptedMode L n) (-x) = momentumPairing (adaptedMode L n) x
      by simp [momentumPairing], hm]
    ring
  rw [torusProbeKernel, hsum, ← Finset.mul_sum, torusProbeKernel]
  ring

/-- Reversing a selected jet line contributes the same power of minus
one on the finite torus and in the plane. The power is the total
coordinate derivative order plus one from the odd covariance. -/
theorem taylorShellLine_neg (P : GMT20Parameters) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    (z : ℂ) (w : ℤˣ) (a b : TaylorJetOrder) (x : ℝ × ℝ) :
    let m := P.taylorShellSymbol c0 z w a b
    let s : ℂ := (-1) ^ ((a.1 : ℕ) + (a.2 : ℕ) + (b.1 : ℕ) + (b.2 : ℕ) + 1)
    torusProbeKernel c0 L m (-x) = s * torusProbeKernel c0 L m x ∧
      shellInverseFourierInterpolation m (-x) = s * shellInverseFourierInterpolation m x := by
  dsimp only
  let m := P.taylorShellSymbol c0 z w a b
  let s : ℂ := (-1) ^ ((a.1 : ℕ) + (a.2 : ℕ) + (b.1 : ℕ) + (b.2 : ℕ) + 1)
  have hm (q : ℝ × ℝ) : m (-q) = s * m q := by
    simp only [m, s, taylorShellSymbol, P.shellMultiplier_neg, taylorJetMultiplier,
      Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg, pow_add, pow_one]
    rw [neg_eq_neg_one_mul (q.1 : ℂ), neg_eq_neg_one_mul (q.2 : ℂ)]
    simp only [mul_pow]
    ring
  exact ⟨torusProbeKernel_neg_of_parity c0 hc hL m s hm x,
    shellInverseFourierInterpolation_neg_of_parity m s hm x⟩

/-- The absolute defect of one full BBF product is unchanged when
selected contractions are oriented from black to white on both sides. -/
theorem norm_taylorShellLine_product_defect_flip (P : GMT20Parameters)
    (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (z : ℂ)
    {ι : Type*} [Fintype ι] (w : ι → ℤˣ) (a b : ι → TaylorJetOrder)
    (x y : ι → ℝ × ℝ) (flip : ι → Bool) (A B : ℂ) :
    let m i := P.taylorShellSymbol c0 z (w i) (a i) (b i)
    let sign (p : ι → ℝ × ℝ) i := if flip i then -p i else p i
    ‖A * (∏ i, torusProbeKernel c0 L (m i) (sign x i)) -
      B * (∏ i, shellInverseFourierInterpolation (m i) (sign y i))‖ =
      ‖A * (∏ i, torusProbeKernel c0 L (m i) (x i)) -
        B * (∏ i, shellInverseFourierInterpolation (m i) (y i))‖ := by
  intro m sign
  let s (i : ι) : ℂ := if flip i then
    (-1) ^ (((a i).1 : ℕ) + ((a i).2 : ℕ) + ((b i).1 : ℕ) + ((b i).2 : ℕ) + 1)
    else 1
  have hs (i : ι) : ‖s i‖ = 1 := by
    cases h : flip i <;> simp [s, h, norm_pow]
  have ht (i : ι) : torusProbeKernel c0 L (m i) (sign x i) =
      s i * torusProbeKernel c0 L (m i) (x i) := by
    cases h : flip i
    · simp [s, sign, h]
    · exact (by simpa only [m, s, sign, h, ite_true] using
        (P.taylorShellLine_neg c0 hc hL z (w i) (a i) (b i) (x i)).1)
  have hp (i : ι) : shellInverseFourierInterpolation (m i) (sign y i) =
      s i * shellInverseFourierInterpolation (m i) (y i) := by
    cases h : flip i
    · simp [s, sign, h]
    · exact (by simpa only [m, s, sign, h, ite_true] using
        (P.taylorShellLine_neg c0 hc hL z (w i) (a i) (b i) (y i)).2)
  simp_rw [ht, hp]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    mul_left_comm A, mul_left_comm B, ← mul_sub, norm_mul, norm_prod]
  simp [hs]

end TiltedIsing.Impl.Reference.GMT20Parameters
