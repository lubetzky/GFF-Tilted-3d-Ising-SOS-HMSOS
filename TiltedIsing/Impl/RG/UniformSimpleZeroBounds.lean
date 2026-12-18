-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsCore

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

/-!
# Compact-uniform simple-zero bounds

This file formalizes the compact-family assertion in §5.1 [`sec:fat-determinant`].
Weights are carried by their Euclidean coordinates so that compact families have the ordinary
subspace topology. The proof uses a uniform lower bound for the derivatives on the unit sphere,
uniform continuity of the derivative on compact sets, and compactness of the zero-free region.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- The normalized liquid-weight condition on Euclidean coordinates `(a,b,c)` from §5.1 [`sec:fat-determinant`]. -/
def IsNormalizedLiquidWeight (x : ℝ × ℝ × ℝ) : Prop :=
  0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧
    x.1 < x.2.1 + x.2.2 ∧ x.2.1 < x.1 + x.2.2 ∧ x.2.2 < x.1 + x.2.1 ∧
    max x.1 (max x.2.1 x.2.2) = 1

/-- Euclidean coordinates for one normalized liquid weight triple. -/
abbrev NormalizedLiquidWeight := {x : ℝ × ℝ × ℝ // IsNormalizedLiquidWeight x}

/-- Interpret a normalized liquid-weight coordinate as the existing determinant weight carrier.
The two carriers have identical coordinates; this bridge only adds the proofs required by
`LiquidHoneycombWeights`. -/
def NormalizedLiquidWeight.toLiquidHoneycombWeights (x : NormalizedLiquidWeight) :
    LiquidHoneycombWeights := {
      a := x.1.1
      b := x.1.2.1
      c := x.1.2.2
      a_pos := x.2.1
      b_pos := x.2.2.1
      c_pos := x.2.2.2.1
      a_lt := x.2.2.2.2.1
      b_lt := x.2.2.2.2.2.1
      c_lt := x.2.2.2.2.2.2.1
      max_eq_one := x.2.2.2.2.2.2.2
    }

/-- The first triangle angle, expressed directly on the Euclidean weight carrier
(§5.1 [`sec:fat-determinant`]). -/
noncomputable def normalizedLiquidAngle₁ (x : NormalizedLiquidWeight) : ℝ :=
  Real.arccos ((x.1.2.2 ^ 2 - x.1.1 ^ 2 - x.1.2.1 ^ 2) /
    (2 * x.1.1 * x.1.2.1))

/-- The second triangle angle, expressed directly on the Euclidean weight carrier
(§5.1 [`sec:fat-determinant`]). -/
noncomputable def normalizedLiquidAngle₂ (x : NormalizedLiquidWeight) : ℝ :=
  Real.arccos ((x.1.2.1 ^ 2 - x.1.1 ^ 2 - x.1.2.2 ^ 2) /
    (2 * x.1.1 * x.1.2.2))

/-- The two liquid zeros on the Euclidean weight carrier (§5.1 [`sec:fat-determinant`]). -/
noncomputable def normalizedLiquidRoot (x : NormalizedLiquidWeight) (s : Bool) : ℝ × ℝ :=
  if s then (normalizedLiquidAngle₁ x, -normalizedLiquidAngle₂ x)
  else (-normalizedLiquidAngle₁ x, normalizedLiquidAngle₂ x)

/-- The normalized-coordinate symbol `a + b exp(i k₁) + c exp(i k₂)` from
§5.1 [`sec:fat-determinant`]. -/
noncomputable def normalizedLiquidSymbol (x : NormalizedLiquidWeight) (k : ℝ × ℝ) : ℂ :=
  (x.1.1 : ℂ) + (x.1.2.1 : ℂ) * Complex.exp (Complex.I * (k.1 : ℂ)) +
    (x.1.2.2 : ℂ) * Complex.exp (Complex.I * (k.2 : ℂ))

/-- The real Jacobian determinant in the source convention, expressed on the coordinate carrier
(§5.1 [`sec:fat-determinant`]). -/
noncomputable def normalizedLiquidJacobian (x : NormalizedLiquidWeight)
    (p : ℝ × ℝ) : ℝ :=
  x.1.2.1 * x.1.2.2 * Real.sin (p.2 - p.1)

private theorem normalizedLiquidRoot_eq_source (x : NormalizedLiquidWeight) (s : Bool) :
    normalizedLiquidRoot x s =
      if s then liquidRootPlus x.toLiquidHoneycombWeights
      else liquidRootMinus x.toLiquidHoneycombWeights := by
  cases s <;> simp [normalizedLiquidRoot, normalizedLiquidAngle₁,
    normalizedLiquidAngle₂, liquidRootPlus, liquidRootMinus, liquidRootAngle₁,
    liquidRootAngle₂, NormalizedLiquidWeight.toLiquidHoneycombWeights]

private theorem normalizedLiquidSymbol_eq_source (x : NormalizedLiquidWeight)
    (k : ℝ × ℝ) :
    normalizedLiquidSymbol x k = kasteleynSymbol x.toLiquidHoneycombWeights k := by
  simp [normalizedLiquidSymbol, kasteleynSymbol,
    NormalizedLiquidWeight.toLiquidHoneycombWeights]

private theorem normalizedLiquidJacobian_eq_source (x : NormalizedLiquidWeight)
    (p : ℝ × ℝ) :
    normalizedLiquidJacobian x p =
      kasteleynJacobianDeterminant x.toLiquidHoneycombWeights p := by
  rw [kasteleynJacobianDeterminant_eq]
  rfl

private theorem normalizedLiquidAngle₁_continuous :
    Continuous normalizedLiquidAngle₁ := by
  have hnum : Continuous fun x : NormalizedLiquidWeight =>
      x.1.2.2 ^ 2 - x.1.1 ^ 2 - x.1.2.1 ^ 2 := by fun_prop
  have hden : Continuous fun x : NormalizedLiquidWeight => 2 * x.1.1 * x.1.2.1 := by
    fun_prop
  have hden0 : ∀ x : NormalizedLiquidWeight, 2 * x.1.1 * x.1.2.1 ≠ 0 := by
    intro x
    rcases x.2 with ⟨ha, hb, hc, _, _, _, _⟩
    positivity
  exact Real.continuous_arccos.comp (hnum.div₀ hden hden0)

private theorem normalizedLiquidAngle₂_continuous :
    Continuous normalizedLiquidAngle₂ := by
  have hnum : Continuous fun x : NormalizedLiquidWeight =>
      x.1.2.1 ^ 2 - x.1.1 ^ 2 - x.1.2.2 ^ 2 := by fun_prop
  have hden : Continuous fun x : NormalizedLiquidWeight => 2 * x.1.1 * x.1.2.2 := by
    fun_prop
  have hden0 : ∀ x : NormalizedLiquidWeight, 2 * x.1.1 * x.1.2.2 ≠ 0 := by
    intro x
    rcases x.2 with ⟨ha, hb, hc, _, _, _, _⟩
    positivity
  exact Real.continuous_arccos.comp (hnum.div₀ hden hden0)

private theorem normalizedLiquidRoot_continuous (s : Bool) :
    Continuous (fun x : NormalizedLiquidWeight => normalizedLiquidRoot x s) := by
  cases s with
  | false =>
      change Continuous (fun x : NormalizedLiquidWeight =>
        (-normalizedLiquidAngle₁ x, normalizedLiquidAngle₂ x))
      exact normalizedLiquidAngle₁_continuous.neg.prodMk normalizedLiquidAngle₂_continuous
  | true =>
      change Continuous (fun x : NormalizedLiquidWeight =>
        (normalizedLiquidAngle₁ x, -normalizedLiquidAngle₂ x))
      exact normalizedLiquidAngle₁_continuous.prodMk normalizedLiquidAngle₂_continuous.neg

/-- Euclidean distance from a momentum to the nearer liquid zero, matching the distance to
`{k₊,k₋}` in §5.1 [`sec:fat-determinant`]. -/
noncomputable def normalizedLiquidRootDistance (x : NormalizedLiquidWeight)
    (k : ℝ × ℝ) : ℝ :=
  min (momentumNorm (k - normalizedLiquidRoot x true))
    (momentumNorm (k - normalizedLiquidRoot x false))

private noncomputable def uniformComplexExpReal (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (x : ℂ))

private theorem uniformComplexExpReal_continuous : Continuous uniformComplexExpReal := by
  fun_prop [uniformComplexExpReal]

private theorem uniformComplexExpReal_hasDerivAt (x : ℝ) :
    HasDerivAt uniformComplexExpReal (Complex.I * uniformComplexExpReal x) x := by
  have hinner : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I x := by
    simpa [mul_comm] using
      (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).const_mul Complex.I
  convert (Complex.hasDerivAt_exp (Complex.I * (x : ℂ))).comp x hinner using 1
  · funext t
    rfl
  · simp [uniformComplexExpReal, mul_comm]

private theorem uniformComplexExpReal_trig (x : ℝ) :
    uniformComplexExpReal x = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [uniformComplexExpReal,
    show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring,
    Complex.exp_ofReal_mul_I]

/-- The real derivative of the honeycomb symbol at a momentum, as a continuous linear map
`ℝ² → ℂ` (§5.1 [`sec:fat-determinant`]). -/
private noncomputable def uniformSymbolDerivative (w : LiquidHoneycombWeights)
    (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight
      ((w.b : ℂ) * Complex.I * uniformComplexExpReal p.1)) +
    ((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight
      ((w.c : ℂ) * Complex.I * uniformComplexExpReal p.2))

private theorem uniformSymbolDerivative_hasFDerivAt (w : LiquidHoneycombWeights)
    (p : ℝ × ℝ) : HasFDerivAt (kasteleynSymbol w)
      (uniformSymbolDerivative w p) p := by
  have h1 : HasDerivAt (fun x : ℝ => (w.b : ℂ) * uniformComplexExpReal x)
      ((w.b : ℂ) * Complex.I * uniformComplexExpReal p.1) p.1 := by
    convert (uniformComplexExpReal_hasDerivAt p.1).const_mul (w.b : ℂ) using 1 <;>
      simp [uniformComplexExpReal, mul_assoc, mul_left_comm, mul_comm]
  have h2 : HasDerivAt (fun x : ℝ => (w.c : ℂ) * uniformComplexExpReal x)
      ((w.c : ℂ) * Complex.I * uniformComplexExpReal p.2) p.2 := by
    convert (uniformComplexExpReal_hasDerivAt p.2).const_mul (w.c : ℂ) using 1 <;>
      simp [uniformComplexExpReal, mul_assoc, mul_left_comm, mul_comm]
  have h1' : HasFDerivAt (fun k : ℝ × ℝ =>
      (w.b : ℂ) * uniformComplexExpReal k.1)
      (((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight
        ((w.b : ℂ) * Complex.I * uniformComplexExpReal p.1))) p := by
    convert h1.hasFDerivAt.comp p hasFDerivAt_fst using 1 <;>
      ext <;> simp [ContinuousLinearMap.smulRight_apply, mul_assoc]
  have h2' : HasFDerivAt (fun k : ℝ × ℝ =>
      (w.c : ℂ) * uniformComplexExpReal k.2)
      (((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight
        ((w.c : ℂ) * Complex.I * uniformComplexExpReal p.2))) p := by
    convert h2.hasFDerivAt.comp p hasFDerivAt_snd using 1 <;>
      ext <;> simp [ContinuousLinearMap.smulRight_apply, mul_assoc]
  have hconst : HasFDerivAt (fun _ : ℝ × ℝ => (w.a : ℂ))
      (0 : (ℝ × ℝ) →L[ℝ] ℂ) p := by
    simpa using hasFDerivAt_const (w.a : ℂ) p
  convert hconst.add (h1'.add h2') using 1
  · funext k
    simp only [kasteleynSymbol, uniformComplexExpReal, Pi.add_apply]
    abel_nf
  · simp [uniformSymbolDerivative]

private theorem uniformSymbolDerivative_re (w : LiquidHoneycombWeights)
    (p q : ℝ × ℝ) :
    (uniformSymbolDerivative w p q).re =
      -w.b * Real.sin p.1 * q.1 - w.c * Real.sin p.2 * q.2 := by
  simp [uniformSymbolDerivative, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    uniformComplexExpReal_trig, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  ring_nf

private theorem uniformSymbolDerivative_im (w : LiquidHoneycombWeights)
    (p q : ℝ × ℝ) :
    (uniformSymbolDerivative w p q).im =
      w.b * Real.cos p.1 * q.1 + w.c * Real.cos p.2 * q.2 := by
  simp [uniformSymbolDerivative, Complex.mul_re, Complex.mul_im, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    uniformComplexExpReal_trig, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  ring_nf

private theorem normalizedRootSymbolDerivative_continuous (s : Bool) :
    Continuous (fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
      uniformSymbolDerivative z.1.toLiquidHoneycombWeights
        (normalizedLiquidRoot z.1 s + z.2)) := by
  let C₁ : (ℝ × ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let C₂ : (ℝ × ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hp : Continuous fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
      normalizedLiquidRoot z.1 s + z.2 := by
    exact (normalizedLiquidRoot_continuous s).comp continuous_fst |>.add continuous_snd
  have hfst : Continuous fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
      (normalizedLiquidRoot z.1 s + z.2).1 := continuous_fst.comp hp
  have hsnd : Continuous fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
      (normalizedLiquidRoot z.1 s + z.2).2 := continuous_snd.comp hp
  have hwB : Continuous fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
      (z.1.toLiquidHoneycombWeights.b : ℂ) := by fun_prop [LiquidHoneycombWeights]
  have hwC : Continuous fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
      (z.1.toLiquidHoneycombWeights.c : ℂ) := by fun_prop [LiquidHoneycombWeights]
  let coeffB : NormalizedLiquidWeight × (ℝ × ℝ) → ℂ := fun z =>
      (z.1.toLiquidHoneycombWeights.b : ℂ) * Complex.I *
        uniformComplexExpReal ((normalizedLiquidRoot z.1 s + z.2).1)
  let coeffC : NormalizedLiquidWeight × (ℝ × ℝ) → ℂ := fun z =>
      (z.1.toLiquidHoneycombWeights.c : ℂ) * Complex.I *
        uniformComplexExpReal ((normalizedLiquidRoot z.1 s + z.2).2)
  have hb : Continuous coeffB := by
    change Continuous (fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
      (z.1.toLiquidHoneycombWeights.b : ℂ) * Complex.I *
        uniformComplexExpReal ((normalizedLiquidRoot z.1 s + z.2).1))
    exact (hwB.mul continuous_const).mul
      (uniformComplexExpReal_continuous.comp hfst)
  have hc : Continuous coeffC := by
    change Continuous (fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
      (z.1.toLiquidHoneycombWeights.c : ℂ) * Complex.I *
        uniformComplexExpReal ((normalizedLiquidRoot z.1 s + z.2).2))
    exact (hwC.mul continuous_const).mul
      (uniformComplexExpReal_continuous.comp hsnd)
  have hterm₁ : Continuous fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
      C₁.smulRight (coeffB z) := by
    have heq : (fun z : NormalizedLiquidWeight × (ℝ × ℝ) => C₁.smulRight (coeffB z)) =
        fun z => coeffB z • C₁ := by
      funext z
      exact ContinuousLinearMap.ext fun q => by
        simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm]
    rw [heq]
    exact hb.smul continuous_const
  have hterm₂ : Continuous fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
      C₂.smulRight (coeffC z) := by
    have heq : (fun z : NormalizedLiquidWeight × (ℝ × ℝ) => C₂.smulRight (coeffC z)) =
        fun z => coeffC z • C₂ := by
      funext z
      exact ContinuousLinearMap.ext fun q => by
        simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm]
    rw [heq]
    exact hc.smul continuous_const
  have hweights : (fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
      uniformSymbolDerivative z.1.toLiquidHoneycombWeights
        (normalizedLiquidRoot z.1 s + z.2)) =
      fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
        C₁.smulRight (coeffB z) + C₂.smulRight (coeffC z) := by
    funext z
    simp [uniformSymbolDerivative, C₁, C₂, coeffB, coeffC]
  rw [hweights]
  exact hterm₁.add hterm₂

/-- The derivative is injective at either liquid zero, using the nonzero real Jacobian
(§5.1 [`sec:fat-determinant`]). -/
private theorem uniformSymbolDerivative_injective_at_root (w : LiquidHoneycombWeights)
    (p : ℝ × ℝ) (hp : p = liquidRootPlus w ∨ p = liquidRootMinus w) :
    Function.Injective (uniformSymbolDerivative w p) := by
  have hsin : Real.sin (p.1 - p.2) ≠ 0 := by
    rcases hp with h | h
    · simpa [h, liquidRootPlus] using liquidRootAngles_sum_sin_ne_zero w
    · rw [h, liquidRootMinus]
      have heq : -liquidRootAngle₁ w - liquidRootAngle₂ w =
          -(liquidRootAngle₁ w + liquidRootAngle₂ w) := by ring
      rw [heq, Real.sin_neg]
      exact neg_ne_zero.mpr (liquidRootAngles_sum_sin_ne_zero w)
  have hsin2 : Real.sin p.2 ≠ 0 := by
    rcases hp with h | h
    · simpa [h, liquidRootPlus, Real.sin_neg] using
        neg_ne_zero.mpr (ne_of_gt (Real.sin_pos_of_mem_Ioo
          (liquidRootAngles_mem_Ioo w).2))
    · simpa [h, liquidRootMinus] using
        ne_of_gt (Real.sin_pos_of_mem_Ioo (liquidRootAngles_mem_Ioo w).2)
  intro x y hxy
  have hr : -w.b * Real.sin p.1 * (x.1 - y.1) -
      w.c * Real.sin p.2 * (x.2 - y.2) = 0 := by
    have h := congrArg Complex.re hxy
    rw [uniformSymbolDerivative_re, uniformSymbolDerivative_re] at h
    nlinarith
  have hi : w.b * Real.cos p.1 * (x.1 - y.1) +
      w.c * Real.cos p.2 * (x.2 - y.2) = 0 := by
    have h := congrArg Complex.im hxy
    rw [uniformSymbolDerivative_im, uniformSymbolDerivative_im] at h
    nlinarith
  have hdet : w.b * Real.sin (p.1 - p.2) * (x.1 - y.1) = 0 := by
    rw [Real.sin_sub]
    linear_combination -Real.cos p.2 * hr - Real.sin p.2 * hi
  have hb : w.b * Real.sin (p.1 - p.2) ≠ 0 :=
    mul_ne_zero (ne_of_gt w.b_pos) hsin
  have hx : x.1 - y.1 = 0 := by
    rcases mul_eq_zero.mp hdet with h | h
    · exact False.elim (hb h)
    · exact h
  have hc : -w.c * Real.sin p.2 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (ne_of_gt w.c_pos)) hsin2
  have hy : x.2 - y.2 = 0 := by
    have h' : -w.c * Real.sin p.2 * (x.2 - y.2) = 0 := by
      simpa [hx] using hr
    exact (mul_eq_zero.mp h').resolve_left hc
  exact Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy)

/-- Uniform continuity of the derivative on a compact weight family times a unit ball gives a
uniform derivative variation bound at each moving zero. -/
private theorem compact_root_derivative_variation (K : Set NormalizedLiquidWeight)
    (hK : IsCompact K) (s : Bool) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ q : ℝ × ℝ, ‖q‖ < δ → ‖q‖ ≤ 1 →
      ‖uniformSymbolDerivative x.toLiquidHoneycombWeights
          (normalizedLiquidRoot x s + q) -
        uniformSymbolDerivative x.toLiquidHoneycombWeights
          (normalizedLiquidRoot x s)‖ < ε := by
  let B : Set (ℝ × ℝ) := Metric.closedBall 0 1
  let D : Set (NormalizedLiquidWeight × (ℝ × ℝ)) := K ×ˢ B
  have hB : IsCompact B := isCompact_closedBall 0 1
  have hD : IsCompact D := hK.prod hB
  have hcont : ContinuousOn
      (fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
        uniformSymbolDerivative z.1.toLiquidHoneycombWeights
          (normalizedLiquidRoot z.1 s + z.2)) D :=
    (normalizedRootSymbolDerivative_continuous s).continuousOn
  have huc := hD.uniformContinuousOn_of_continuous hcont
  obtain ⟨δ, hδpos, hδ⟩ := (Metric.uniformContinuousOn_iff.mp huc) ε hε
  refine ⟨δ, hδpos, ?_⟩
  intro x hx q hqδ hqle
  have hqmem : (x, q) ∈ D := by
    refine ⟨hx, ?_⟩
    simpa [B, Metric.mem_closedBall, dist_eq_norm] using hqle
  have h0mem : (x, (0 : ℝ × ℝ)) ∈ D := by
    refine ⟨hx, ?_⟩
    simp [B, Metric.mem_closedBall]
  have hdist : dist (x, q) (x, (0 : ℝ × ℝ)) < δ := by
    simpa [Prod.dist_eq, dist_eq_norm] using hqδ
  have hout := hδ (x, q) hqmem (x, (0 : ℝ × ℝ)) h0mem hdist
  rw [dist_eq_norm] at hout
  simpa [add_zero] using hout

/-- A compact family has a common positive lower bound for the two root derivatives on the
product-norm unit sphere. The proof is the compactness step in the quantitative inverse function
argument for §5.1 [`sec:fat-determinant`]. -/
private theorem compact_root_derivative_floor (K : Set NormalizedLiquidWeight)
    (hK : IsCompact K) :
    ∃ m > 0, ∀ x ∈ K, ∀ s : Bool, ∀ q : ℝ × ℝ,
      ‖q‖ = 1 → m ≤ ‖uniformSymbolDerivative x.toLiquidHoneycombWeights
        (normalizedLiquidRoot x s) q‖ := by
  classical
  let S : Set (ℝ × ℝ) := Metric.sphere 0 1
  have hS : IsCompact S := by
    exact isCompact_sphere 0 1
  have hRootD : ∀ s : Bool, Continuous
      (fun x : NormalizedLiquidWeight =>
        uniformSymbolDerivative x.toLiquidHoneycombWeights (normalizedLiquidRoot x s)) := by
    intro s
    have hmap : Continuous (fun x : NormalizedLiquidWeight =>
        ((x, (0 : ℝ × ℝ)) : NormalizedLiquidWeight × (ℝ × ℝ))) :=
      continuous_id.prodMk continuous_const
    have h := (normalizedRootSymbolDerivative_continuous s).comp hmap
    change Continuous (fun x : NormalizedLiquidWeight =>
      uniformSymbolDerivative x.toLiquidHoneycombWeights
        (normalizedLiquidRoot x s + (0 : ℝ × ℝ))) at h
    simpa using h
  have hcont : ∀ s : Bool,
      Continuous (fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
        ‖uniformSymbolDerivative z.1.toLiquidHoneycombWeights
          (normalizedLiquidRoot z.1 s) z.2‖) := by
    intro s
    have hroot : Continuous (fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
        uniformSymbolDerivative z.1.toLiquidHoneycombWeights (normalizedLiquidRoot z.1 s)) :=
      (hRootD s).comp continuous_fst
    have happly := hroot.clm_apply continuous_snd
    simpa using happly.norm
  have hpos : ∀ s : Bool, ∀ z : NormalizedLiquidWeight × (ℝ × ℝ),
      z ∈ K ×ˢ S →
      0 < ‖uniformSymbolDerivative z.1.toLiquidHoneycombWeights
        (normalizedLiquidRoot z.1 s) z.2‖ := by
    intro s z hz
    rcases Set.mem_prod.mp hz with ⟨hx, hq⟩
    have hqnorm : ‖z.2‖ = 1 := by
      simpa [S, Metric.mem_sphere, dist_eq_norm] using hq
    have hqne : z.2 ≠ 0 := by
      intro h
      rw [h] at hqnorm
      norm_num at hqnorm
    have hp : normalizedLiquidRoot z.1 s =
        liquidRootPlus z.1.toLiquidHoneycombWeights ∨
        normalizedLiquidRoot z.1 s =
          liquidRootMinus z.1.toLiquidHoneycombWeights := by
      have hroot := normalizedLiquidRoot_eq_source z.1 s
      cases s <;> simp_all [normalizedLiquidRoot]
    have hinj := uniformSymbolDerivative_injective_at_root
      z.1.toLiquidHoneycombWeights (normalizedLiquidRoot z.1 s) hp
    have hval : uniformSymbolDerivative z.1.toLiquidHoneycombWeights
        (normalizedLiquidRoot z.1 s) z.2 ≠ 0 := by
      intro hzero
      have hz0 : z.2 = 0 := hinj (by simpa using hzero)
      exact hqne hz0
    exact norm_pos_iff.mpr hval
  have hfloor : ∀ s : Bool, ∃ m > 0, ∀ z ∈ K ×ˢ S,
      m ≤ ‖uniformSymbolDerivative z.1.toLiquidHoneycombWeights
        (normalizedLiquidRoot z.1 s) z.2‖ := by
    intro s
    obtain ⟨m, hmpos, hm⟩ := (hK.prod hS).exists_forall_le'
      ((hcont s).continuousOn) (hpos s)
    exact ⟨m, hmpos, hm⟩
  obtain ⟨mPlus, hmPlusPos, hmPlus⟩ := hfloor true
  obtain ⟨mMinus, hmMinusPos, hmMinus⟩ := hfloor false
  refine ⟨min mPlus mMinus, lt_min hmPlusPos hmMinusPos, ?_⟩
  intro x hx s q hq
  have hmem : (x, q) ∈ K ×ˢ S := ⟨hx, by
    simpa [S, Metric.mem_sphere, dist_eq_norm] using hq⟩
  cases s with
  | true => exact (min_le_left _ _).trans (hmPlus (x, q) hmem)
  | false => exact (min_le_right _ _).trans (hmMinus (x, q) hmem)

private theorem compact_root_derivative_lower (K : Set NormalizedLiquidWeight)
    (hK : IsCompact K) :
    ∃ m > 0, ∀ x ∈ K, ∀ s : Bool, ∀ q : ℝ × ℝ,
      m * ‖q‖ ≤ ‖uniformSymbolDerivative x.toLiquidHoneycombWeights
        (normalizedLiquidRoot x s) q‖ := by
  obtain ⟨m, hmpos, hm⟩ := compact_root_derivative_floor K hK
  refine ⟨m, hmpos, ?_⟩
  intro x hx s q
  by_cases hq : q = 0
  · subst q
    simp
  · have hqnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq
    let u : ℝ × ℝ := ‖q‖⁻¹ • q
    have hu : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul]
      simp [hqnorm.ne']
    have hunit := hm x hx s u hu
    have hqdecomp : q = ‖q‖ • u := by
      dsimp [u]
      simp [smul_smul, hqnorm.ne']
    have hscale : m * ‖q‖ ≤ ‖‖q‖ •
        uniformSymbolDerivative x.toLiquidHoneycombWeights
          (normalizedLiquidRoot x s) u‖ := by
      calc
        m * ‖q‖ = ‖q‖ * m := by ring
        _ ≤ ‖q‖ *
            ‖uniformSymbolDerivative x.toLiquidHoneycombWeights
              (normalizedLiquidRoot x s) u‖ :=
          mul_le_mul_of_nonneg_left hunit (norm_nonneg q)
        _ = ‖‖q‖ • uniformSymbolDerivative x.toLiquidHoneycombWeights
            (normalizedLiquidRoot x s) u‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)]
    let A := uniformSymbolDerivative x.toLiquidHoneycombWeights
      (normalizedLiquidRoot x s)
    have hA : A q = ‖q‖ • A u := by
      calc
        A q = A (‖q‖ • u) := congrArg A hqdecomp
        _ = ‖q‖ • A u := map_smul A ‖q‖ u
    calc
      m * ‖q‖ ≤ ‖‖q‖ • uniformSymbolDerivative x.toLiquidHoneycombWeights
          (normalizedLiquidRoot x s) u‖ := hscale
      _ = ‖A q‖ := by rw [hA]


/-- A compact family of liquid symbols has a common local linear lower bound at both moving
zeros. The radius is chosen from uniform continuity of the derivative and the derivative floor
on the compact family times the unit sphere (§5.1 [`sec:fat-determinant`]). -/
private theorem compact_local_symbol_bound (K : Set NormalizedLiquidWeight)
    (hK : IsCompact K) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ∀ x ∈ K, ∀ s : Bool, ∀ q : ℝ × ℝ, momentumNorm q < r →
        c * momentumNorm q ≤
          ‖normalizedLiquidSymbol x (normalizedLiquidRoot x s + q)‖ := by
  obtain ⟨m, hmpos, hderiv⟩ := compact_root_derivative_lower K hK
  let sqrtTwo : ℝ := Real.sqrt 2
  have hsqrtTwo : 0 < sqrtTwo := by
    dsimp [sqrtTwo]
    exact Real.sqrt_pos.2 (by norm_num)
  let cLin : ℝ := m / sqrtTwo
  have hcLin : 0 < cLin := by dsimp [cLin]; positivity
  let ε : ℝ := cLin / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨δPlus, hδPlus, hvarPlus⟩ :=
    compact_root_derivative_variation K hK true ε hε
  obtain ⟨δMinus, hδMinus, hvarMinus⟩ :=
    compact_root_derivative_variation K hK false ε hε
  let δMin : ℝ := min δPlus δMinus
  let r : ℝ := min (δMin / 2) 1
  have hr : 0 < r := by
    dsimp [r, δMin]
    exact lt_min (by positivity) (by norm_num)
  have hrOne : r ≤ 1 := by dsimp [r]; exact min_le_right _ _
  have hrPlus : r < δPlus := by
    have hhalf : δMin / 2 < δMin := by
      dsimp [δMin]
      rcases le_total δPlus δMinus with h | h
      · rw [min_eq_left h]
        linarith
      · rw [min_eq_right h]
        linarith
    exact lt_of_le_of_lt
      (show r ≤ δMin / 2 by change min (δMin / 2) 1 ≤ δMin / 2; exact min_le_left _ _)
      (lt_of_lt_of_le hhalf
        (show δMin ≤ δPlus by change min δPlus δMinus ≤ δPlus; exact min_le_left _ _))
  have hrMinus : r < δMinus := by
    have hhalf : δMin / 2 < δMin := by
      dsimp [δMin]
      rcases le_total δPlus δMinus with h | h
      · rw [min_eq_left h]
        linarith
      · rw [min_eq_right h]
        linarith
    exact lt_of_le_of_lt
      (show r ≤ δMin / 2 by change min (δMin / 2) 1 ≤ δMin / 2; exact min_le_left _ _)
      (lt_of_lt_of_le hhalf
        (show δMin ≤ δMinus by change min δPlus δMinus ≤ δMinus; exact min_le_right _ _))
  refine ⟨r, ε, hr, hε, ?_⟩
  intro x hx s q hq
  have hqProd : ‖q‖ < r :=
    (momentumProductNorm_le q).trans_lt hq
  have hqOne : ‖q‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hqProd hrOne)
  have hvar : ‖uniformSymbolDerivative x.toLiquidHoneycombWeights
      (normalizedLiquidRoot x s + q) -
        uniformSymbolDerivative x.toLiquidHoneycombWeights
          (normalizedLiquidRoot x s)‖ < ε := by
    cases s with
    | true => exact hvarPlus x hx q (lt_trans hqProd hrPlus) hqOne
    | false => exact hvarMinus x hx q (lt_trans hqProd hrMinus) hqOne
  let w := x.toLiquidHoneycombWeights
  let p := normalizedLiquidRoot x s
  let F : (ℝ × ℝ) → ℂ := fun y => kasteleynSymbol w (p + y)
  have hFderiv : ∀ y : ℝ × ℝ,
      HasFDerivAt F (uniformSymbolDerivative w (p + y)) y := by
    intro y
    have hshift : HasFDerivAt (fun z : ℝ × ℝ => p + z)
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) y := by
      simpa using (hasFDerivAt_id y).const_add p
    have hcomp := (uniformSymbolDerivative_hasFDerivAt w (p + y)).comp y hshift
    simpa [F, Function.comp_def, w, p] using hcomp
  have hball0 : (0 : ℝ × ℝ) ∈ Metric.closedBall 0 r := by
    simpa [Metric.mem_closedBall] using hr.le
  have hballq : q ∈ Metric.closedBall 0 r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hqProd.le
  have hbound : ∀ y ∈ Metric.closedBall (0 : ℝ × ℝ) r,
      ‖uniformSymbolDerivative w (p + y) - uniformSymbolDerivative w p‖ ≤ ε := by
    intro y hy
    have hyNorm : ‖y‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hyOne : ‖y‖ ≤ 1 := hyNorm.trans hrOne
    have hhalf : δMin / 2 < δMin := by
      dsimp [δMin]
      rcases le_total δPlus δMinus with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    have hrDelta : r < δMin :=
      lt_of_le_of_lt
        (show r ≤ δMin / 2 by change min (δMin / 2) 1 ≤ δMin / 2; exact min_le_left _ _)
        hhalf
    have hyDelta : ‖y‖ < δMin := lt_of_le_of_lt hyNorm hrDelta
    have hvarY : ‖uniformSymbolDerivative w (p + y) -
        uniformSymbolDerivative w p‖ < ε := by
      cases s with
      | true =>
          exact hvarPlus x hx y (lt_of_lt_of_le hyDelta (by
            change min δPlus δMinus ≤ δPlus
            exact min_le_left _ _)) hyOne
      | false =>
          exact hvarMinus x hx y (lt_of_lt_of_le hyDelta (by
            change min δPlus δMinus ≤ δMinus
            exact min_le_right _ _)) hyOne
    exact le_of_lt hvarY
  have hTaylor := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun y hy => (hFderiv y).hasFDerivWithinAt)
      hbound (convex_closedBall (0 : ℝ × ℝ) r) hball0 hballq
  have hTaylor' : ‖F q - F 0 - uniformSymbolDerivative w p q‖ ≤ ε * ‖q‖ := by
    simpa [F, sub_zero] using hTaylor
  have hrootZero : F 0 = 0 := by
    cases s with
    | true =>
        unfold F
        change kasteleynSymbol w (p + (0 : ℝ × ℝ)) = 0
        rw [show p = normalizedLiquidRoot x true by rfl, add_zero]
        have hp := normalizedLiquidRoot_eq_source x true
        rw [hp]
        exact kasteleynSymbol_liquidRootPlus_zero w
    | false =>
        unfold F
        change kasteleynSymbol w (p + (0 : ℝ × ℝ)) = 0
        rw [show p = normalizedLiquidRoot x false by rfl, add_zero]
        have hp := normalizedLiquidRoot_eq_source x false
        rw [hp]
        exact kasteleynSymbol_liquidRootMinus_zero w
  have hlin := hderiv x hx s q
  have hscale : momentumNorm q / sqrtTwo ≤ ‖q‖ := by
    apply (div_le_iff₀ hsqrtTwo).2
    simpa [mul_comm] using momentumNorm_le_sqrt_two_mul_productNorm q
  have hlinE : cLin * momentumNorm q ≤
      ‖uniformSymbolDerivative w p q‖ := by
    dsimp [cLin, w, p]
    calc
      (m / sqrtTwo) * momentumNorm q = m * (momentumNorm q / sqrtTwo) := by ring
      _ ≤ m * ‖q‖ := mul_le_mul_of_nonneg_left hscale (le_of_lt hmpos)
      _ ≤ ‖uniformSymbolDerivative x.toLiquidHoneycombWeights
          (normalizedLiquidRoot x s) q‖ := hlin
  have herr : ‖F q - F 0 - uniformSymbolDerivative w p q‖ ≤
      ε * momentumNorm q := by
    calc
      ‖F q - F 0 - uniformSymbolDerivative w p q‖ ≤ ε * ‖q‖ := hTaylor'
      _ ≤ ε * momentumNorm q :=
        mul_le_mul_of_nonneg_left (momentumProductNorm_le q) (le_of_lt hε)
  have htriangle : ‖uniformSymbolDerivative w p q‖ ≤
      ‖F q‖ + ‖F q - F 0 - uniformSymbolDerivative w p q‖ := by
    calc
      ‖uniformSymbolDerivative w p q‖ =
          ‖(F q - F 0) - (F q - F 0 - uniformSymbolDerivative w p q)‖ := by
            congr 1 <;> abel
      _ ≤ ‖F q - F 0‖ + ‖F q - F 0 - uniformSymbolDerivative w p q‖ := norm_sub_le _ _
      _ = _ := by rw [hrootZero]; simp
  have hcoef : 2 * ε = cLin := by dsimp [ε]; ring
  have hnonneg : 0 ≤ momentumNorm q := Real.sqrt_nonneg _
  have hresult : ε * momentumNorm q ≤ ‖F q‖ := by
    nlinarith [hlinE, htriangle, herr, hcoef, hnonneg]
  have hFq : F q = normalizedLiquidSymbol x (p + q) := by
    dsimp [F, w]
    exact (normalizedLiquidSymbol_eq_source x (p + q)).symm
  simpa [p] using hFq ▸ hresult

private theorem normalizedLiquidRootDistance_continuous :
    Continuous (fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
      normalizedLiquidRootDistance z.1 z.2) := by
  have hnorm : Continuous momentumNorm := by
    unfold momentumNorm
    fun_prop
  have hplusRoot : Continuous (fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
      normalizedLiquidRoot z.1 true) :=
    (normalizedLiquidRoot_continuous true).comp continuous_fst
  have hminusRoot : Continuous (fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
      normalizedLiquidRoot z.1 false) :=
    (normalizedLiquidRoot_continuous false).comp continuous_fst
  have hplus : Continuous (fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
      momentumNorm (z.2 - normalizedLiquidRoot z.1 true)) :=
    hnorm.comp (continuous_snd.sub hplusRoot)
  have hminus : Continuous (fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
      momentumNorm (z.2 - normalizedLiquidRoot z.1 false)) :=
    hnorm.comp (continuous_snd.sub hminusRoot)
  simpa [normalizedLiquidRootDistance] using hplus.min hminus

private theorem normalizedLiquidSymbol_norm_continuous :
    Continuous (fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
      ‖normalizedLiquidSymbol z.1 z.2‖) := by
  have hsymbol : Continuous (fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
      normalizedLiquidSymbol z.1 z.2) := by
    fun_prop [normalizedLiquidSymbol]
  exact hsymbol.norm

private theorem normalizedLiquidJacobian_continuous (s : Bool) :
    Continuous (fun x : NormalizedLiquidWeight =>
      normalizedLiquidJacobian x (normalizedLiquidRoot x s)) := by
  have hroot := normalizedLiquidRoot_continuous s
  have hjac : Continuous (fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
      normalizedLiquidJacobian z.1 z.2) := by
    fun_prop [normalizedLiquidJacobian]
  exact (hjac.comp (continuous_id.prodMk hroot))

private theorem compact_away_symbol_bound (K : Set NormalizedLiquidWeight)
    (hK : IsCompact K) (r : ℝ) (hr : 0 < r) :
    ∃ cAway > 0, ∀ x ∈ K, ∀ k ∈ momentumSquare,
      r ≤ normalizedLiquidRootDistance x k →
        cAway ≤ ‖normalizedLiquidSymbol x k‖ := by
  let B : Set (ℝ × ℝ) := momentumSquare
  let T : Set (NormalizedLiquidWeight × (ℝ × ℝ)) := K ×ˢ B
  let A : Set (NormalizedLiquidWeight × (ℝ × ℝ)) :=
    T ∩ {z | r ≤ normalizedLiquidRootDistance z.1 z.2}
  have hB : IsCompact B := by
    dsimp [B, momentumSquare]
    exact isCompact_Icc.prod isCompact_Icc
  have hT : IsCompact T := by
    dsimp [T]
    exact hK.prod hB
  have hAclosed : IsClosed {z : NormalizedLiquidWeight × (ℝ × ℝ) |
      r ≤ normalizedLiquidRootDistance z.1 z.2} :=
    isClosed_Ici.preimage normalizedLiquidRootDistance_continuous
  have hA : IsCompact A := by
    dsimp [A]
    exact hT.inter_right hAclosed
  have hcont : ContinuousOn
      (fun z : NormalizedLiquidWeight × (ℝ × ℝ) =>
        ‖normalizedLiquidSymbol z.1 z.2‖) A :=
    normalizedLiquidSymbol_norm_continuous.continuousOn
  have hpos : ∀ z : NormalizedLiquidWeight × (ℝ × ℝ), z ∈ A →
      0 < ‖normalizedLiquidSymbol z.1 z.2‖ := by
    intro z hz
    have hzT : z ∈ T := hz.1
    rcases Set.mem_prod.mp (show z ∈ K ×ˢ B by simpa [T, B] using hzT) with
      ⟨hx, hk⟩
    have hrootdist : 0 < normalizedLiquidRootDistance z.1 z.2 :=
      lt_of_lt_of_le hr hz.2
    have hzero : normalizedLiquidSymbol z.1 z.2 ≠ 0 := by
      intro hμ
      have hsource : kasteleynSymbol z.1.toLiquidHoneycombWeights z.2 = 0 := by
        rw [← normalizedLiquidSymbol_eq_source]
        exact hμ
      have hroots := (kasteleynSymbol_zero_iff_liquidRoots
        z.1.toLiquidHoneycombWeights z.2 hk).mp hsource
      rcases hroots with hplus | hminus
      · have hdist : normalizedLiquidRootDistance z.1 z.2 = 0 := by
          have hroot : normalizedLiquidRoot z.1 true =
              liquidRootPlus z.1.toLiquidHoneycombWeights := by
            simpa using normalizedLiquidRoot_eq_source z.1 true
          simp [normalizedLiquidRootDistance, hroot, hplus, momentumNorm]
        linarith
      · have hdist : normalizedLiquidRootDistance z.1 z.2 = 0 := by
          have hroot : normalizedLiquidRoot z.1 false =
              liquidRootMinus z.1.toLiquidHoneycombWeights := by
            simpa using normalizedLiquidRoot_eq_source z.1 false
          simp [normalizedLiquidRootDistance, hroot, hminus, momentumNorm]
        linarith
    exact norm_pos_iff.mpr hzero
  obtain ⟨cAway, hcAway, hbound⟩ := hA.exists_forall_le' hcont hpos
  refine ⟨cAway, hcAway, ?_⟩
  intro x hx k hk hdist
  have hmem : (x, k) ∈ A := by
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · simpa [T, B] using (show k ∈ B by simpa [B] using hk)
    · simpa using hdist
  exact hbound (x, k) hmem

private theorem compact_root_separation (K : Set NormalizedLiquidWeight)
    (hK : IsCompact K) : ∃ cSep > 0, ∀ x ∈ K,
      cSep ≤ momentumNorm (normalizedLiquidRoot x true - normalizedLiquidRoot x false) := by
  have hcont : Continuous (fun x : NormalizedLiquidWeight =>
      momentumNorm (normalizedLiquidRoot x true - normalizedLiquidRoot x false)) := by
    have hnorm : Continuous momentumNorm := by unfold momentumNorm; fun_prop
    exact hnorm.comp ((normalizedLiquidRoot_continuous true).sub
      (normalizedLiquidRoot_continuous false))
  have hpos : ∀ x : NormalizedLiquidWeight, x ∈ K →
      0 < momentumNorm (normalizedLiquidRoot x true - normalizedLiquidRoot x false) := by
    intro x hx
    have hangle := liquidRootAngles_mem_Ioo x.toLiquidHoneycombWeights
    have hfirst : (normalizedLiquidRoot x true).1 -
        (normalizedLiquidRoot x false).1 ≠ 0 := by
      change normalizedLiquidAngle₁ x - -normalizedLiquidAngle₁ x ≠ 0
      have hsource : 0 < normalizedLiquidAngle₁ x := by
        change 0 < liquidRootAngle₁ x.toLiquidHoneycombWeights
        exact hangle.1.1
      linarith
    have hq : normalizedLiquidRoot x true - normalizedLiquidRoot x false ≠ 0 := by
      intro h
      exact hfirst (by simpa using congrArg Prod.fst h)
    have hcoord :
        (normalizedLiquidRoot x true - normalizedLiquidRoot x false).1 ≠ 0 ∨
        (normalizedLiquidRoot x true - normalizedLiquidRoot x false).2 ≠ 0 := by
      by_cases h1 : (normalizedLiquidRoot x true - normalizedLiquidRoot x false).1 = 0
      · by_cases h2 : (normalizedLiquidRoot x true - normalizedLiquidRoot x false).2 = 0
        · exact False.elim (hq (Prod.ext h1 h2))
        · exact Or.inr h2
      · exact Or.inl h1
    have hsquares : 0 < (normalizedLiquidRoot x true - normalizedLiquidRoot x false).1 ^ 2 +
        (normalizedLiquidRoot x true - normalizedLiquidRoot x false).2 ^ 2 := by
      rcases hcoord with h1 | h2
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)
    dsimp [momentumNorm]
    exact Real.sqrt_pos.2 hsquares
  exact hK.exists_forall_le' hcont.continuousOn hpos

private theorem compact_root_jacobian_lower (K : Set NormalizedLiquidWeight)
    (hK : IsCompact K) : ∃ cJac > 0, ∀ x ∈ K, ∀ s : Bool,
      cJac ≤ |normalizedLiquidJacobian x (normalizedLiquidRoot x s)| := by
  have hpos : ∀ s : Bool, ∀ x : NormalizedLiquidWeight, x ∈ K →
      0 < |normalizedLiquidJacobian x (normalizedLiquidRoot x s)| := by
    intro s x hx
    have hp : normalizedLiquidRoot x s =
        liquidRootPlus x.toLiquidHoneycombWeights ∨
        normalizedLiquidRoot x s = liquidRootMinus x.toLiquidHoneycombWeights := by
      have hroot := normalizedLiquidRoot_eq_source x s
      cases s <;> simp_all [normalizedLiquidRoot]
    have hne := (kasteleynJacobianDeterminant_nonzero_at_root
      x.toLiquidHoneycombWeights (normalizedLiquidRoot x s) hp).2
    rw [normalizedLiquidJacobian_eq_source]
    exact abs_pos.mpr hne
  have hfloor : ∀ s : Bool, ∃ c > 0, ∀ x ∈ K,
      c ≤ |normalizedLiquidJacobian x (normalizedLiquidRoot x s)| := by
    intro s
    have hcont : ContinuousOn
        (fun x : NormalizedLiquidWeight =>
          |normalizedLiquidJacobian x (normalizedLiquidRoot x s)|) K :=
      ((normalizedLiquidJacobian_continuous s).abs).continuousOn
    exact hK.exists_forall_le' hcont (hpos s)
  obtain ⟨cPlus, hcPlus, hPlus⟩ := hfloor true
  obtain ⟨cMinus, hcMinus, hMinus⟩ := hfloor false
  refine ⟨min cPlus cMinus, lt_min hcPlus hcMinus, ?_⟩
  intro x hx s
  cases s with
  | true => exact (min_le_left _ _).trans (hPlus x hx)
  | false => exact (min_le_right _ _).trans (hMinus x hx)

/-- Uniform separation, nonsingular Jacobians, local linear control, and a positive lower bound
away from both liquid zeros on every compact normalized liquid-weight family (§5.1 [`sec:fat-determinant`]). -/
theorem fatPattern_uniformSimpleZeroBounds (K : Set NormalizedLiquidWeight)
    (hK : IsCompact K) :
    ∃ cSep cJac r cLocal cAway : ℝ,
      0 < cSep ∧ 0 < cJac ∧ 0 < r ∧ 0 < cLocal ∧ 0 < cAway ∧
      (∀ x ∈ K, cSep ≤ momentumNorm
        (normalizedLiquidRoot x true - normalizedLiquidRoot x false)) ∧
      (∀ x ∈ K, ∀ s : Bool, cJac ≤
        |normalizedLiquidJacobian x (normalizedLiquidRoot x s)|) ∧
      (∀ x ∈ K, ∀ s : Bool, ∀ q : ℝ × ℝ, momentumNorm q < r →
        cLocal * momentumNorm q ≤
          ‖normalizedLiquidSymbol x (normalizedLiquidRoot x s + q)‖) ∧
      (∀ x ∈ K, ∀ k ∈ momentumSquare,
        r ≤ normalizedLiquidRootDistance x k →
          cAway ≤ ‖normalizedLiquidSymbol x k‖) := by
  obtain ⟨cSep, hcSep, hSep⟩ := compact_root_separation K hK
  obtain ⟨cJac, hcJac, hJac⟩ := compact_root_jacobian_lower K hK
  obtain ⟨r, cLocal, hr, hcLocal, hLocal⟩ := compact_local_symbol_bound K hK
  obtain ⟨cAway, hcAway, hAway⟩ := compact_away_symbol_bound K hK r hr
  exact ⟨cSep, cJac, r, cLocal, cAway, hcSep, hcJac, hr, hcLocal, hcAway,
    hSep, hJac, hLocal, hAway⟩


end TiltedIsing.Impl.RG
