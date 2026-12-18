-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.FreeDimerPressure
public import TiltedIsing.External.Defs.LiquidHoneycombWeights
public import TiltedIsing.External.Defs.FreeGreenKernel
public import TiltedIsing.External.Defs.FreeGreenKernelIntegrand
public import TiltedIsing.External.Defs.KasteleynReciprocal
public import TiltedIsing.External.Defs.KasteleynSymbol
public import TiltedIsing.External.Defs.MomentumSquare

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TiltedIsing.Impl.Grassmann.ExpAdd
public import TiltedIsing.Impl.Dimers.Patterns
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicProposition
public import TiltedIsing.Impl.Lozenge.GeometryProposition
public import TiltedIsing.Impl.Lozenge.TorusGeometry
public import TiltedIsing.External.Defs.MomentumNorm

import Mathlib.Tactic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# RG support and determinant conventions

The source is the paper; the docstrings below cite the definition/display lines.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-! ### `def:rg-admissible#fat-support`, §4 [`sec:model-grassmann`] -/

/-- Planar fatness in the RG support convention, reusing the geometric definition.
The source's torus version takes balls, supports, and boundary layers in the quotient; see the
quotient clause at §4 [`sec:model-grassmann`]. -/
abbrev IsFatSupport (ε R : {x : ℝ // 0 < x})
    (W : Set Lozenge.DiagonalPoint) : Prop := Lozenge.IsFat W ε R

/-- Fatness of a finite planar lozenge-pattern support in the RG convention, reusing the pattern definition. Finiteness is part of the source pattern carrier (§4 [`sec:model-grassmann`]). -/
def IsFatSupportPattern (ε R : {x : ℝ // 0 < x})
    (P : Lozenge.LozengePattern) : Prop := P.1.Finite ∧ Lozenge.IsFatPattern P ε R

/-- Torus fatness on the flat quotient carrier. Balls, area, and supports are all taken in
the quotient, as required by §4 [`sec:model-grassmann`] and the torus geometry. -/
abbrev IsFatTorusSupport (n Θ₁ Θ₂ : ℕ+)
    (W : Set (Lozenge.FlatDiagonalTorus n Θ₁ Θ₂))
    (ε R : {x : ℝ // 0 < x}) : Prop :=
  Lozenge.IsFatTorus n Θ₁ Θ₂ W ε R

/-- Fatness of a quotient honeycomb-pattern support, including patterns that wind around the
torus, using quotient balls and quotient area (§4 [`sec:model-grassmann`]). -/
abbrev IsFatTorusSupportPattern (n Θ₁ Θ₂ : ℕ+)
    (P : Set (Sym2 (Lozenge.QuotientHexVertex (Lozenge.diagonalLattice n Θ₁ Θ₂))))
    (ε R : {x : ℝ // 0 < x}) : Prop :=
  Lozenge.IsFatTorusPattern n Θ₁ Θ₂ P ε R

/-- A pattern contains a specified triangle when one of its lozenges is incident to it.
Rooted counts in §4 [`sec:model-grassmann`] use this incidence condition. -/
def PatternContainsTriangle (P : Lozenge.LozengePattern) (v : Lozenge.HexVertex) : Prop :=
  ∃ e ∈ P.1, e.1 = v ∨ e.2 = v

/-- The rooted count of a finite family of patterns at a specified triangle, as fixed in
§4 [`sec:model-grassmann`]. -/
noncomputable def rootedPatternCount (v : Lozenge.HexVertex)
    (patterns : Finset Lozenge.LozengePattern) : ℕ := by
  classical
  exact (patterns.filter fun P => P.1.Finite ∧ PatternContainsTriangle P v).card

/-!
### Statement — `def:rg-admissible#fat-support`

Lean statements, verbatim:

```lean
abbrev IsFatSupport (ε R : {x : ℝ // 0 < x})
    (W : Set Lozenge.DiagonalPoint) : Prop := Lozenge.IsFat W ε R

def IsFatSupportPattern (ε R : {x : ℝ // 0 < x})
    (P : Lozenge.LozengePattern) : Prop := P.1.Finite ∧ Lozenge.IsFatPattern P ε R

abbrev IsFatTorusSupport (n Θ₁ Θ₂ : ℕ+)
    (W : Set (Lozenge.FlatDiagonalTorus n Θ₁ Θ₂))
    (ε R : {x : ℝ // 0 < x}) : Prop :=
  Lozenge.IsFatTorus n Θ₁ Θ₂ W ε R

abbrev IsFatTorusSupportPattern (n Θ₁ Θ₂ : ℕ+)
    (P : Set (Sym2 (Lozenge.QuotientHexVertex (Lozenge.diagonalLattice n Θ₁ Θ₂))))
    (ε R : {x : ℝ // 0 < x}) : Prop :=
  Lozenge.IsFatTorusPattern n Θ₁ Θ₂ P ε R

def PatternContainsTriangle (P : Lozenge.LozengePattern)
    (v : Lozenge.HexVertex) : Prop :=
  ∃ e ∈ P.1, e.1 = v ∨ e.2 = v

noncomputable def rootedPatternCount (v : Lozenge.HexVertex)
    (patterns : Finset Lozenge.LozengePattern) : ℕ := by
  classical
  exact (patterns.filter fun P => P.1.Finite ∧ PatternContainsTriangle P v).card
```

- Positive parameters `ε` and `R` are subtypes with proofs `0 < ε` and `0 < R`.
- Planar support fatness is `IsFatSupport`; torus support fatness uses the quotient carriers in
  `IsFatTorusSupport` and `IsFatTorusSupportPattern`.
- Finite patterns and a specified root triangle are represented by `IsFatSupportPattern`,
  `PatternContainsTriangle`, and `rootedPatternCount`.
- The inside-ball coverage and exceptional-area inequality are supplied by the cited
  geometric predicates `Lozenge.IsFat`, `Lozenge.IsFatPattern`, and `Lozenge.IsFatTorus`.
-/

/-! ### §5.1 [`sec:fat-determinant`] -/


/-- The product norm on two coordinates is bounded by the source Euclidean momentum norm. -/
theorem momentumProductNorm_le (q : ℝ × ℝ) : ‖q‖ ≤ momentumNorm q := by
  rw [Prod.norm_def]
  apply max_le
  · have hsq : q.1 ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 := by nlinarith [sq_nonneg q.2]
    calc
      ‖q.1‖ = |q.1| := by simp
      _ = Real.sqrt (q.1 ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := Real.sqrt_le_sqrt hsq
      _ = momentumNorm q := rfl
  · have hsq : q.2 ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 := by nlinarith [sq_nonneg q.1]
    calc
      ‖q.2‖ = |q.2| := by simp
      _ = Real.sqrt (q.2 ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := Real.sqrt_le_sqrt hsq
      _ = momentumNorm q := rfl

/-- The source Euclidean momentum norm is at most `√2` times the product norm. -/
theorem momentumNorm_le_sqrt_two_mul_productNorm (q : ℝ × ℝ) :
    momentumNorm q ≤ Real.sqrt 2 * ‖q‖ := by
  have h1 : |q.1| ≤ ‖q‖ := by
    calc
      |q.1| = ‖q.1‖ := by simp
      _ ≤ max ‖q.1‖ ‖q.2‖ := le_max_left _ _
      _ = ‖q‖ := by rw [Prod.norm_def]
  have h2 : |q.2| ≤ ‖q‖ := by
    calc
      |q.2| = ‖q.2‖ := by simp
      _ ≤ max ‖q.1‖ ‖q.2‖ := le_max_right _ _
      _ = ‖q‖ := by rw [Prod.norm_def]
  have h1sq : q.1 ^ 2 ≤ ‖q‖ ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg q.1) (norm_nonneg q)).2 h1
  have h2sq : q.2 ^ 2 ≤ ‖q‖ ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg q.2) (norm_nonneg q)).2 h2
  have hsum : q.1 ^ 2 + q.2 ^ 2 ≤ 2 * ‖q‖ ^ 2 := by nlinarith
  have hroot := Real.sqrt_le_sqrt hsum
  have hsqrt : Real.sqrt (2 * ‖q‖ ^ 2) = Real.sqrt 2 * ‖q‖ := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
  simpa [momentumNorm] using hroot.trans_eq hsqrt

/-- The two triangle angles determining the zeros of the liquid Kasteleyn symbol
(§5.1 [`sec:fat-determinant`]). -/
noncomputable def liquidRootAngle₁ (w : LiquidHoneycombWeights) : ℝ :=
  Real.arccos ((w.c ^ 2 - w.a ^ 2 - w.b ^ 2) / (2 * w.a * w.b))

/-- The second triangle angle determining the zeros of the liquid Kasteleyn symbol
(§5.1 [`sec:fat-determinant`]). -/
noncomputable def liquidRootAngle₂ (w : LiquidHoneycombWeights) : ℝ :=
  Real.arccos ((w.b ^ 2 - w.a ^ 2 - w.c ^ 2) / (2 * w.a * w.c))

/-- The two conjugate zeros in the momentum square, ordered so that the first has positive
first coordinate and negative second coordinate (§5.1 [`sec:fat-determinant`]). -/
noncomputable def liquidRootPlus (w : LiquidHoneycombWeights) : ℝ × ℝ :=
  (liquidRootAngle₁ w, -liquidRootAngle₂ w)

/-- The zero conjugate to `liquidRootPlus` (§5.1 [`sec:fat-determinant`]). -/
noncomputable def liquidRootMinus (w : LiquidHoneycombWeights) : ℝ × ℝ :=
  (-liquidRootAngle₁ w, liquidRootAngle₂ w)

/-- A strict triangle has the cosine ratios in the open interval `(-1,1)`. -/
private theorem triangle_cos_ratio_bounds (x y z : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x < y + z) (hyz : y < x + z) (hzx : z < x + y) :
    -1 < (z ^ 2 - x ^ 2 - y ^ 2) / (2 * x * y) ∧
      (z ^ 2 - x ^ 2 - y ^ 2) / (2 * x * y) < 1 := by
  have hden : 0 < 2 * x * y := by positivity
  have habs : |x - y| < z := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdiffsq : (x - y) ^ 2 < z ^ 2 := by
    have h := (sq_lt_sq₀ (abs_nonneg (x - y)) (le_of_lt hz)).2 habs
    simpa [sq_abs] using h
  have hplus : 0 < x + y - z := by linarith
  have hsum : 0 < x + y + z := by positivity
  have hsumSq : z ^ 2 < (x + y) ^ 2 := by
    nlinarith [mul_pos hplus hsum]
  constructor
  · apply (lt_div_iff₀ hden).2
    nlinarith
  · apply (div_lt_iff₀ hden).2
    nlinarith

/-- The liquid triangle's two cosine ratios lie strictly between `-1` and `1`
(§5.1 [`sec:fat-determinant`]). -/
theorem liquidRootAngle_ratios (w : LiquidHoneycombWeights) :
    -1 < (w.c ^ 2 - w.a ^ 2 - w.b ^ 2) / (2 * w.a * w.b) ∧
      (w.c ^ 2 - w.a ^ 2 - w.b ^ 2) / (2 * w.a * w.b) < 1 ∧
    -1 < (w.b ^ 2 - w.a ^ 2 - w.c ^ 2) / (2 * w.a * w.c) ∧
      (w.b ^ 2 - w.a ^ 2 - w.c ^ 2) / (2 * w.a * w.c) < 1 := by
  have h₁ := triangle_cos_ratio_bounds w.a w.b w.c w.a_pos w.b_pos w.c_pos
    w.a_lt w.b_lt w.c_lt
  have h₂ := triangle_cos_ratio_bounds w.a w.c w.b w.a_pos w.c_pos w.b_pos
    (by linarith [w.a_lt]) w.c_lt w.b_lt
  exact ⟨h₁.1, h₁.2, by simpa [add_comm, add_left_comm, add_assoc] using h₂.1,
    by simpa [add_comm, add_left_comm, add_assoc] using h₂.2⟩

/-- Both liquid root angles are strictly between zero and `π` (§5.1 [`sec:fat-determinant`]). -/
theorem liquidRootAngles_mem_Ioo (w : LiquidHoneycombWeights) :
    liquidRootAngle₁ w ∈ Set.Ioo 0 Real.pi ∧
      liquidRootAngle₂ w ∈ Set.Ioo 0 Real.pi := by
  have h := liquidRootAngle_ratios w
  constructor
  · constructor
    · exact Real.arccos_pos.mpr h.2.1
    · exact Real.arccos_lt_pi.mpr h.1
  · constructor
    · exact Real.arccos_pos.mpr h.2.2.2
    · exact Real.arccos_lt_pi.mpr h.2.2.1

/-- The cosine and sine of the first liquid root angle (§5.1 [`sec:fat-determinant`]). -/
theorem liquidRootAngle₁_cos_sin (w : LiquidHoneycombWeights) :
    Real.cos (liquidRootAngle₁ w) =
        (w.c ^ 2 - w.a ^ 2 - w.b ^ 2) / (2 * w.a * w.b) ∧
      Real.sin (liquidRootAngle₁ w) > 0 := by
  have h := liquidRootAngle_ratios w
  constructor
  · exact Real.cos_arccos (le_of_lt h.1) (le_of_lt h.2.1)
  · change Real.sin (Real.arccos
      ((w.c ^ 2 - w.a ^ 2 - w.b ^ 2) / (2 * w.a * w.b))) > 0
    rw [Real.sin_arccos]
    apply Real.sqrt_pos.2
    nlinarith [h.1, h.2.1]

/-- The cosine and sine of the second liquid root angle (§5.1 [`sec:fat-determinant`]). -/
theorem liquidRootAngle₂_cos_sin (w : LiquidHoneycombWeights) :
    Real.cos (liquidRootAngle₂ w) =
        (w.b ^ 2 - w.a ^ 2 - w.c ^ 2) / (2 * w.a * w.c) ∧
      Real.sin (liquidRootAngle₂ w) > 0 := by
  have h := liquidRootAngle_ratios w
  constructor
  · exact Real.cos_arccos (le_of_lt h.2.2.1) (le_of_lt h.2.2.2)
  · change Real.sin (Real.arccos
      ((w.b ^ 2 - w.a ^ 2 - w.c ^ 2) / (2 * w.a * w.c))) > 0
    rw [Real.sin_arccos]
    apply Real.sqrt_pos.2
    nlinarith [h.2.2.1, h.2.2.2]

/-- The two root angles close the triangle with side lengths `a,b,c`
(§5.1 [`sec:fat-determinant`]). -/
theorem liquidRootAngles_triangleRelations (w : LiquidHoneycombWeights) :
    w.a + w.b * Real.cos (liquidRootAngle₁ w) +
        w.c * Real.cos (liquidRootAngle₂ w) = 0 ∧
      w.b * Real.sin (liquidRootAngle₁ w) =
        w.c * Real.sin (liquidRootAngle₂ w) := by
  obtain ⟨hcos₁, hsin₁⟩ := liquidRootAngle₁_cos_sin w
  obtain ⟨hcos₂, hsin₂⟩ := liquidRootAngle₂_cos_sin w
  have hden₁ : (2 : ℝ) * w.a * w.b ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt w.a_pos)) (ne_of_gt w.b_pos)
  have hden₂ : (2 : ℝ) * w.a * w.c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt w.a_pos)) (ne_of_gt w.c_pos)
  constructor
  · rw [hcos₁, hcos₂]
    field_simp [hden₁, hden₂] <;>
      simp [ne_of_gt w.a_pos, ne_of_gt w.b_pos, ne_of_gt w.c_pos] <;> ring
  · let x := (w.c ^ 2 - w.a ^ 2 - w.b ^ 2) / (2 * w.a * w.b)
    let y := (w.b ^ 2 - w.a ^ 2 - w.c ^ 2) / (2 * w.a * w.c)
    have hx : 0 < 1 - x ^ 2 := by
      have h := liquidRootAngle_ratios w
      dsimp [x]
      nlinarith [h.1, h.2.1]
    have hy : 0 < 1 - y ^ 2 := by
      have h := liquidRootAngle_ratios w
      dsimp [y]
      nlinarith [h.2.2.1, h.2.2.2]
    have hs₁ : Real.sin (liquidRootAngle₁ w) = Real.sqrt (1 - x ^ 2) := by
      change Real.sin (Real.arccos
        ((w.c ^ 2 - w.a ^ 2 - w.b ^ 2) / (2 * w.a * w.b))) = _
      rw [Real.sin_arccos]
    have hs₂ : Real.sin (liquidRootAngle₂ w) = Real.sqrt (1 - y ^ 2) := by
      change Real.sin (Real.arccos
        ((w.b ^ 2 - w.a ^ 2 - w.c ^ 2) / (2 * w.a * w.c))) = _
      rw [Real.sin_arccos]
    have hrad : w.b ^ 2 * (1 - x ^ 2) = w.c ^ 2 * (1 - y ^ 2) := by
      dsimp [x, y]
      field_simp [ne_of_gt w.a_pos, ne_of_gt w.b_pos, ne_of_gt w.c_pos]
      <;> ring_nf
    have hsq : (w.b * Real.sqrt (1 - x ^ 2)) ^ 2 =
        (w.c * Real.sqrt (1 - y ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hx), Real.sq_sqrt (le_of_lt hy)]
      exact hrad
    rw [hs₁, hs₂]
    have hleft : 0 ≤ w.b * Real.sqrt (1 - x ^ 2) :=
      mul_nonneg w.b_pos.le (Real.sqrt_nonneg _)
    have hright : 0 ≤ w.c * Real.sqrt (1 - y ^ 2) :=
      mul_nonneg w.c_pos.le (Real.sqrt_nonneg _)
    nlinarith

/-- Exponentials at real momenta expand into their sine and cosine coordinates. -/
private theorem complexExp_imaginary (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) =
      (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
  rw [show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring,
    Complex.exp_ofReal_mul_I]

/-- Real and imaginary parts of the liquid Kasteleyn symbol. -/
private theorem kasteleynSymbol_re_im (w : LiquidHoneycombWeights) (k : ℝ × ℝ) :
    (kasteleynSymbol w k).re =
        w.a + w.b * Real.cos k.1 + w.c * Real.cos k.2 ∧
      (kasteleynSymbol w k).im =
        w.b * Real.sin k.1 + w.c * Real.sin k.2 := by
  simp [kasteleynSymbol, complexExp_imaginary, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_im]

private noncomputable def complexExpReal (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (x : ℂ))

private theorem complexExpReal_hasDerivAt (x : ℝ) :
    HasDerivAt complexExpReal (Complex.I * complexExpReal x) x := by
  have hinner : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I x := by
    simpa [mul_comm] using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).const_mul Complex.I
  convert (Complex.hasDerivAt_exp (Complex.I * (x : ℂ))).comp x hinner using 1
  · funext t
    rfl
  · simp [complexExpReal, mul_comm]

/-- The real Jacobian of the complex honeycomb symbol at momentum `p`. -/
private noncomputable def kasteleynDifferential (w : LiquidHoneycombWeights)
    (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight
      ((w.b : ℂ) * Complex.I * complexExpReal p.1)) +
    ((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight
      ((w.c : ℂ) * Complex.I * complexExpReal p.2))

/-- The determinant of the real Jacobian matrix, with rows `Re μ, Im μ` and columns
`k₁,k₂`, at momentum `p` (§5.1 [`sec:fat-determinant`]). -/
noncomputable def kasteleynJacobianDeterminant (w : LiquidHoneycombWeights)
    (p : ℝ × ℝ) : ℝ :=
  (-w.b * Real.sin p.1) * (w.c * Real.cos p.2) -
    (-w.c * Real.sin p.2) * (w.b * Real.cos p.1)

/-- The explicit Jacobian determinant is `bc sin(k₂-k₁)` (§5.1 [`sec:fat-determinant`]). -/
theorem kasteleynJacobianDeterminant_eq (w : LiquidHoneycombWeights)
    (p : ℝ × ℝ) :
    kasteleynJacobianDeterminant w p =
      w.b * w.c * Real.sin (p.2 - p.1) := by
  rw [kasteleynJacobianDeterminant, Real.sin_sub]
  ring

private theorem kasteleynSymbol_hasFDerivAt (w : LiquidHoneycombWeights)
    (p : ℝ × ℝ) : HasFDerivAt (kasteleynSymbol w)
      (kasteleynDifferential w p) p := by
  have h1 : HasDerivAt (fun x : ℝ => (w.b : ℂ) * complexExpReal x)
      ((w.b : ℂ) * Complex.I * complexExpReal p.1) p.1 := by
    convert (complexExpReal_hasDerivAt p.1).const_mul (w.b : ℂ) using 1 <;> ring_nf
  have h2 : HasDerivAt (fun x : ℝ => (w.c : ℂ) * complexExpReal x)
      ((w.c : ℂ) * Complex.I * complexExpReal p.2) p.2 := by
    convert (complexExpReal_hasDerivAt p.2).const_mul (w.c : ℂ) using 1 <;> ring_nf
  have h1' : HasFDerivAt (fun k : ℝ × ℝ => (w.b : ℂ) * complexExpReal k.1)
      (((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight
        ((w.b : ℂ) * Complex.I * complexExpReal p.1))) p := by
    convert h1.hasFDerivAt.comp p hasFDerivAt_fst using 1 <;>
      ext <;> simp [ContinuousLinearMap.smulRight_apply, mul_assoc]
  have h2' : HasFDerivAt (fun k : ℝ × ℝ => (w.c : ℂ) * complexExpReal k.2)
      (((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight
        ((w.c : ℂ) * Complex.I * complexExpReal p.2))) p := by
    convert h2.hasFDerivAt.comp p hasFDerivAt_snd using 1 <;>
      ext <;> simp [ContinuousLinearMap.smulRight_apply, mul_assoc]
  have hconst : HasFDerivAt (fun _ : ℝ × ℝ => (w.a : ℂ))
      (0 : (ℝ × ℝ) →L[ℝ] ℂ) p := by
    simpa using hasFDerivAt_const (w.a : ℂ) p
  convert hconst.add (h1'.add h2') using 1
  · funext k
    simp only [kasteleynSymbol, complexExpReal, Pi.add_apply]
    abel_nf
  · simp [kasteleynDifferential]

private theorem kasteleynDifferential_re (w : LiquidHoneycombWeights)
    (p q : ℝ × ℝ) :
    (kasteleynDifferential w p q).re =
      -w.b * Real.sin p.1 * q.1 - w.c * Real.sin p.2 * q.2 := by
  simp [kasteleynDifferential, complexExpReal, complexExp_imaginary,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sin_ofReal_re,
    Complex.cos_ofReal_re]
  ring_nf

private theorem kasteleynDifferential_im (w : LiquidHoneycombWeights)
    (p q : ℝ × ℝ) :
    (kasteleynDifferential w p q).im =
      w.b * Real.cos p.1 * q.1 + w.c * Real.cos p.2 * q.2 := by
  simp [kasteleynDifferential, complexExpReal, complexExp_imaginary,
    Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sin_ofReal_re,
    Complex.cos_ofReal_re]
  ring_nf

/-- The two conjugate points are zeros of `μ` (§5.1 [`sec:fat-determinant`]). -/
theorem kasteleynSymbol_liquidRootPlus_zero (w : LiquidHoneycombWeights) :
    kasteleynSymbol w (liquidRootPlus w) = 0 := by
  obtain ⟨hreal, himag⟩ := liquidRootAngles_triangleRelations w
  have hre := (kasteleynSymbol_re_im w (liquidRootPlus w)).1
  have him := (kasteleynSymbol_re_im w (liquidRootPlus w)).2
  apply Complex.ext
  · rw [hre]
    simpa [liquidRootPlus, Real.cos_neg] using hreal
  · rw [him]
    simp [liquidRootPlus, Real.sin_neg]
    nlinarith [himag]

/-- The second simple liquid zero is the momentum reflection of the first
(§5.1 [`sec:fat-determinant`]). -/
theorem kasteleynSymbol_liquidRootMinus_zero (w : LiquidHoneycombWeights) :
    kasteleynSymbol w (liquidRootMinus w) = 0 := by
  obtain ⟨hreal, himag⟩ := liquidRootAngles_triangleRelations w
  have hre := (kasteleynSymbol_re_im w (liquidRootMinus w)).1
  have him := (kasteleynSymbol_re_im w (liquidRootMinus w)).2
  apply Complex.ext
  · rw [hre]
    simpa [liquidRootMinus, Real.cos_neg] using hreal
  · rw [him]
    simp [liquidRootMinus, Real.sin_neg]
    nlinarith [himag]

/-- The two strict triangle angles do not sum to `π`; this is the nondegeneracy behind the
Jacobian determinant `bc sin(k₂-k₁)` (§5.1 [`sec:fat-determinant`]). -/
theorem liquidRootAngles_sum_ne_pi (w : LiquidHoneycombWeights) :
    liquidRootAngle₁ w + liquidRootAngle₂ w ≠ Real.pi := by
  obtain ⟨hreal, himag⟩ := liquidRootAngles_triangleRelations w
  have hθ := liquidRootAngles_mem_Ioo w
  intro hsum
  have hθ₂ : liquidRootAngle₂ w = Real.pi - liquidRootAngle₁ w := by linarith
  have hsin : Real.sin (liquidRootAngle₂ w) = Real.sin (liquidRootAngle₁ w) := by
    rw [hθ₂, Real.sin_pi_sub]
  have hcos : Real.cos (liquidRootAngle₂ w) = -Real.cos (liquidRootAngle₁ w) := by
    rw [hθ₂, Real.cos_pi_sub]
  have hbc : w.b = w.c := by
    have hsinpos : 0 < Real.sin (liquidRootAngle₁ w) := Real.sin_pos_of_mem_Ioo hθ.1
    rw [hsin] at himag
    exact (mul_right_cancel₀ (ne_of_gt hsinpos)) himag
  rw [hcos, hbc] at hreal
  nlinarith [w.a_pos]

/-- The angle difference at either liquid root has nonzero sine, equivalently the real
Jacobian of `μ` is nonsingular (§5.1 [`sec:fat-determinant`]). -/
theorem liquidRootAngles_sum_sin_ne_zero (w : LiquidHoneycombWeights) :
    Real.sin (liquidRootAngle₁ w + liquidRootAngle₂ w) ≠ 0 := by
  intro hsin
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  have hθ := liquidRootAngles_mem_Ioo w
  have hsum_pos : 0 < liquidRootAngle₁ w + liquidRootAngle₂ w := by
    linarith [hθ.1.1, hθ.2.1]
  have hsum_lt : liquidRootAngle₁ w + liquidRootAngle₂ w < 2 * Real.pi := by
    linarith [hθ.1.2, hθ.2.2]
  have hn_pos : 0 < (n : ℝ) := by nlinarith [Real.pi_pos, hn]
  have hn_lt : (n : ℝ) < 2 := by nlinarith [Real.pi_pos, hn]
  have hn_int : n = 1 := by
    have hn0 : 0 < n := by exact_mod_cast hn_pos
    have hn2 : n < 2 := by exact_mod_cast hn_lt
    omega
  have hn_real : (n : ℝ) = 1 := by exact_mod_cast hn_int
  apply liquidRootAngles_sum_ne_pi w
  nlinarith [hn, hn_real]

/-- The real Jacobian of the symbol is invertible at either of its two liquid zeros
(§5.1 [`sec:fat-determinant`]). -/
private theorem kasteleynDifferential_liquidRoot_injective (w : LiquidHoneycombWeights)
    (p : ℝ × ℝ) (hp : p = liquidRootPlus w ∨ p = liquidRootMinus w) :
    Function.Injective (kasteleynDifferential w p) := by
  have hdet : Real.sin (p.1 - p.2) ≠ 0 := by
    rcases hp with hplus | hminus
    · simpa [hplus, liquidRootPlus] using liquidRootAngles_sum_sin_ne_zero w
    · rw [hminus, liquidRootMinus]
      have harg : -liquidRootAngle₁ w - liquidRootAngle₂ w =
          -(liquidRootAngle₁ w + liquidRootAngle₂ w) := by ring
      rw [harg, Real.sin_neg]
      exact neg_ne_zero.mpr (liquidRootAngles_sum_sin_ne_zero w)
  have hsin2 : Real.sin p.2 ≠ 0 := by
    rcases hp with hplus | hminus
    · simpa [hplus, liquidRootPlus, Real.sin_neg] using
        neg_ne_zero.mpr (ne_of_gt (Real.sin_pos_of_mem_Ioo
          (liquidRootAngles_mem_Ioo w).2))
    · simpa [hminus, liquidRootMinus] using
        ne_of_gt (Real.sin_pos_of_mem_Ioo (liquidRootAngles_mem_Ioo w).2)
  intro x y hxy
  have hreal : -w.b * Real.sin p.1 * (x.1 - y.1) -
        w.c * Real.sin p.2 * (x.2 - y.2) = 0 := by
    have h := congrArg Complex.re hxy
    rw [kasteleynDifferential_re, kasteleynDifferential_re] at h
    nlinarith [h]
  have himag : w.b * Real.cos p.1 * (x.1 - y.1) +
        w.c * Real.cos p.2 * (x.2 - y.2) = 0 := by
    have h := congrArg Complex.im hxy
    rw [kasteleynDifferential_im, kasteleynDifferential_im] at h
    nlinarith [h]
  have hdet_eq : w.b * Real.sin (p.1 - p.2) * (x.1 - y.1) = 0 := by
    rw [Real.sin_sub]
    linear_combination -Real.cos p.2 * hreal - Real.sin p.2 * himag
  have hcoef : w.b * Real.sin (p.1 - p.2) ≠ 0 :=
    mul_ne_zero (ne_of_gt w.b_pos) hdet
  have hx : x.1 - y.1 = 0 := by
    rcases mul_eq_zero.mp hdet_eq with hzero | hzero
    · exact False.elim (hcoef hzero)
    · exact hzero
  have hreal' : -w.c * Real.sin p.2 * (x.2 - y.2) = 0 := by
    simpa [hx] using hreal
  have hcoef₂ : -w.c * Real.sin p.2 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (ne_of_gt w.c_pos)) hsin2
  have hy : x.2 - y.2 = 0 := (mul_eq_zero.mp hreal').resolve_left hcoef₂
  exact Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy)

/-- The Jacobian determinant is the source formula and is nonzero at either liquid root
(§5.1 [`sec:fat-determinant`]). -/
theorem kasteleynJacobianDeterminant_nonzero_at_root (w : LiquidHoneycombWeights)
    (p : ℝ × ℝ) (hp : p = liquidRootPlus w ∨ p = liquidRootMinus w) :
    kasteleynJacobianDeterminant w p =
        w.b * w.c * Real.sin (p.2 - p.1) ∧
      kasteleynJacobianDeterminant w p ≠ 0 := by
  have hsin : Real.sin (p.2 - p.1) ≠ 0 := by
    rcases hp with hplus | hminus
    · rw [hplus, liquidRootPlus]
      have harg : -liquidRootAngle₂ w - liquidRootAngle₁ w =
          -(liquidRootAngle₁ w + liquidRootAngle₂ w) := by ring
      rw [harg, Real.sin_neg]
      exact neg_ne_zero.mpr (liquidRootAngles_sum_sin_ne_zero w)
    · rw [hminus, liquidRootMinus]
      have harg : liquidRootAngle₂ w - -liquidRootAngle₁ w =
          liquidRootAngle₁ w + liquidRootAngle₂ w := by ring
      rw [harg]
      exact liquidRootAngles_sum_sin_ne_zero w
  constructor
  · exact kasteleynJacobianDeterminant_eq w p
  · rw [kasteleynJacobianDeterminant_eq]
    exact mul_ne_zero (mul_ne_zero (ne_of_gt w.b_pos) (ne_of_gt w.c_pos)) hsin

/-- A differentiable map with an injective derivative has nonlinear and linear lower bounds
in some neighborhood of its base point. This is the local estimate used at simple zeros in
§5.1 [`sec:fat-determinant`] and in the shell setup at §5.4.1 [`sec:infrared-scales`]. -/
theorem hasFDerivAt_local_linear_lower
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (f : E → F) (A : E →L[ℝ] F)
    (hf : HasFDerivAt f A 0) (hinj : Function.Injective A) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ x ∈ Metric.ball (0 : E) r,
      c * ‖x‖ ≤ ‖f x - f 0‖ ∧ c * ‖x‖ ≤ ‖A x‖ := by
  obtain ⟨K, hKpos, hK⟩ := A.toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.mpr hinj)
  let c : ℝ := (K : ℝ)⁻¹ / 2
  have hKreal_pos : 0 < (K : ℝ) := by exact_mod_cast hKpos
  have hc : 0 < c := by positivity
  have hrem := hf.isLittleO.bound hc
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff_ball.mp hrem
  refine ⟨r, c, hr, hc, ?_⟩
  intro x hx
  have hlin0 := hK x 0
  have hlin0ₑ : (‖x‖₊ : ENNReal) ≤ (K : ENNReal) * (‖A x‖₊ : ENNReal) := by
    simpa [edist_nndist] using hlin0
  have hlin0' : ‖x‖ ≤ (K : ℝ) * ‖A x‖ := by exact_mod_cast hlin0ₑ
  have hlin : (K : ℝ)⁻¹ * ‖x‖ ≤ ‖A x‖ := by
    have hdiv : ‖x‖ / (K : ℝ) ≤ ‖A x‖ :=
      (div_le_iff₀ hKreal_pos).2 (by simpa [mul_comm] using hlin0')
    calc
      (K : ℝ)⁻¹ * ‖x‖ = ‖x‖ / (K : ℝ) := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ ‖A x‖ := hdiv
  have hremx : ‖f x - f 0 - A x‖ ≤ c * ‖x‖ := by
    simpa using hnear x hx
  have htri : ‖A x‖ ≤ ‖f x - f 0‖ + ‖f x - f 0 - A x‖ := by
    calc
      ‖A x‖ = ‖(f x - f 0) - (f x - f 0 - A x)‖ := by congr 1 <;> abel
      _ ≤ ‖f x - f 0‖ + ‖f x - f 0 - A x‖ := norm_sub_le _ _
  have hc_eq : 2 * c = (K : ℝ)⁻¹ := by dsimp [c]; ring
  rw [← hc_eq] at hlin
  have hnonlinear : c * ‖x‖ ≤ ‖f x - f 0‖ := by nlinarith
  have hxnorm : 0 ≤ ‖x‖ := norm_nonneg _
  have hlinear : c * ‖x‖ ≤ ‖A x‖ := by nlinarith
  exact ⟨hnonlinear, hlinear⟩

/-- A simple liquid zero has a linear lower bound in a Euclidean neighborhood, with a
weight-dependent positive constant (§5.1 [`sec:fat-determinant`]). -/
theorem kasteleynSymbol_simple_zero_local_lower_bound (w : LiquidHoneycombWeights)
    (p : ℝ × ℝ) (hp : p = liquidRootPlus w ∨ p = liquidRootMinus w) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ q ∈ Metric.ball (0 : ℝ × ℝ) r,
      c * momentumNorm q ≤ ‖kasteleynSymbol w (p + q)‖ := by
  let f : (ℝ × ℝ) → ℂ := fun q => kasteleynSymbol w (p + q)
  let A := kasteleynDifferential w p
  have hderiv : HasFDerivAt f A (0 : ℝ × ℝ) := by
    exact (hasFDerivAt_comp_add_left p).2 (by
      simpa using kasteleynSymbol_hasFDerivAt w p)
  have hinj : Function.Injective A := kasteleynDifferential_liquidRoot_injective w p hp
  have hpzero : kasteleynSymbol w p = 0 := by
    rcases hp with hplus | hminus
    · rw [hplus]
      exact kasteleynSymbol_liquidRootPlus_zero w
    · rw [hminus]
      exact kasteleynSymbol_liquidRootMinus_zero w
  obtain ⟨r, c₀, hr, hc₀, hlocal⟩ := hasFDerivAt_local_linear_lower f A hderiv hinj
  let c : ℝ := c₀ / Real.sqrt 2
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨r, c, hr, hc, ?_⟩
  intro q hq
  have hdiv : momentumNorm q / Real.sqrt 2 ≤ ‖q‖ :=
    (div_le_iff₀ hsqrt).2 (by
      simpa [mul_comm] using momentumNorm_le_sqrt_two_mul_productNorm q)
  have heq : c * momentumNorm q = c₀ * (momentumNorm q / Real.sqrt 2) := by
    dsimp [c]
    ring
  have hc₀' : 0 ≤ c₀ := le_of_lt hc₀
  have hscale : c * momentumNorm q ≤ c₀ * ‖q‖ := by
    rw [heq]
    exact mul_le_mul_of_nonneg_left hdiv hc₀'
  have hzeroq : f 0 = 0 := by simpa [f] using hpzero
  exact hscale.trans (by simpa [f, hzeroq] using (hlocal q hq).1)

/-- The reciprocal symbol is locally integrable at each of the two simple zeros
(§5.1 [`sec:fat-determinant`]). -/
theorem kasteleynReciprocal_integrableOn_ball (w : LiquidHoneycombWeights)
    (p : ℝ × ℝ) (hp : p = liquidRootPlus w ∨ p = liquidRootMinus w) :
    ∃ r : ℝ, 0 < r ∧ IntegrableOn
      (fun q : ℝ × ℝ => (kasteleynSymbol w (p + q))⁻¹)
      (Metric.ball 0 r) (volume.prod volume) := by
  obtain ⟨r, c, hr, hc, hlower⟩ := kasteleynSymbol_simple_zero_local_lower_bound w p hp
  have hpzero : kasteleynSymbol w p = 0 := by
    rcases hp with hplus | hminus
    · rw [hplus]
      exact kasteleynSymbol_liquidRootPlus_zero w
    · rw [hminus]
      exact kasteleynSymbol_liquidRootMinus_zero w
  have hdecay : ∀ᵐ q ∂volume.restrict (Metric.ball (0 : ℝ × ℝ) r),
      ‖(kasteleynSymbol w (p + q))⁻¹‖ ≤ c⁻¹ * ‖q‖ ^ (-1 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with q hq
    by_cases hq0 : q = 0
    · subst q
      simp [hpzero]
    · have hqnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      have hprodLower : c * ‖q‖ ≤ c * momentumNorm q :=
        mul_le_mul_of_nonneg_left (momentumProductNorm_le q) hc.le
      have hμlower : c * ‖q‖ ≤ ‖kasteleynSymbol w (p + q)‖ :=
        hprodLower.trans (hlower q hq)
      have hμpos : 0 < ‖kasteleynSymbol w (p + q)‖ :=
        lt_of_lt_of_le (mul_pos hc hqnorm) hμlower
      have hprodpos : 0 < c * ‖q‖ := mul_pos hc hqnorm
      have hrecip : ‖kasteleynSymbol w (p + q)‖⁻¹ ≤ (c * ‖q‖)⁻¹ :=
        (inv_le_inv₀ hμpos hprodpos).2 hμlower
      simpa [norm_inv, mul_inv, Real.rpow_neg_one, mul_comm] using hrecip
  have hmeas : AEStronglyMeasurable
      (fun q : ℝ × ℝ => (kasteleynSymbol w (p + q))⁻¹) volume := by
    have hcont : Continuous fun q : ℝ × ℝ => kasteleynSymbol w (p + q) := by
      fun_prop [kasteleynSymbol]
    exact hcont.measurable.inv.aestronglyMeasurable
  have hdim : 1 ≤ Module.finrank ℝ (ℝ × ℝ) := by norm_num
  refine ⟨r, hr, ?_⟩
  exact integrableOn_ball_of_norm_le_rpow hdim (by norm_num) hdecay hmeas

/-- The reciprocal symbol is integrable on a ball centered at either liquid root, with respect
to the product momentum measure used in the Fourier integral (§5.1 [`sec:fat-determinant`]). -/
private theorem kasteleynReciprocal_integrableOn_rootBall (w : LiquidHoneycombWeights)
    (p : ℝ × ℝ) (hp : p = liquidRootPlus w ∨ p = liquidRootMinus w) :
    ∃ r : ℝ, 0 < r ∧ IntegrableOn
      (fun k : ℝ × ℝ => (kasteleynSymbol w k)⁻¹)
      (Metric.ball p r) (volume.prod volume) := by
  obtain ⟨r, hr, hlocal⟩ := kasteleynReciprocal_integrableOn_ball w p hp
  let T : ℝ × ℝ → ℝ × ℝ := fun q => p + q
  have hpres : MeasurePreserving T (volume.prod volume) (volume.prod volume) := by
    simpa [T] using measurePreserving_add_left (volume.prod volume) p
  have hemb : MeasurableEmbedding T := (Homeomorph.addLeft p).measurableEmbedding
  have himage : T '' Metric.ball (0 : ℝ × ℝ) r = Metric.ball p r := by
    ext k
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa [T, dist_eq_norm] using hq
    · intro hk
      refine ⟨k - p, ?_, ?_⟩
      · simpa [dist_eq_norm] using hk
      · simp [T]
  refine ⟨r, hr, ?_⟩
  rw [← himage]
  apply (hpres.integrableOn_image hemb).mpr
  simpa [T, Function.comp_def] using hlocal

/-- In the momentum square the liquid symbol has exactly the two triangle roots
(§5.1 [`sec:fat-determinant`]). -/
theorem kasteleynSymbol_zero_iff_liquidRoots (w : LiquidHoneycombWeights)
    (k : ℝ × ℝ) (hk : k ∈ momentumSquare) :
    kasteleynSymbol w k = 0 ↔
      k = liquidRootPlus w ∨ k = liquidRootMinus w := by
  constructor
  · intro hzero
    have hcoords := kasteleynSymbol_re_im w k
    have hreal : w.a + w.b * Real.cos k.1 + w.c * Real.cos k.2 = 0 := by
      rw [← hcoords.1, hzero]
      rfl
    have himag : w.b * Real.sin k.1 + w.c * Real.sin k.2 = 0 := by
      rw [← hcoords.2, hzero]
      rfl
    have hden₁ : (2 : ℝ) * w.a * w.b ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt w.a_pos)) (ne_of_gt w.b_pos)
    have hden₂ : (2 : ℝ) * w.a * w.c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt w.a_pos)) (ne_of_gt w.c_pos)
    have hcos₁ : Real.cos k.1 =
        (w.c ^ 2 - w.a ^ 2 - w.b ^ 2) / (2 * w.a * w.b) := by
      have hreal' : w.a + w.b * Real.cos k.1 = -w.c * Real.cos k.2 := by linarith
      have himag' : w.b * Real.sin k.1 = -w.c * Real.sin k.2 := by linarith
      have hnorm : (w.a + w.b * Real.cos k.1) ^ 2 +
          (w.b * Real.sin k.1) ^ 2 = w.c ^ 2 := by
        rw [hreal', himag']
        nlinarith [Real.sin_sq_add_cos_sq k.2]
      have hlin : 2 * w.a * w.b * Real.cos k.1 =
          w.c ^ 2 - w.a ^ 2 - w.b ^ 2 := by
        nlinarith [hnorm, Real.sin_sq_add_cos_sq k.1]
      rw [eq_div_iff hden₁]
      nlinarith [hlin]
    have hcos₂ : Real.cos k.2 =
        (w.b ^ 2 - w.a ^ 2 - w.c ^ 2) / (2 * w.a * w.c) := by
      have hreal' : w.a + w.c * Real.cos k.2 = -w.b * Real.cos k.1 := by linarith
      have himag' : w.c * Real.sin k.2 = -w.b * Real.sin k.1 := by linarith
      have hnorm : (w.a + w.c * Real.cos k.2) ^ 2 +
          (w.c * Real.sin k.2) ^ 2 = w.b ^ 2 := by
        rw [hreal', himag']
        nlinarith [Real.sin_sq_add_cos_sq k.1]
      have hlin : 2 * w.a * w.c * Real.cos k.2 =
          w.b ^ 2 - w.a ^ 2 - w.c ^ 2 := by
        nlinarith [hnorm, Real.sin_sq_add_cos_sq k.2]
      rw [eq_div_iff hden₂]
      nlinarith [hlin]
    have hk₁ : k.1 ∈ Set.Icc (-Real.pi) Real.pi := hk.1
    have hk₂ : k.2 ∈ Set.Icc (-Real.pi) Real.pi := hk.2
    have habs₁ : |k.1| ≤ Real.pi :=
      abs_le.mpr ⟨by linarith [hk₁.1], hk₁.2⟩
    have habs₂ : |k.2| ≤ Real.pi :=
      abs_le.mpr ⟨by linarith [hk₂.1], hk₂.2⟩
    have hangle₁ : liquidRootAngle₁ w = |k.1| := by
      change Real.arccos
        ((w.c ^ 2 - w.a ^ 2 - w.b ^ 2) / (2 * w.a * w.b)) = |k.1|
      calc
        _ = Real.arccos (Real.cos |k.1|) := by rw [← hcos₁, ← Real.cos_abs]
        _ = |k.1| := Real.arccos_cos (abs_nonneg _) habs₁
    have hangle₂ : liquidRootAngle₂ w = |k.2| := by
      change Real.arccos
        ((w.b ^ 2 - w.a ^ 2 - w.c ^ 2) / (2 * w.a * w.c)) = |k.2|
      calc
        _ = Real.arccos (Real.cos |k.2|) := by rw [← hcos₂, ← Real.cos_abs]
        _ = |k.2| := Real.arccos_cos (abs_nonneg _) habs₂
    have hcases₁ : k.1 = liquidRootAngle₁ w ∨ k.1 = -liquidRootAngle₁ w := by
      have h := eq_or_eq_neg_of_abs_eq hangle₁.symm
      simpa [eq_comm] using h
    have hcases₂ : k.2 = liquidRootAngle₂ w ∨ k.2 = -liquidRootAngle₂ w := by
      have h := eq_or_eq_neg_of_abs_eq hangle₂.symm
      simpa [eq_comm] using h
    obtain ⟨_, hsin₁⟩ := liquidRootAngle₁_cos_sin w
    obtain ⟨_, hsin₂⟩ := liquidRootAngle₂_cos_sin w
    rcases hcases₁ with h₁ | h₁
    · rcases hcases₂ with h₂ | h₂
      · rw [h₁, h₂] at himag
        have hb := w.b_pos
        have hc := w.c_pos
        nlinarith
      · left
        ext <;> simp [liquidRootPlus, h₁, h₂]
    · rcases hcases₂ with h₂ | h₂
      · right
        ext <;> simp [liquidRootMinus, h₁, h₂]
      · rw [h₁, h₂] at himag
        rw [Real.sin_neg, Real.sin_neg] at himag
        have hb := w.b_pos
        have hc := w.c_pos
        nlinarith
  · rintro (rfl | rfl)
    · exact kasteleynSymbol_liquidRootPlus_zero w
    · exact kasteleynSymbol_liquidRootMinus_zero w

/-- The reciprocal of the liquid Kasteleyn symbol is integrable over the whole momentum square.
The proof uses the local `|μ| ≥ c|q|` bounds at both simple roots and continuity on their compact
zero-free complement (§5.1 [`sec:fat-determinant`]). -/
theorem kasteleynReciprocal_integrableOn_momentumSquare (w : LiquidHoneycombWeights) :
    IntegrableOn (fun k : ℝ × ℝ => (kasteleynSymbol w k)⁻¹)
      momentumSquare (volume.prod volume) := by
  obtain ⟨rPlus, hrPlus, hrootPlus⟩ :=
    kasteleynReciprocal_integrableOn_rootBall w (liquidRootPlus w) (Or.inl rfl)
  obtain ⟨rMinus, hrMinus, hrootMinus⟩ :=
    kasteleynReciprocal_integrableOn_rootBall w (liquidRootMinus w) (Or.inr rfl)
  let UPlus : Set (ℝ × ℝ) := Metric.ball (liquidRootPlus w) rPlus
  let UMinus : Set (ℝ × ℝ) := Metric.ball (liquidRootMinus w) rMinus
  let C : Set (ℝ × ℝ) := momentumSquare \ (UPlus ∪ UMinus)
  have hsquare : IsCompact momentumSquare := isCompact_Icc.prod isCompact_Icc
  have hUOpen : IsOpen (UPlus ∪ UMinus) := by
    have hplus : IsOpen UPlus := by dsimp [UPlus]; exact Metric.isOpen_ball
    have hminus : IsOpen UMinus := by dsimp [UMinus]; exact Metric.isOpen_ball
    exact hplus.union hminus
  have hclosed : IsClosed C := by
    change IsClosed (momentumSquare \ (UPlus ∪ UMinus))
    rw [Set.sdiff_eq]
    exact hsquare.isClosed.inter (isClosed_compl_iff.mpr hUOpen)
  have hcompact : IsCompact C :=
    hsquare.of_isClosed_subset hclosed (by intro k hk; exact hk.1)
  have hzeroFree : ∀ k ∈ C, kasteleynSymbol w k ≠ 0 := by
    intro k hk hμ
    have hroots := (kasteleynSymbol_zero_iff_liquidRoots w k hk.1).mp hμ
    rcases hroots with hroot | hroot
    · subst k
      exact hk.2 (Or.inl (Metric.mem_ball_self hrPlus))
    · subst k
      exact hk.2 (Or.inr (Metric.mem_ball_self hrMinus))
  have hsymbol_cont : Continuous (kasteleynSymbol w) := by
    fun_prop [kasteleynSymbol]
  have hinv_cont : ContinuousOn (fun k : ℝ × ℝ => (kasteleynSymbol w k)⁻¹) C :=
    hsymbol_cont.continuousOn.inv₀ hzeroFree
  have hC : IntegrableOn (fun k : ℝ × ℝ => (kasteleynSymbol w k)⁻¹)
      C (volume.prod volume) := hinv_cont.integrableOn_compact hcompact
  have hUPlus : IntegrableOn (fun k : ℝ × ℝ => (kasteleynSymbol w k)⁻¹)
      UPlus (volume.prod volume) := by simpa [UPlus] using hrootPlus
  have hUMinus : IntegrableOn (fun k : ℝ × ℝ => (kasteleynSymbol w k)⁻¹)
      UMinus (volume.prod volume) := by simpa [UMinus] using hrootMinus
  have hcover : momentumSquare ⊆ UPlus ∪ UMinus ∪ C := by
    intro k hk
    by_cases hplus : k ∈ UPlus
    · exact Or.inl (Or.inl hplus)
    · by_cases hminus : k ∈ UMinus
      · exact Or.inl (Or.inr hminus)
      · right
        refine ⟨hk, ?_⟩
        rintro (h | h)
        · exact hplus h
        · exact hminus h
  have hunion : IntegrableOn (fun k : ℝ × ℝ => (kasteleynSymbol w k)⁻¹)
      (UPlus ∪ UMinus ∪ C) (volume.prod volume) := by
    exact (integrableOn_union.mpr ⟨(integrableOn_union.mpr ⟨hUPlus, hUMinus⟩), hC⟩)
  exact hunion.mono_set hcover

/-- The complete simple-zero integrability conclusion for the fat-pattern determinant symbol
(§5.1 [`sec:fat-determinant`]). The reciprocal at a zero uses Lean's totalized inverse; changing its value at
the two points does not change the integral. -/
theorem fatPattern_simpleZero_integrability (w : LiquidHoneycombWeights) :
    (∀ k : ℝ × ℝ, k ∈ momentumSquare →
      (kasteleynSymbol w k = 0 ↔
        k = liquidRootPlus w ∨ k = liquidRootMinus w)) ∧
    liquidRootMinus w = -liquidRootPlus w ∧
    (∀ p : ℝ × ℝ, p = liquidRootPlus w ∨ p = liquidRootMinus w →
      kasteleynJacobianDeterminant w p =
          w.b * w.c * Real.sin (p.2 - p.1) ∧
        kasteleynJacobianDeterminant w p ≠ 0) ∧
    (∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ∀ p : ℝ × ℝ, p = liquidRootPlus w ∨ p = liquidRootMinus w →
        ∀ q : ℝ × ℝ, momentumNorm q < r →
          c * momentumNorm q ≤ ‖kasteleynSymbol w (p + q)‖) ∧
    IntegrableOn (fun k : ℝ × ℝ => (‖kasteleynSymbol w k‖)⁻¹)
      momentumSquare (volume.prod volume) := by
  have hroots := kasteleynSymbol_zero_iff_liquidRoots w
  have hjac : ∀ p : ℝ × ℝ, p = liquidRootPlus w ∨ p = liquidRootMinus w →
      kasteleynJacobianDeterminant w p =
          w.b * w.c * Real.sin (p.2 - p.1) ∧
        kasteleynJacobianDeterminant w p ≠ 0 :=
    kasteleynJacobianDeterminant_nonzero_at_root w
  obtain ⟨rPlus, cPlus, hrPlus, hcPlus, hPlus⟩ :=
    kasteleynSymbol_simple_zero_local_lower_bound w (liquidRootPlus w) (Or.inl rfl)
  obtain ⟨rMinus, cMinus, hrMinus, hcMinus, hMinus⟩ :=
    kasteleynSymbol_simple_zero_local_lower_bound w (liquidRootMinus w) (Or.inr rfl)
  let r : ℝ := min rPlus rMinus
  let c : ℝ := min cPlus cMinus
  have hr : 0 < r := by dsimp [r]; exact lt_min hrPlus hrMinus
  have hc : 0 < c := by dsimp [c]; exact lt_min hcPlus hcMinus
  have hlocal : ∀ p : ℝ × ℝ, p = liquidRootPlus w ∨ p = liquidRootMinus w →
      ∀ q : ℝ × ℝ, momentumNorm q < r →
        c * momentumNorm q ≤ ‖kasteleynSymbol w (p + q)‖ := by
    intro p hp q hq
    rcases hp with hp | hp
    · subst p
      have hqPlus : q ∈ Metric.ball (0 : ℝ × ℝ) rPlus :=
        by
          have hqEuclidean : momentumNorm q < rPlus :=
            hq.trans_le (min_le_left _ _)
          have hqProduct : ‖q‖ < rPlus :=
            (momentumProductNorm_le q).trans_lt hqEuclidean
          simpa [Metric.mem_ball, dist_eq_norm] using hqProduct
      have hcLE : c ≤ cPlus := by dsimp [c]; exact min_le_left _ _
      exact (mul_le_mul_of_nonneg_right hcLE (Real.sqrt_nonneg _)).trans
        (hPlus q hqPlus)
    · subst p
      have hqMinus : q ∈ Metric.ball (0 : ℝ × ℝ) rMinus :=
        by
          have hqEuclidean : momentumNorm q < rMinus :=
            hq.trans_le (min_le_right _ _)
          have hqProduct : ‖q‖ < rMinus :=
            (momentumProductNorm_le q).trans_lt hqEuclidean
          simpa [Metric.mem_ball, dist_eq_norm] using hqProduct
      have hcLE : c ≤ cMinus := by dsimp [c]; exact min_le_right _ _
      exact (mul_le_mul_of_nonneg_right hcLE (Real.sqrt_nonneg _)).trans
        (hMinus q hqMinus)
  have hinv := kasteleynReciprocal_integrableOn_momentumSquare w
  have hnorm := hinv.norm
  have heq : (fun k : ℝ × ℝ => ‖(kasteleynSymbol w k)⁻¹‖) =
      (fun k => (‖kasteleynSymbol w k‖)⁻¹) := by
    funext k
    rw [norm_inv]
  have hscalar : IntegrableOn
      (fun k : ℝ × ℝ => (‖kasteleynSymbol w k‖)⁻¹)
      momentumSquare (volume.prod volume) := by
    rw [← heq]
    exact hnorm
  refine ⟨?_, ?_, hjac, ⟨r, c, hr, hc, hlocal⟩, hscalar⟩
  · intro k hk
    exact hroots k hk
  · ext <;> simp [liquidRootMinus, liquidRootPlus]

private theorem abs_log_norm_le_norm_add_reciprocal (z : ℂ) :
    |Real.log ‖z‖| ≤ ‖z‖ + ‖z⁻¹‖ := by
  by_cases hz : z = 0
  · simp [hz]
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  by_cases hle : ‖z‖ ≤ 1
  · have hlog : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (le_of_lt hnorm) hle
    have hlogInv := Real.log_le_sub_one_of_pos (inv_pos.mpr hnorm)
    rw [Real.log_inv] at hlogInv
    rw [abs_of_nonpos hlog, norm_inv]
    nlinarith
  · have hge : 1 ≤ ‖z‖ := le_of_not_ge hle
    have hlog : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hge
    have hlogUpper := Real.log_le_sub_one_of_pos hnorm
    have hinvpos : 0 < ‖z‖⁻¹ := inv_pos.mpr hnorm
    rw [abs_of_nonneg hlog, norm_inv]
    nlinarith

/-- The logarithmic determinant is integrable over the momentum square. The estimate
`|log |μ|| ≤ |μ| + |μ|⁻¹`, together with the reciprocal integrability above, proves the source
claim at §5.1 [`sec:fat-determinant`]. -/
theorem kasteleynLogNorm_integrableOn_momentumSquare (w : LiquidHoneycombWeights) :
    IntegrableOn (fun k : ℝ × ℝ => Real.log ‖kasteleynSymbol w k‖)
      momentumSquare (volume.prod volume) := by
  have hsquare : IsCompact momentumSquare := isCompact_Icc.prod isCompact_Icc
  have hsymbol_cont : Continuous (kasteleynSymbol w) := by
    fun_prop [kasteleynSymbol]
  have hnorm : IntegrableOn (fun k : ℝ × ℝ => ‖kasteleynSymbol w k‖)
      momentumSquare (volume.prod volume) :=
    hsymbol_cont.norm.continuousOn.integrableOn_compact hsquare
  have hinv := kasteleynReciprocal_integrableOn_momentumSquare w
  have hbound : IntegrableOn
      (fun k : ℝ × ℝ => ‖kasteleynSymbol w k‖ + ‖(kasteleynSymbol w k)⁻¹‖)
      momentumSquare (volume.prod volume) := hnorm.add hinv.norm
  have hmeas : AEStronglyMeasurable
      (fun k : ℝ × ℝ => Real.log ‖kasteleynSymbol w k‖)
      ((volume.prod volume).restrict momentumSquare) := by
    exact (Real.measurable_log.comp (hsymbol_cont.norm.measurable)).aestronglyMeasurable
  apply hbound.mono' hmeas
  filter_upwards [ae_restrict_mem hsquare.measurableSet] with k hk
  exact abs_log_norm_le_norm_add_reciprocal (kasteleynSymbol w k)

/-- Fourier inversion on the momentum square with the normalized measure `dk/(2π)²`.
The positive phase `exp(i k·x)` is the inverse-transform convention shared with the shell
inverse transform at §5.4.1 [`sec:infrared-scales`]; the fat-determinant passage at §5.1 [`sec:fat-determinant`] names the
inverse transform but does not print its sign. -/
noncomputable def normalizedFourierInverse (m : ℝ × ℝ → ℂ) (x : ℤ × ℤ) : ℂ :=
  by
    classical
    exact (((2 * Real.pi) ^ 2) : ℝ)⁻¹ •
    ∫ k : ℝ × ℝ,
      (if k ∈ momentumSquare then
        m k * Complex.exp
          (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ)) else 0)
      ∂(volume.prod volume)

/-- The integrand defining the free Green kernel is Bochner integrable for every displacement.
This is the global well-definedness assertion following the simple-zero estimate at §5.1 [`sec:fat-determinant`]. -/
theorem freeGreenKernel_integrand_integrable (w : LiquidHoneycombWeights)
    (x : ℤ × ℤ) :
    Integrable (freeGreenKernelIntegrand w x) (volume.prod volume) := by
  classical
  change Integrable
    (fun k : ℝ × ℝ => if hk : k ∈ momentumSquare then
      (if hμ : kasteleynSymbol w k ≠ 0 then kasteleynReciprocal w k hμ else 0) *
        Complex.exp
          (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))
    else 0) (volume.prod volume)
  have hsquare : IsCompact momentumSquare := isCompact_Icc.prod isCompact_Icc
  have hsymbol_cont : Continuous (kasteleynSymbol w) := by
    fun_prop [kasteleynSymbol]
  have hphase_norm : ∀ k : ℝ × ℝ,
      ‖Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))‖ = 1 := by
    intro k
    simpa using Complex.norm_exp_I_mul_ofReal (k.1 * x.1 + k.2 * x.2)
  have hprod : IntegrableOn
      (fun k : ℝ × ℝ => (kasteleynSymbol w k)⁻¹ *
        Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ)))
      momentumSquare (volume.prod volume) := by
    have hinv := kasteleynReciprocal_integrableOn_momentumSquare w
    have hmeas : AEStronglyMeasurable
        (fun k : ℝ × ℝ => (kasteleynSymbol w k)⁻¹ *
          Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ)))
        ((volume.prod volume).restrict momentumSquare) := by
      have hm : Measurable (fun k : ℝ × ℝ => (kasteleynSymbol w k)⁻¹ *
          Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))) := by
        fun_prop [kasteleynSymbol]
      exact hm.aestronglyMeasurable
    apply hinv.norm.mono' hmeas
    filter_upwards [ae_restrict_mem hsquare.measurableSet] with k hk
    rw [norm_mul, hphase_norm, mul_one]
  have hglobal : Integrable (Set.indicator momentumSquare
      (fun k : ℝ × ℝ => (kasteleynSymbol w k)⁻¹ *
        Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))))
      (volume.prod volume) :=
    (integrable_indicator_iff hsquare.measurableSet).2 hprod
  have heq : (fun k : ℝ × ℝ => if hk : k ∈ momentumSquare then
      (if hμ : kasteleynSymbol w k ≠ 0 then kasteleynReciprocal w k hμ else 0) *
        Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))
    else 0) = Set.indicator momentumSquare
      (fun k : ℝ × ℝ => (kasteleynSymbol w k)⁻¹ *
        Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))) := by
    funext k
    by_cases hk : k ∈ momentumSquare <;> simp [hk, kasteleynReciprocal]
  rw [heq]
  exact hglobal

/-- The pressure integrand is Bochner integrable on the momentum square, hence its normalized
Bochner integral in `freeDimerPressure` is a genuine integral (§5.1 [`sec:fat-determinant`]). -/
theorem freeDimerPressure_integrand_integrable (w : LiquidHoneycombWeights) :
    Integrable (freeDimerPressureIntegrand w) (volume.prod volume) := by
  classical
  change Integrable
    (fun k : ℝ × ℝ => if hk : k ∈ momentumSquare then
      if hμ : kasteleynSymbol w k ≠ 0 then Real.log ‖kasteleynSymbol w k‖ else 0
    else 0) (volume.prod volume)
  have hsquare : IsCompact momentumSquare := isCompact_Icc.prod isCompact_Icc
  have hlog := kasteleynLogNorm_integrableOn_momentumSquare w
  have hglobal : Integrable (Set.indicator momentumSquare
      (fun k : ℝ × ℝ => Real.log ‖kasteleynSymbol w k‖)) (volume.prod volume) :=
    (integrable_indicator_iff hsquare.measurableSet).2 hlog
  have heq : (fun k : ℝ × ℝ => if hk : k ∈ momentumSquare then
      if hμ : kasteleynSymbol w k ≠ 0 then Real.log ‖kasteleynSymbol w k‖ else 0
    else 0) = Set.indicator momentumSquare
      (fun k : ℝ × ℝ => Real.log ‖kasteleynSymbol w k‖) := by
    funext k
    by_cases hk : k ∈ momentumSquare
    · by_cases hμ : kasteleynSymbol w k = 0
      · simp [hk, hμ]
      · simp [hk, hμ]
    · simp [hk]
  rw [heq]
  exact hglobal

/-- A finite set of disjoint honeycomb dimers. The carrier allows empty or disconnected
patterns, as required by the determinant convention at §5.1 [`sec:fat-determinant`]. -/
def IsDisjointDimerPattern (P : Finset (Lozenge.HexVertex × Lozenge.HexVertex)) : Prop :=
  (∀ e ∈ P, Lozenge.honeycomb.Adj e.1 e.2 ∧ e.1.2 = true ∧ e.2.2 = false) ∧
  ∀ e ∈ P, ∀ f ∈ P, e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

/-- The vertex support of a finite set of disjoint dimers, as in §5.1 [`sec:fat-determinant`]. -/
def dimerVertexSupport (P : Finset (Lozenge.HexVertex × Lozenge.HexVertex)) :
    Finset Lozenge.HexVertex := P.image Prod.fst ∪ P.image Prod.snd

/-- A disjoint dimer pattern covers exactly two vertices per dimer, the cardinal convention
`|𝒫|=|S|/2` in §5.1 [`sec:fat-determinant`]. -/
theorem dimerVertexSupport_card
    (P : Finset (Lozenge.HexVertex × Lozenge.HexVertex))
    (hP : IsDisjointDimerPattern P) :
    (dimerVertexSupport P).card = 2 * P.card := by
  classical
  have hinjBlack : Set.InjOn Prod.fst (P : Set (Lozenge.HexVertex × Lozenge.HexVertex)) := by
    intro e he f hf h
    by_contra hne
    exact (hP.2 e he f hf hne).1 h
  have hinjWhite : Set.InjOn Prod.snd (P : Set (Lozenge.HexVertex × Lozenge.HexVertex)) := by
    intro e he f hf h
    by_contra hne
    exact (hP.2 e he f hf hne).2.2.2 h
  have hdisj : Disjoint (P.image Prod.fst) (P.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨f, hf, h⟩
    have hblack : e.1.2 = true := (hP.1 e he).2.1
    have hwhite : f.2.2 = false := (hP.1 f hf).2.2
    have hcolor : e.1.2 = f.2.2 := congrArg (fun v : Lozenge.HexVertex => v.2) h.symm
    rw [hblack, hwhite] at hcolor
    cases hcolor
  unfold dimerVertexSupport
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_iff.mpr hinjBlack,
    Finset.card_image_iff.mpr hinjWhite]
  omega

/-- The support-card identity in the source's quotient notation `|P|=|S|/2`
(§5.1 [`sec:fat-determinant`]). -/
theorem dimerVertexSupport_card_div_two
    (P : Finset (Lozenge.HexVertex × Lozenge.HexVertex))
    (hP : IsDisjointDimerPattern P) :
    (dimerVertexSupport P).card / 2 = P.card := by
  rw [dimerVertexSupport_card P hP]
  omega

/-- The set-theoretic determinant conventions collected from §5.1 [`sec:fat-determinant`]. This record
fixes the liquid weights and finite dimer-pattern carrier; the Fourier objects above are
defined on their entire carriers. -/
structure FatDeterminantConvention where
  weights : LiquidHoneycombWeights
  pattern : Finset (Lozenge.HexVertex × Lozenge.HexVertex)
  pattern_disjoint : IsDisjointDimerPattern pattern

/-! ### `sec:grassmann-input#free-source-convention`, §5.2 [`sec:grassmann-input`] -/

/-- The finite source part of the quadratic matrix `K_A` (§5.2 [`sec:grassmann-input`]): an edge entry is multiplied by
`exp(A(e))`, with all entries outside the declared source set unchanged. -/
noncomputable def quadraticMatrixWithSource {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (edges : Finset (Fin n × Fin n)) (A : Fin n × Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ := fun i j =>
  if (i, j) ∈ edges then K i j * Complex.exp (A (i, j)) else K i j

/-- The explicit free edge-source activity `Σ_e K(e)(exp(A(e))-1) ψ_b ψ_w` from
§5.2 [`sec:grassmann-input`], written as a finite square-matrix sum with zero coefficients off the edge
set. The black-white order is fixed. -/
noncomputable def freeEdgeSource {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (edges : Finset (Fin n × Fin n)) (A : Fin n × Fin n → ℂ) : Grassmann.Algebra n := by
  classical
  exact ∑ i, ∑ j,
    (if (i, j) ∈ edges then
      (K i j * (Complex.exp (A (i, j)) - 1)) • Grassmann.pair i j else 0)

/-- The explicit free source is exactly the change from `K` to `K_A` in the quadratic form,
as stated equivalently in §5.2 [`sec:grassmann-input`]. -/
theorem freeEdgeSource_eq_quadraticMatrixWithSource {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (edges : Finset (Fin n × Fin n))
    (A : Fin n × Fin n → ℂ) :
    Grassmann.bilinearForm n (quadraticMatrixWithSource K edges A) =
      Grassmann.bilinearForm n K + freeEdgeSource K edges A := by
  classical
  unfold Grassmann.bilinearForm quadraticMatrixWithSource freeEdgeSource
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hedge : (i, j) ∈ edges
  · simp only [if_pos hedge]
    have hcoeff : K i j * Complex.exp (A (i, j)) =
        K i j + K i j * (Complex.exp (A (i, j)) - 1) := by ring
    rw [hcoeff, add_smul]
  · simp [hedge]

/-- On a source polydisc of radius `ρ≤1/2`, the added two-field coefficient is `O(ρ)`;
the explicit bound is `2‖K(e)‖ρ` (§5.2 [`sec:grassmann-input`]). -/
theorem freeEdgeSourceCoefficient_norm_le {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (A : Fin n × Fin n → ℂ)
    (ρ : ℝ) (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 2)
    (i j : Fin n) (hA : ‖A (i, j)‖ ≤ ρ) :
    ‖K i j * (Complex.exp (A (i, j)) - 1)‖ ≤ 2 * ‖K i j‖ * ρ := by
  have hArg : ‖A (i, j) - 0‖ < 2 * ρ := by
    rw [sub_zero]
    linarith
  have hExp := Complex.locally_lipschitz_exp (show 0 ≤ 2 * ρ by positivity)
    (show 2 * ρ ≤ 1 by linarith) 0 (A (i, j)) hArg
  have hfactor : 1 + 2 * ρ ≤ 2 := by linarith
  have hnormA : ‖A (i, j) - 0‖ ≤ ρ := by simpa using hA
  have hExpBound :
      (1 + 2 * ρ) * ‖Complex.exp (0 : ℂ)‖ * ‖A (i, j) - 0‖ ≤ 2 * ρ := by
    calc
      (1 + 2 * ρ) * ‖Complex.exp (0 : ℂ)‖ * ‖A (i, j) - 0‖ =
          (1 + 2 * ρ) * ‖A (i, j) - 0‖ := by simp
      _ ≤ 2 * ‖A (i, j) - 0‖ :=
        mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)
      _ ≤ 2 * ρ := mul_le_mul_of_nonneg_left hnormA (by norm_num)
  have hExp' : ‖Complex.exp (A (i, j)) - 1‖ ≤ 2 * ρ := by
    simpa [Complex.exp_zero] using hExp.trans hExpBound
  calc
    ‖K i j * (Complex.exp (A (i, j)) - 1)‖ =
        ‖K i j‖ * ‖Complex.exp (A (i, j)) - 1‖ := norm_mul _ _
    _ ≤ ‖K i j‖ * (2 * ρ) := mul_le_mul_of_nonneg_left hExp' (norm_nonneg _)
    _ = 2 * ‖K i j‖ * ρ := by ring

end TiltedIsing.Impl.RG
