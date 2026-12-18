-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeVertexEstimate
public import TiltedIsing.Impl.RG.RenormalizedTreeDeterminantJets
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Distributional children in weighted spatial series

Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. A local slope differentiates the whole
coupled test, and a non-root child subtracts its ordered Taylor jet.
These operations must pass through the spatial series before Tonelli
can be applied to its absolute Wick envelope. The common weight below
is allowed to grow with the free child positions. In particular no
uniform bound on an R-evaluated test is asserted.
-/

public section
open Classical
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Weighted spatial summation commutes with an actual directional
derivative. The envelope only needs to be locally bounded; the direction
can couple several child positions. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedWeightedSeries_affine_deriv {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : I → E → ℂ) (b c : I → ℝ) (W : E → ℝ)
    (hW : Continuous W) (hb : Summable b) (hc : Summable c)
    (hc0 : ∀ i, 0 ≤ c i) (hF : ∀ i, Differentiable ℝ (F i))
    (hv : ∀ i x, ‖F i x‖ ≤ b i * W x)
    (hd : ∀ i x, ‖fderiv ℝ (F i) x‖ ≤ c i * W x)
    (a v : E) :
    Summable (fun i => ‖deriv (fun t : ℝ => F i (a + t • v)) 0‖) ∧
      deriv (fun t : ℝ => ∑' i, F i (a + t • v)) 0 =
        ∑' i, deriv (fun t : ℝ => F i (a + t • v)) 0 := by
  have hs := renormalizedWeightedSeries_hasFDerivAt F b c W
    (renormalizedContinuousWeight_locallyBounded W hW) hb hc hc0 hF hv hd a
  have hp : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  have hi (i : I) : deriv (fun t : ℝ => F i (a + t • v)) 0 =
      fderiv ℝ (F i) a v := by
    have hf : HasFDerivAt (F i) (fderiv ℝ (F i) a) (a + (0 : ℝ) • v) := by
      simpa using (hF i a).hasFDerivAt
    have h := (hf.comp_hasDerivAt 0 hp).deriv
    simpa only [Function.comp_def, zero_smul, add_zero] using h
  have ht : deriv (fun t : ℝ => ∑' i, F i (a + t • v)) 0 =
      (∑' i, fderiv ℝ (F i) a) v := by
    have hf : HasFDerivAt (fun y => ∑' i, F i y)
        (∑' i, fderiv ℝ (F i) a) (a + (0 : ℝ) • v) := by
      simpa using hs.2.2
    have h := (hf.comp_hasDerivAt 0 hp).deriv
    simpa only [Function.comp_def, zero_smul, add_zero] using h
  simp_rw [hi]
  exact ⟨(summable_apply hs.2.1.of_norm v).norm, ht.trans (tsum_apply hs.2.1.of_norm v)⟩

/-- Actual quadratic R commutes with weighted spatial summation, in
either quadratic order. Absolute convergence of the value, collapsed
value and directional derivative series is proved separately before
their subtraction. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedQuadraticRemainder_weighted_tsum {I : Type*}
    (α : Fin 2 → Fin 4) (hα : InfraredQuadraticLabels α)
    (F : I → RenormalizedTest 2) (b c : I → ℝ)
    (W : RenormalizedPositions 2 → ℝ) (hW : Continuous W)
    (hb : Summable b) (hc : Summable c) (hc0 : ∀ i, 0 ≤ c i)
    (hF : ∀ i, Differentiable ℝ (F i))
    (hv : ∀ i x, ‖F i x‖ ≤ b i * W x)
    (hd : ∀ i x, ‖fderiv ℝ (F i) x‖ ≤ c i * W x)
    (x : RenormalizedPositions 2) :
    Summable (fun i => ‖renormalizedTestRemainder 2 α (F i) x‖) ∧
      renormalizedTestRemainder 2 α (fun y => ∑' i, F i y) x =
        ∑' i, renormalizedTestRemainder 2 α (F i) x := by
  have hs (y : RenormalizedPositions 2) : Summable (fun i => F i y) :=
    .of_norm_bounded (hb.mul_right (W y)) (fun i => hv i y)
  have hh := renormalizedWeightedSeries_affine_deriv F b c W hW hb hc hc0 hF hv hd
    (renormalizedCollapsed x) (x - renormalizedCollapsed x)
  have hp (t : ℝ) : renormalizedCollapsed x + t • (x - renormalizedCollapsed x) =
      renormalizedTaylorPath x t := by funext j; rfl
  simp_rw [hp] at hh
  simp only [renormalizedTestRemainder, renormalizedTestLocalization, hα, ite_true]
  refine ⟨((hs x).sub ((hs _).add hh.1.of_norm)).norm, ?_⟩
  rw [hh.2, (hs x).tsum_sub ((hs _).add hh.1.of_norm),
    (hs _).tsum_add hh.1.of_norm]

/-- A quartic R child also passes through a weighted spatial series.
Both terms are absolutely summable; no nonempty-support convention or
conditional interpretation of the sum is used. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedQuarticRemainder_weighted_tsum {I : Type*}
    (α : Fin 4 → Fin 4) (hα : Function.Injective α)
    (F : I → RenormalizedTest 4) (b : I → ℝ)
    (W : RenormalizedPositions 4 → ℝ) (hb : Summable b)
    (hv : ∀ i x, ‖F i x‖ ≤ b i * W x)
    (x : RenormalizedPositions 4) :
    Summable (fun i => ‖renormalizedTestRemainder 4 α (F i) x‖) ∧
      renormalizedTestRemainder 4 α (fun y => ∑' i, F i y) x =
        ∑' i, renormalizedTestRemainder 4 α (F i) x := by
  have hs (y : RenormalizedPositions 4) : Summable (fun i => F i y) :=
    .of_norm_bounded (hb.mul_right (W y)) (fun i => hv i y)
  simp only [renormalizedTestRemainder, renormalizedTestLocalization, hα, ite_true]
  exact ⟨((hs x).sub (hs _)).norm, ((hs x).tsum_sub (hs _)).symm⟩

/-- The prescribed slope endpoint passes through a weighted series of
coupled tests, with its actual Fourier factor −i. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedLocalDerivative_weighted_tsum {I : Type*}
    (axis : Fin 2) (F : I → RenormalizedTest 2) (b c : I → ℝ)
    (W : RenormalizedPositions 2 → ℝ) (hW : Continuous W)
    (hb : Summable b) (hc : Summable c) (hc0 : ∀ i, 0 ≤ c i)
    (hF : ∀ i, Differentiable ℝ (F i))
    (hv : ∀ i x, ‖F i x‖ ≤ b i * W x)
    (hd : ∀ i x, ‖fderiv ℝ (F i) x‖ ≤ c i * W x)
    (a : ℤ × ℤ) :
    Summable (fun i => ‖renormalizedLocalDerivative axis (F i) a‖) ∧
      renormalizedLocalDerivative axis (fun y => ∑' i, F i y) a =
        ∑' i, renormalizedLocalDerivative axis (F i) a := by
  have hh := renormalizedWeightedSeries_affine_deriv F b c W hW hb hc hc0 hF hv hd
    (fun _ => rgIntegerDisplacement a) (renormalizedLocalDirection axis)
  have hp (t : ℝ) : (fun _ => rgIntegerDisplacement a) +
      t • renormalizedLocalDirection axis =
      (fun i => rgIntegerDisplacement a + t • renormalizedLocalDirection axis i) := rfl
  simp_rw [hp] at hh
  constructor
  · exact ((hh.1.of_norm).mul_left (-Complex.I)).norm
  · simp only [renormalizedLocalDerivative, hh.2, tsum_mul_left]

/-- Exact integral Taylor formula on a coupled path. This retains the
Taylor parameter as an integration variable in the joint Wick integrand;
it is the quadratic distributional-child transport (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedCoupledPath_second_integral
    (f f' f'' : ℝ → ℂ)
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hc : Continuous f'') :
    f 1 - f 0 - f' 0 = ∫ t in (0 : ℝ)..1, (1 - t) • f'' t := by
  have hg (t : ℝ) : HasDerivAt (fun u : ℝ => f u + (1 - u) • f' u)
      ((1 - t) • f'' t) t := by
    have hh := (hf t).add (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul
      (hf' t))
    change HasDerivAt (fun u : ℝ => f u + (1 - u) • f' u)
      (f' t + ((1 - t) • f'' t + (0 - 1 : ℝ) • f' t)) t at hh
    simpa [add_comm, add_left_comm, add_assoc] using hh
  have hint : IntervalIntegrable (fun t : ℝ => (1 - t) • f'' t)
      MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).smul hc).intervalIntegrable 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t) hint
  simpa [sub_add_eq_sub_sub] using h.symm

/-- Quadratic R is exactly the integral of the full second spatial
derivative, in every same-flavor ordering. Shell factors inside F are
therefore differentiated as well. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedQuadraticRemainder_eq_integral
    (α : Fin 2 → Fin 4) (hα : InfraredQuadraticLabels α)
    (F : RenormalizedTest 2) (hF : ContDiff ℝ ∞ F)
    (x : RenormalizedPositions 2) :
    renormalizedTestRemainder 2 α F x =
      ∫ t in (0 : ℝ)..1, (1 - t) •
        ((fderiv ℝ (fderiv ℝ F) (renormalizedTaylorPath x t)
          (x - renormalizedCollapsed x)) (x - renormalizedCollapsed x)) := by
  let c := renormalizedCollapsed x
  let d := x - c
  let f : ℝ → ℂ := fun t => F (c + t • d)
  let f' : ℝ → ℂ := fun t => fderiv ℝ F (c + t • d) d
  let f'' : ℝ → ℂ := fun t => (fderiv ℝ (fderiv ℝ F) (c + t • d) d) d
  have hFd := hF.differentiable (by simp)
  have hFdd := (hF.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).differentiable (by simp)
  have hf (t : ℝ) : HasDerivAt f (f' t) t :=
    renormalizedAffineTest_hasDerivAt F hFd c d t
  have hf' (t : ℝ) : HasDerivAt f' (f'' t) t := by
    have hp := hFdd (c + t • d) |>.hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const d).const_add c)
    simpa [f', f'', Function.comp_def] using
      hp.clm_apply (hasDerivAt_const t d)
  have hc : Continuous f'' := by
    have hh := ((hF.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).fderiv_right
      (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).continuous
    exact ((hh.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const).clm_apply continuous_const
  have heq (t : ℝ) : c + t • d = renormalizedTaylorPath x t := by funext i; rfl
  have h := renormalizedCoupledPath_second_integral f f' f'' hf hf' hc
  rw [renormalizedTestRemainder, renormalizedTestLocalization, if_pos hα,
    renormalizedTaylorPath_deriv F hFd x]
  have hp0 : renormalizedTaylorPath x 0 = c := by
    funext i; simp [renormalizedTaylorPath, c, renormalizedCollapsed]
  have hp1 : renormalizedTaylorPath x 1 = x := by
    funext i; simp [renormalizedTaylorPath]
  dsimp only [f, f', f''] at h
  simp only [heq, hp0, hp1] at h
  simpa only [c, d, sub_add_eq_sub_sub] using h

/-- Quartic R is exactly the integral of the full first spatial
derivative, in every quartic ordering. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedQuarticRemainder_eq_integral
    (α : Fin 4 → Fin 4) (hα : Function.Injective α)
    (F : RenormalizedTest 4) (hF : ContDiff ℝ ∞ F)
    (x : RenormalizedPositions 4) :
    renormalizedTestRemainder 4 α F x =
      ∫ t in (0 : ℝ)..1, fderiv ℝ F (renormalizedTaylorPath x t)
        (x - renormalizedCollapsed x) := by
  let c := renormalizedCollapsed x
  let d := x - c
  have hf (t : ℝ) := renormalizedAffineTest_hasDerivAt F
    (hF.differentiable (by simp)) c d t
  have hc : Continuous (fun t : ℝ => fderiv ℝ F (c + t • d) d) :=
    (((hF.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
    (hc.intervalIntegrable 0 1)
  have heq (t : ℝ) : c + t • d = renormalizedTaylorPath x t := by funext i; rfl
  simpa [renormalizedTestRemainder, renormalizedTestLocalization, hα, heq, c, d] using h.symm

/-- Ordered directional insertions in the full coupled Wick test.
Slope endpoints contribute one direction, quadratic Taylor integrands
two, and quartic Taylor integrands one. Repeated directions and every
ordering are retained (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def renormalizedDirectionalInsertions {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℂ) : List E → E → ℂ
  | [] => F
  | v :: vs => fun x => fderiv ℝ (renormalizedDirectionalInsertions F vs) x v

/-- The actual mixed insertions remain smooth. -/
theorem renormalizedDirectionalInsertions_smooth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℂ) (hF : ContDiff ℝ ∞ F) (vs : List E) :
    ContDiff ℝ ∞ (renormalizedDirectionalInsertions F vs) := by
  induction vs with
  | nil => exact hF
  | cons v vs ih =>
      exact (ih.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const

/-- ALL remaining mixed jets of nested slope/Taylor insertions are
bounded by the corresponding higher jet of the original coupled test.
The exact product of direction norms is retained. Thus two insertions
at a quadratic R cost its spatial moment squared, rather than a uniform
constant. Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedDirectionalInsertions_jet_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℂ) (hF : ContDiff ℝ ∞ F) (vs : List E)
    (d : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ d (renormalizedDirectionalInsertions F vs) x‖ ≤
      (vs.map (fun v => ‖v‖)).prod *
        ‖iteratedFDeriv ℝ (d + vs.length) F x‖ := by
  induction vs generalizing d with
  | nil => simp [renormalizedDirectionalInsertions]
  | cons v vs ih =>
      have hs := renormalizedDirectionalInsertions_smooth F hF vs
      have he := norm_iteratedFDeriv_clm_apply_const
        (c := v) (n := d) (x := x)
        ((hs.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).contDiffAt)
        (by simp : (d : ℕ∞ω) ≤ ∞)
      change ‖iteratedFDeriv ℝ d
        (fun y => fderiv ℝ (renormalizedDirectionalInsertions F vs) y v) x‖ ≤ _
      apply he.trans
      rw [norm_iteratedFDeriv_fderiv]
      have hi := mul_le_mul_of_nonneg_left (ih (d + 1)) (norm_nonneg v)
      have hidx : d + 1 + vs.length = d + (v :: vs).length := by
        simp only [List.length_cons]
        omega
      rw [hidx] at hi
      simpa only [List.map_cons, List.prod_cons, mul_assoc] using hi

/-- A raw envelope on the uncontracted coupled test supplies the envelope
AFTER the actual mixed insertions. This discharges the derivative
distribution part of the vertex estimate; spatial and forest summation
still use their own explicit product envelopes. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedDirectionalInsertions_weighted_jet_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℂ) (hF : ContDiff ℝ ∞ F) (vs : List E)
    (b : ℕ → ℝ) (W : E → ℝ)
    (hd : ∀ d x, ‖iteratedFDeriv ℝ d F x‖ ≤ b d * W x)
    (d : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ d (renormalizedDirectionalInsertions F vs) x‖ ≤
      ((vs.map (fun v => ‖v‖)).prod * b (d + vs.length)) * W x := by
  have hp : 0 ≤ (vs.map (fun v => ‖v‖)).prod := List.prod_nonneg (by
    intro y hy
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact norm_nonneg v)
  exact (renormalizedDirectionalInsertions_jet_bound F hF vs d x).trans
    ((mul_le_mul_of_nonneg_left (hd (d + vs.length) x) hp).trans_eq (by ring))

/-- Summation after any finite ordered list of actual slope/Taylor
insertions. The summability premise concerns only the EXPLICIT product
of the raw envelope and spatial direction norms, not the transformed
test or contracted amplitude. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedDirectionalInsertions_weighted_series {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : I → E → ℂ) (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (vs : I → List E) (b : ℕ → I → ℝ) (W : E → ℝ)
    (hW : Continuous W)
    (hb0 : ∀ d i, 0 ≤ b d i)
    (hb : ∀ d, Summable (fun i =>
      ((vs i).map (fun v => ‖v‖)).prod * b (d + (vs i).length) i))
    (hd : ∀ d i x, ‖iteratedFDeriv ℝ d (F i) x‖ ≤ b d i * W x) :
    ContDiff ℝ ∞ (fun x => ∑' i, renormalizedDirectionalInsertions (F i) (vs i) x) ∧
    ∀ d x,
      Summable (fun i => ‖iteratedFDeriv ℝ d
        (renormalizedDirectionalInsertions (F i) (vs i)) x‖) ∧
      iteratedFDeriv ℝ d
          (fun y => ∑' i, renormalizedDirectionalInsertions (F i) (vs i) y) x =
        ∑' i, iteratedFDeriv ℝ d (renormalizedDirectionalInsertions (F i) (vs i)) x ∧
      ‖iteratedFDeriv ℝ d
          (fun y => ∑' i, renormalizedDirectionalInsertions (F i) (vs i) y) x‖ ≤
        (∑' i, ((vs i).map (fun v => ‖v‖)).prod * b (d + (vs i).length) i) * W x := by
  let c := fun d i => ((vs i).map (fun v => ‖v‖)).prod * b (d + (vs i).length) i
  have hc0 : ∀ d i, 0 ≤ c d i := by
    intro d i
    apply mul_nonneg _ (hb0 _ i)
    apply List.prod_nonneg
    intro y hy
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact norm_nonneg v
  have hjet d i x : ‖iteratedFDeriv ℝ d
      (renormalizedDirectionalInsertions (F i) (vs i)) x‖ ≤ c d i * W x :=
    renormalizedDirectionalInsertions_weighted_jet_bound (F i) (hF i) (vs i)
      (fun k => b k i) W (fun k => hd k i) d x
  have hs := renormalizedWeightedSeries_smooth
    (fun i => renormalizedDirectionalInsertions (F i) (vs i)) c W
    (renormalizedContinuousWeight_locallyBounded W hW)
    (fun i => renormalizedDirectionalInsertions_smooth (F i) (hF i) (vs i)) hb hc0 hjet
  refine ⟨hs.1, fun d x => ?_⟩
  have he := renormalizedWeightedSeries_iteratedFDeriv d
    (fun i => renormalizedDirectionalInsertions (F i) (vs i)) c W
    (renormalizedContinuousWeight_locallyBounded W hW)
    (fun i => (renormalizedDirectionalInsertions_smooth (F i) (hF i) (vs i)).of_le (by simp))
    (fun k _ => hb k) (fun k _ => hc0 k) (fun k _ => hjet k) d le_rfl x
  exact ⟨he.1, he.2, hs.2 d x⟩

/-- Two ordered insertions are the actual second directional derivative
appearing in the quadratic R integrand. -/
theorem renormalizedDirectionalInsertions_pair {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℂ) (hF : ContDiff ℝ ∞ F) (u v x : E) :
    renormalizedDirectionalInsertions F [u, v] x =
      (fderiv ℝ (fderiv ℝ F) x u) v := by
  simp only [renormalizedDirectionalInsertions]
  rw [fderiv_clm_apply
    ((hF.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).differentiable (by simp) x)
    (differentiableAt_const v)]
  simp

/-- Exact transport from the quadratic child R into the same ordered
mixed-insertion carrier used by the weighted series theorem. -/
theorem renormalizedQuadraticRemainder_eq_insertion_integral
    (α : Fin 2 → Fin 4) (hα : InfraredQuadraticLabels α)
    (F : RenormalizedTest 2) (hF : ContDiff ℝ ∞ F)
    (x : RenormalizedPositions 2) :
    renormalizedTestRemainder 2 α F x =
      ∫ t in (0 : ℝ)..1, (1 - t) •
        renormalizedDirectionalInsertions F
          [x - renormalizedCollapsed x, x - renormalizedCollapsed x]
          (renormalizedTaylorPath x t) := by
  simp_rw [renormalizedDirectionalInsertions_pair F hF]
  exact renormalizedQuadraticRemainder_eq_integral α hα F hF x

/-- Pay the localization moments child by child INSIDE the explicit
joint Wick envelope. C is chosen before the number of children, degrees,
scales and spatial ranges. Each child has r=0,1,2; its scale-ratio gain
and its weighted norm remain in the product. The vertex factorial and
all residual Gram/mark/field-selection costs c are retained verbatim.
Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedJointWickEnvelope_localizationMoments (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I V X : Type*}
      [Fintype I] [Fintype V] [AddCommGroup X] {Y : I → Type*}
      (G : SimpleGraph V) (hc : G.Connected) (root : V)
      (c : ℝ) (branches : ℕ), 0 ≤ c →
      ∀ (σ t : I → ℝ) (r : I → ℕ),
      (∀ i, 0 < σ i) → (∀ i, 0 ≤ t i) → (∀ i, 2 * t i ≤ σ i) →
      (∀ i, r i ≤ 2) →
      ∀ (K : (i : I) → Y i → ℂ) (l : (i : I) → Y i → ℝ) (N : I → ℝ),
      (∀ i y, 0 ≤ l i y) →
      (∀ i, Summable (fun y => ‖K i y‖ * renormalizedStretchedWeight a (σ i) (l i y))) →
      (∀ i, (∑' y, ‖K i y‖ * renormalizedStretchedWeight a (σ i) (l i y)) ≤ N i) →
      ∀ (row : ((i : I) → Y i) → {v : V // v ≠ root} → X → ℝ)
        (B : {v : V // v ≠ root} → ℝ),
      (∀ i, 0 ≤ B i) → (∀ y i x, 0 ≤ row y i x) →
      (∀ y i, Summable (row y i)) → (∀ y i, ∑' x, row y i x ≤ B i) →
      let w := fun i y => ‖K i y‖ * (t i * l i y) ^ r i *
        renormalizedStretchedWeight a (t i) (l i y)
      Summable (renormalizedJointWickEnvelope G hc root c branches w row) ∧
        (∑' p, renormalizedJointWickEnvelope G hc root c branches w row p) ≤
          c * (Nat.factorial branches : ℝ)⁻¹ *
            (∏ i, C * (t i / σ i) ^ r i * N i) * ∏ i, B i := by
  obtain ⟨C, hC, hmoment⟩ := renormalizedStretchedWeight_scale_moment a ha
  refine ⟨C, hC, ?_⟩
  intro I V X _ _ _ Y G hc root c branches hc0 σ t r hσ ht hgap hr K l N hl hs hN
    row B hB hrow hsrow hrowB
  let w := fun i y => ‖K i y‖ * (t i * l i y) ^ r i *
    renormalizedStretchedWeight a (t i) (l i y)
  have hw0 : ∀ i y, 0 ≤ w i y := by
    intro i y
    exact mul_nonneg (mul_nonneg (norm_nonneg _)
      (pow_nonneg (mul_nonneg (ht i) (hl i y)) _)) (Real.exp_pos _).le
  have hbound i y : w i y ≤
      (C * (t i / σ i) ^ r i) *
        (‖K i y‖ * renormalizedStretchedWeight a (σ i) (l i y)) := by
    have hh := mul_le_mul_of_nonneg_left
      (hmoment (σ i) (t i) (l i y) (hσ i) (ht i) (hgap i) (hl i y) (r i) (hr i))
      (norm_nonneg (K i y))
    simpa only [w, mul_assoc, mul_left_comm, mul_comm] using hh
  have hsw i : Summable (w i) :=
    ((hs i).mul_left (C * (t i / σ i) ^ r i)).of_nonneg_of_le (hw0 i) (hbound i)
  have hwN i : (∑' y, w i y) ≤ C * (t i / σ i) ^ r i * N i := by
    calc
      _ ≤ ∑' y, (C * (t i / σ i) ^ r i) *
          (‖K i y‖ * renormalizedStretchedWeight a (σ i) (l i y)) :=
        (hsw i).tsum_le_tsum (hbound i) ((hs i).mul_left _)
      _ = (C * (t i / σ i) ^ r i) *
          ∑' y, ‖K i y‖ * renormalizedStretchedWeight a (σ i) (l i y) := tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left (hN i)
        (mul_nonneg hC.le (pow_nonneg (div_nonneg (ht i) (hσ i).le) _))
  exact renormalizedJointWickEnvelope_summable G hc root c hc0 branches w
    (fun i => C * (t i / σ i) ^ r i * N i) hw0 hsw hwN row B hB hrow hsrow hrowB

/-- Distribute the actual ordered insertion moments over the child
factors of a Wick envelope. The input jet is the UNTRANSFORMED coupled
integrand at order d+number-of-insertions, not an assumed bound after
R evaluation. This is the pointwise derivative-channel inequality used
before the localization-moment Tonelli estimate (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedDirectionalInsertions_jointEnvelope
    {I V X E : Type*} [Fintype I] [Fintype V] [AddCommGroup X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : I → Type*}
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (c : ℝ) (branches : ℕ)
    (w m : (i : I) → Y i → ℝ) (hm : ∀ i y, 0 ≤ m i y)
    (row : ((i : I) → Y i) → {v : V // v ≠ root} → X → ℝ)
    (F : E → ℂ) (hF : ContDiff ℝ ∞ F) (vs : List E)
    (p : ((i : I) → Y i) × {x : V → X // x root = 0})
    (W : E → ℝ) (d : ℕ) (x : E)
    (hdir : (vs.map (fun v => ‖v‖)).prod ≤ ∏ i, m i (p.1 i))
    (hraw : ‖iteratedFDeriv ℝ (d + vs.length) F x‖ ≤
      renormalizedJointWickEnvelope G hc root c branches w row p * W x) :
    ‖iteratedFDeriv ℝ d (renormalizedDirectionalInsertions F vs) x‖ ≤
      renormalizedJointWickEnvelope G hc root c branches
        (fun i y => w i y * m i y) row p * W x := by
  apply (renormalizedDirectionalInsertions_jet_bound F hF vs d x).trans
  have hb := mul_le_mul hdir hraw (norm_nonneg _)
    (Finset.prod_nonneg (fun i _ => hm i _))
  apply hb.trans_eq
  simp only [renormalizedJointWickEnvelope, Finset.prod_mul_distrib]
  ring

/-- Raw Wick derivative envelopes and child moment products suffice for
absolute summability and every derivative/sum interchange after the
actual nested directional insertions. There is no post-insertion hd
premise. The child moment summability here can be discharged by
`renormalizedJointWickEnvelope_localizationMoments`.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedJointWick_insertedSeries
    {I V X E : Type*} [Fintype I] [Fintype V] [AddCommGroup X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : I → Type*}
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (c : ℕ → ℝ) (hc0 : ∀ d, 0 ≤ c d) (branches : ℕ)
    (w m : (i : I) → Y i → ℝ)
    (hw : ∀ i y, 0 ≤ w i y) (hm : ∀ i y, 0 ≤ m i y)
    (N : I → ℝ)
    (hsw : ∀ i, Summable (fun y => w i y * m i y))
    (hN : ∀ i, (∑' y, w i y * m i y) ≤ N i)
    (row : ((i : I) → Y i) → {v : V // v ≠ root} → X → ℝ)
    (B : {v : V // v ≠ root} → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hr : ∀ y i x, 0 ≤ row y i x)
    (hsr : ∀ y i, Summable (row y i)) (hrB : ∀ y i, ∑' x, row y i x ≤ B i)
    (F : (((i : I) → Y i) × {x : V → X // x root = 0}) → E → ℂ)
    (hF : ∀ p, ContDiff ℝ ∞ (F p))
    (vs : (((i : I) → Y i) × {x : V → X // x root = 0}) → List E)
    (W : E → ℝ) (hW : Continuous W) (hW0 : ∀ x, 0 ≤ W x)
    (hdir : ∀ p, ((vs p).map (fun v => ‖v‖)).prod ≤ ∏ i, m i (p.1 i))
    (hraw : ∀ d p x, ‖iteratedFDeriv ℝ (d + (vs p).length) (F p) x‖ ≤
      renormalizedJointWickEnvelope G hc root (c d) branches w row p * W x) :
    ContDiff ℝ ∞ (fun x => ∑' p, renormalizedDirectionalInsertions (F p) (vs p) x) ∧
    ∀ d x, Summable (fun p => ‖iteratedFDeriv ℝ d
        (renormalizedDirectionalInsertions (F p) (vs p)) x‖) ∧
      iteratedFDeriv ℝ d
          (fun y => ∑' p, renormalizedDirectionalInsertions (F p) (vs p) y) x =
        ∑' p, iteratedFDeriv ℝ d (renormalizedDirectionalInsertions (F p) (vs p)) x ∧
      ‖iteratedFDeriv ℝ d
          (fun y => ∑' p, renormalizedDirectionalInsertions (F p) (vs p) y) x‖ ≤
        ((c d) * (Nat.factorial branches : ℝ)⁻¹ * (∏ i, N i) * ∏ i, B i) * W x := by
  let b := fun d => renormalizedJointWickEnvelope G hc root (c d) branches
    (fun i y => w i y * m i y) row
  have he d := renormalizedJointWickEnvelope_summable G hc root (c d) (hc0 d) branches
    (fun i y => w i y * m i y) N (fun i y => mul_nonneg (hw i y) (hm i y))
    hsw hN row B hB hr hsr hrB
  have hb0 d p : 0 ≤ b d p := by
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (hc0 d) (by positivity))
        (Finset.prod_nonneg (fun i _ => mul_nonneg (hw i _) (hm i _))))
      (Finset.prod_nonneg (fun i _ => hr _ i _))
  have hd d p x : ‖iteratedFDeriv ℝ d
      (renormalizedDirectionalInsertions (F p) (vs p)) x‖ ≤ b d p * W x :=
    renormalizedDirectionalInsertions_jointEnvelope G hc root (c d) branches w m hm row
      (F p) (hF p) (vs p) p W d x (hdir p) (hraw d p x)
  have hs := renormalizedWeightedSeries_smooth
    (fun p => renormalizedDirectionalInsertions (F p) (vs p)) b W
    (renormalizedContinuousWeight_locallyBounded W hW)
    (fun p => renormalizedDirectionalInsertions_smooth (F p) (hF p) (vs p))
    (fun d => (he d).1) hb0 hd
  refine ⟨hs.1, fun d x => ?_⟩
  have hj := renormalizedWeightedSeries_iteratedFDeriv d
    (fun p => renormalizedDirectionalInsertions (F p) (vs p)) b W
    (renormalizedContinuousWeight_locallyBounded W hW)
    (fun p => (renormalizedDirectionalInsertions_smooth (F p) (hF p) (vs p)).of_le (by simp))
    (fun k _ => (he k).1) (fun k _ => hb0 k) (fun k _ => hd k) d le_rfl x
  exact ⟨hj.1, hj.2, (hs.2 d x).trans (mul_le_mul_of_nonneg_right (he d).2 (hW0 x))⟩

/-- The quartic child is the corresponding one-insertion integral. -/
theorem renormalizedQuarticRemainder_eq_insertion_integral
    (α : Fin 4 → Fin 4) (hα : Function.Injective α)
    (F : RenormalizedTest 4) (hF : ContDiff ℝ ∞ F)
    (x : RenormalizedPositions 4) :
    renormalizedTestRemainder 4 α F x =
      ∫ t in (0 : ℝ)..1, renormalizedDirectionalInsertions F
        [x - renormalizedCollapsed x] (renormalizedTaylorPath x t) :=
  renormalizedQuarticRemainder_eq_integral α hα F hF x

/-- The actual local slope is one insertion at the coincident tuple,
including its Fourier multiplier. -/
theorem renormalizedLocalDerivative_eq_insertion
    (axis : Fin 2) (F : RenormalizedTest 2) (hF : Differentiable ℝ F)
    (a : ℤ × ℤ) :
    renormalizedLocalDerivative axis F a =
      -Complex.I * renormalizedDirectionalInsertions F [renormalizedLocalDirection axis]
        (fun _ => rgIntegerDisplacement a) := by
  have hh := renormalizedAffineTest_hasDerivAt F hF
    (fun _ => rgIntegerDisplacement a) (renormalizedLocalDirection axis) 0
  have hp (t : ℝ) : (fun _ => rgIntegerDisplacement a) +
      t • renormalizedLocalDirection axis =
      (fun i => rgIntegerDisplacement a + t • renormalizedLocalDirection axis i) := rfl
  simp_rw [hp] at hh
  simpa [renormalizedLocalDerivative, renormalizedDirectionalInsertions,
    Pi.add_apply, Pi.smul_apply] using congrArg (fun z : ℂ => -Complex.I * z) hh.deriv

/-- Taylor parameters can be integrated through the absolute joint
spatial series. This applies to any finite product of the unit-interval
probability measure, and also to Banach-valued mixed jets. The common
explicit Wick envelope b gives integrability AND absolute convergence
before the integral/sum interchange is used (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedWeightedSeries_probability_integral
    {T P Z : Type*} [MeasurableSpace T] [Countable P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (μ : MeasureTheory.Measure T) [MeasureTheory.IsProbabilityMeasure μ]
    (f : P → T → Z) (b : P → ℝ) (hb : Summable b)
    (hf : ∀ p, MeasureTheory.AEStronglyMeasurable (f p) μ)
    (hbound : ∀ p, ∀ᵐ t ∂μ, ‖f p t‖ ≤ b p) :
    (∀ p, MeasureTheory.Integrable (f p) μ) ∧
      Summable (fun p => ∫ t, ‖f p t‖ ∂μ) ∧
      Summable (fun p => ‖∫ t, f p t ∂μ‖) ∧
      (∫ t, ∑' p, f p t ∂μ) = ∑' p, ∫ t, f p t ∂μ ∧
      ‖∑' p, ∫ t, f p t ∂μ‖ ≤ ∑' p, b p := by
  open MeasureTheory in
  have hi p : Integrable (f p) μ := (integrable_const (b p)).mono' (hf p) (hbound p)
  have hm p : (∫ t, ‖f p t‖ ∂μ) ≤ b p := by
    simpa using integral_mono_ae (hi p).norm (integrable_const (b p)) (hbound p)
  have hs : Summable (fun p => ∫ t, ‖f p t‖ ∂μ) :=
    hb.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hm
  have hn p : ‖∫ t, f p t ∂μ‖ ≤ b p :=
    (norm_integral_le_integral_norm _).trans (hm p)
  have hsn : Summable (fun p => ‖∫ t, f p t ∂μ‖) :=
    hb.of_nonneg_of_le (fun _ => norm_nonneg _) hn
  exact ⟨hi, hs, hsn, (integral_tsum_of_summable_integral_norm hi hs).symm,
    (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hn hb)⟩

/-- The finite Leibniz channels of a coupled Wick product. A factor may
be a child kernel, a spanning-shell line, the residual determinant, or
the external test. Repeated derivatives of the same factor are retained
by `count`; `countPerms` is their exact multiplicity. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
@[expose] noncomputable def renormalizedWickJetChannels {I : Type*} [Fintype I]
    (b : I → ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset I).sym r,
    ((p : Multiset I).countPerms : ℝ) * ∏ i, b i ((p : Multiset I).count i)

/-- Full Fréchet Leibniz estimate BEFORE any slope or R evaluation.
The spatial mass of each factor is independent of the derivative channel;
all derivative-dependent costs are kept in the finite channel sum.
In particular this does not assume a bound on the Wick product itself.
Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedWickProduct_rawJet_bound {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (f : I → E → ℂ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (b : I → ℕ → ℝ) (w : I → ℝ)
    (hb : ∀ i r, 0 ≤ b i r) (hw : ∀ i, 0 ≤ w i)
    (hjet : ∀ i r x, ‖iteratedFDeriv ℝ r (f i) x‖ ≤ b i r * w i)
    (r : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ r (fun y => ∏ i, f i y) x‖ ≤
      renormalizedWickJetChannels b r * ∏ i, w i := by
  classical
  apply (norm_iteratedFDeriv_prod_le (𝕜 := ℝ)
    (fun i _ => hf i) (x := x) (n := r) (by simp)).trans
  unfold renormalizedWickJetChannels
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p _
  have hp : (∏ i, ‖iteratedFDeriv ℝ ((p : Multiset I).count i) (f i) x‖) ≤
      ∏ i, b i ((p : Multiset I).count i) * w i :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hjet i _ x)
  have h := mul_le_mul_of_nonneg_left hp
    (Nat.cast_nonneg (α := ℝ) (p : Multiset I).countPerms)
  simpa only [Finset.prod_mul_distrib, mul_assoc] using h

/-- The actual factorial-normalized Wick product has the same raw jet
bound, with the vertex factorial retained exactly. Child factorials can
be included in their individual w factors. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedWickProduct_normalized_rawJet_bound {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (f : I → E → ℂ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (b : I → ℕ → ℝ) (w : I → ℝ)
    (hb : ∀ i r, 0 ≤ b i r) (hw : ∀ i, 0 ≤ w i)
    (hjet : ∀ i r x, ‖iteratedFDeriv ℝ r (f i) x‖ ≤ b i r * w i)
    (z : ℂ) (branches r : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ r
      (fun y => z * (Nat.factorial branches : ℂ)⁻¹ * ∏ i, f i y) x‖ ≤
      (‖z‖ * (Nat.factorial branches : ℝ)⁻¹ * renormalizedWickJetChannels b r) *
        ∏ i, w i := by
  classical
  have hs : ContDiff ℝ ∞ (fun y => ∏ i, f i y) :=
    contDiff_prod (fun i _ => hf i)
  have he := iteratedFDeriv_const_smul_apply'
    (𝕜 := ℝ) (a := z * (Nat.factorial branches : ℂ)⁻¹)
    ((hs.of_le (by simp : (r : ℕ∞ω) ≤ ∞)).contDiffAt (x := x))
  simp only [Pi.smul_apply, smul_eq_mul] at he
  rw [he, norm_smul, norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left
    (renormalizedWickProduct_rawJet_bound f hf b w hb hw hjet r x)
    (by positivity)).trans_eq (by ring)

/-- Applying the actual ordered slope/Taylor insertions to the Wick
product costs its higher RAW Leibniz channels and the spatial direction
moments. No post-insertion jet bound is a premise. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedWickProduct_insertedJet_bound {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (f : I → E → ℂ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (b : I → ℕ → ℝ) (w : I → ℝ)
    (hb : ∀ i r, 0 ≤ b i r) (hw : ∀ i, 0 ≤ w i)
    (hjet : ∀ i r x, ‖iteratedFDeriv ℝ r (f i) x‖ ≤ b i r * w i)
    (z : ℂ) (branches : ℕ) (vs : List E) (r : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ r (renormalizedDirectionalInsertions
      (fun y => z * (Nat.factorial branches : ℂ)⁻¹ * ∏ i, f i y) vs) x‖ ≤
      (vs.map (fun v => ‖v‖)).prod *
        ((‖z‖ * (Nat.factorial branches : ℝ)⁻¹ *
          renormalizedWickJetChannels b (r + vs.length)) * ∏ i, w i) := by
  classical
  have hs : ContDiff ℝ ∞ (fun y => z * (Nat.factorial branches : ℂ)⁻¹ * ∏ i, f i y) :=
    contDiff_const.mul (contDiff_prod (fun i _ => hf i))
  apply (renormalizedDirectionalInsertions_jet_bound _ hs vs r x).trans
  apply mul_le_mul_of_nonneg_left
    (renormalizedWickProduct_normalized_rawJet_bound f hf b w hb hw hjet z branches _ x)
  exact List.prod_nonneg (by
    intro y hy
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact norm_nonneg v)

/-- Marked columns may have DIFFERENT bounds. This form is needed for
mixed spatial directions: each column retains the product of the norms
of precisely the directions which differentiated it. The remaining minor
is bounded by Gram–Hadamard, without differentiating its Gram vectors.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedMarkedGram_variable_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (left right : Fin n → H) (S : Finset (Fin n)) (b : Fin n → ℝ)
    (hb : ∀ j, 0 ≤ b j)
    (hl : ∀ i, ‖left i‖ ≤ 1) (hr : ∀ j, ‖right j‖ ≤ 1)
    (hmarked : ∀ i j, j ∈ S → ‖A i j‖ ≤ b j)
    (hgram : ∀ i j, j ∉ S → A i j = inner ℂ (left i) (right j)) :
    ‖A.det‖ ≤ (n.descFactorial S.card : ℝ) * ∏ j ∈ S, b j := by
  classical
  induction n with
  | zero =>
      have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
      simp [hS]
  | succ n ih =>
      by_cases hS : S = ∅
      · subst S
        have he : A = Matrix.of (fun i j => inner ℂ (left i) (right j)) := by
          ext i j
          exact hgram i j (by simp)
        simpa [he] using shortMemory_normalized_gram_det_le_one left right hl hr
      · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        let S' : Finset (Fin n) := Finset.univ.filter (fun k => j.succAbove k ∈ S)
        have hcard : S.card = S'.card + 1 := by
          have hc := Fin.sum_univ_succAbove (fun k => if k ∈ S then (1 : ℕ) else 0) j
          simpa [S', hj, Finset.sum_boole, Nat.add_comm] using hc
        have hprod : (∏ k ∈ S, b k) = b j * ∏ k ∈ S', b (j.succAbove k) := by
          have hp := Fin.prod_univ_succAbove (fun k => if k ∈ S then b k else 1) j
          simpa [S', hj, Finset.prod_filter] using hp
        have hminor (i : Fin (n + 1)) :
            ‖(A.submatrix i.succAbove j.succAbove).det‖ ≤
              (n.descFactorial S'.card : ℝ) * ∏ k ∈ S', b (j.succAbove k) := by
          apply ih (A.submatrix i.succAbove j.succAbove)
            (left ∘ i.succAbove) (right ∘ j.succAbove) S' (b ∘ j.succAbove)
          · exact fun k => hb _
          · exact fun k => hl _
          · exact fun k => hr _
          · intro k l hmem
            exact hmarked _ _ (Finset.mem_filter.mp hmem).2
          · intro k l hmem
            exact hgram _ _ (by simpa [S'] using hmem)
        rw [Matrix.det_succ_column A j]
        calc
          _ ≤ ∑ i : Fin (n + 1),
              ‖(-1 : ℂ) ^ (i.val + j.val) * A i j *
                (A.submatrix i.succAbove j.succAbove).det‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin (n + 1), b j *
              ((n.descFactorial S'.card : ℝ) * ∏ k ∈ S', b (j.succAbove k)) := by
            apply Finset.sum_le_sum
            intro i _
            simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            exact mul_le_mul (hmarked i j hj) (hminor i) (norm_nonneg _) (hb j)
          _ = ((n + 1).descFactorial S.card : ℝ) * ∏ k ∈ S, b k := by
            rw [hprod, hcard, Nat.succ_descFactorial_succ]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            ring

/-- Smoothness of the actual determinant follows from its finite
Leibniz formula; no Gram factorization needs to be smooth. -/
theorem renormalizedDeterminant_smooth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (A : E → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j)) :
    ContDiff ℝ ∞ (fun x => (A x).det) := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum (fun σ _ => contDiff_const.mul
    (contDiff_prod (fun j _ => hA (σ j) j)))

/-- A directional derivative of the ACTUAL determinant is the sum of
its marked-column determinants, for arbitrary coupled position spaces.
This promotes the real-path determinant identity to Fréchet calculus.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedDeterminant_fderiv_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (A : E → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j)) (x v : E) :
    fderiv ℝ (fun y => (A y).det) x v =
      shortMemoryDeterminantVariation (A x)
        (fun i j => fderiv ℝ (fun y => A y i j) x v) := by
  have hp := shortMemoryDeterminant_hasDerivAt (fun t : ℝ => A (x + t • v))
    (fun i j => fderiv ℝ (fun y => A y i j) x v) 0 (fun i j => by
      simpa using renormalizedAffineTest_hasDerivAt (fun y => A y i j)
        ((hA i j).differentiable (by simp)) x v 0)
  have hq := renormalizedAffineTest_hasDerivAt (fun y => (A y).det)
    ((renormalizedDeterminant_smooth A hA).differentiable (by simp)) x v 0
  simpa using hq.unique hp

/-- Finite sums commute with every ordered mixed insertion. The
smoothness input is on the original summands. -/
theorem renormalizedDirectionalInsertions_finsetSum {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset I) (F : I → E → ℂ) (hF : ∀ i ∈ s, ContDiff ℝ ∞ (F i))
    (vs : List E) :
    renormalizedDirectionalInsertions (fun x => ∑ i ∈ s, F i x) vs =
      fun x => ∑ i ∈ s, renormalizedDirectionalInsertions (F i) vs x := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      funext x
      simp only [renormalizedDirectionalInsertions, ih]
      rw [fderiv_fun_sum (fun i hi =>
        ((renormalizedDirectionalInsertions_smooth (F i) (hF i hi) vs).differentiable
          (by simp)).differentiableAt)]
      simp

/-- Appending an innermost direction is exact, without commuting any
derivatives. This fixes the ordering convention in mixed column jets. -/
theorem renormalizedDirectionalInsertions_append_singleton {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℂ) (vs : List E) (v : E) :
    renormalizedDirectionalInsertions F (vs ++ [v]) =
      renormalizedDirectionalInsertions (fun x => fderiv ℝ F x v) vs := by
  induction vs with
  | nil => rfl
  | cons u vs ih => simp only [List.cons_append, renormalizedDirectionalInsertions, ih]

/-- Each column keeps its OWN ordered list of mixed spatial directions.
The entries are actual derivatives of the original shell entries. -/
@[expose] noncomputable def renormalizedMixedColumnJet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (A : E → Matrix (Fin n) (Fin n) ℂ) (order : Fin n → List E) (x : E) :
    Matrix (Fin n) (Fin n) ℂ := fun i j =>
  renormalizedDirectionalInsertions (fun y => A y i j) (order j) x

/-- Ordered choices of differentiated columns, including repeated
columns. The reverse in the transport theorem below is intentional:
columns are differentiated in chronological, innermost-first order. -/
@[expose] noncomputable def renormalizedMixedDeterminantJet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (A : E → Matrix (Fin n) (Fin n) ℂ) : (Fin n → List E) → List E → E → ℂ
  | order, [], x => (renormalizedMixedColumnJet A order x).det
  | order, v :: vs, x => ∑ j, renormalizedMixedDeterminantJet A
      (Function.update order j (v :: order j)) vs x

/-- Every column mark is a derivative of the actual coupled determinant.
This is a mixed-direction identity, rather than a diagonal real-path
bound. No interchange of spatial infinite sums is used in this finite
Leibniz expansion. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedMixedDeterminantJet_eq_insertions {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (A : E → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j))
    (order : Fin n → List E) (vs : List E) :
    renormalizedDirectionalInsertions
      (fun x => (renormalizedMixedColumnJet A order x).det) vs.reverse =
        renormalizedMixedDeterminantJet A order vs := by
  classical
  induction vs generalizing order with
  | nil => rfl
  | cons v vs ih =>
      rw [List.reverse_cons, renormalizedDirectionalInsertions_append_singleton]
      have hs (o : Fin n → List E) (i j : Fin n) :
          ContDiff ℝ ∞ (fun x => renormalizedMixedColumnJet A o x i j) :=
        renormalizedDirectionalInsertions_smooth _ (hA i j) (o j)
      have he : (fun x => fderiv ℝ
          (fun y => (renormalizedMixedColumnJet A order y).det) x v) =
          fun x => ∑ j, (renormalizedMixedColumnJet A
            (Function.update order j (v :: order j)) x).det := by
        funext x
        rw [renormalizedDeterminant_fderiv_apply _ (hs order)]
        unfold shortMemoryDeterminantVariation
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        ext i l
        by_cases hl : l = j
        · subst l
          simp [Matrix.updateCol_apply, renormalizedMixedColumnJet,
            renormalizedDirectionalInsertions]
        · simp [Matrix.updateCol_apply, renormalizedMixedColumnJet, hl]
      rw [he, renormalizedDirectionalInsertions_finsetSum _ _
        (fun j _ => renormalizedDeterminant_smooth _ (hs _))]
      funext x
      simp only [renormalizedMixedDeterminantJet]
      exact Finset.sum_congr rfl (fun j _ => congrFun (ih _) x)

/-- Product of the spatial direction norms in one column. -/
@[expose] noncomputable def renormalizedDirectionMass {E : Type*}
    [NormedAddCommGroup E] (vs : List E) : ℝ :=
  (vs.map (fun v => ‖v‖)).prod

theorem renormalizedDirectionMass_nonneg {E : Type*} [NormedAddCommGroup E]
    (vs : List E) : 0 ≤ renormalizedDirectionMass vs := by
  apply List.prod_nonneg
  intro y hy
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
  exact norm_nonneg v

/-- Gram minors pay only the marked columns, with their individual
direction products. In particular the loss is polynomial in the residual
degree for a fixed derivative order, rather than n!. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedMixedColumnJet_det_bound {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (hn : 1 ≤ n) (A : E → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, ContDiff ℝ ∞ (fun y => A y i j))
    (x : E) (left right : Fin n → H) (b : ℝ) (hb : 1 ≤ b) (d : ℕ)
    (hl : ∀ i, ‖left i‖ ≤ 1) (hr : ∀ j, ‖right j‖ ≤ 1)
    (hzero : ∀ i j, A x i j = inner ℂ (left i) (right j))
    (hentry : ∀ k, 0 < k → k ≤ d → ∀ i j,
      ‖iteratedFDeriv ℝ k (fun y => A y i j) x‖ ≤ b)
    (order : Fin n → List E) (horder : (∑ j, (order j).length) ≤ d) :
    ‖(renormalizedMixedColumnJet A order x).det‖ ≤
      ((n : ℝ) * b) ^ d * ∏ j, renormalizedDirectionMass (order j) := by
  classical
  let S := Finset.univ.filter (fun j => order j ≠ [])
  have hnb : 1 ≤ (n : ℝ) * b := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hcard : S.card ≤ ∑ j, (order j).length := by
    calc
      S.card = ∑ _j ∈ S, 1 := by simp
      _ ≤ ∑ j ∈ S, (order j).length := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        exact List.length_pos_iff.mpr hj'
      _ ≤ ∑ j, (order j).length := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hmarked (i j : Fin n) (hj : j ∈ S) :
      ‖renormalizedMixedColumnJet A order x i j‖ ≤
        b * renormalizedDirectionMass (order j) := by
    have hp : 0 < (order j).length :=
      List.length_pos_iff.mpr (Finset.mem_filter.mp hj).2
    have ho : (order j).length ≤ d :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans horder
    have hh := renormalizedDirectionalInsertions_jet_bound
      (fun y => A y i j) (hA i j) (order j) 0 x
    simp only [norm_iteratedFDeriv_zero] at hh
    rw [Nat.zero_add] at hh
    have hh' : ‖renormalizedMixedColumnJet A order x i j‖ ≤
        renormalizedDirectionMass (order j) *
          ‖iteratedFDeriv ℝ (order j).length (fun y => A y i j) x‖ := by
      simpa [renormalizedMixedColumnJet, renormalizedDirectionMass] using hh
    exact hh'.trans ((mul_le_mul_of_nonneg_left (hentry _ hp ho i j)
      (renormalizedDirectionMass_nonneg (order j))).trans_eq (mul_comm _ _))
  have hgram (i j : Fin n) (hj : j ∉ S) :
      renormalizedMixedColumnJet A order x i j = inner ℂ (left i) (right j) := by
    have hz : order j = [] := by simpa [S] using hj
    simpa [renormalizedMixedColumnJet, hz, renormalizedDirectionalInsertions] using hzero i j
  have hprod : (∏ j ∈ S, renormalizedDirectionMass (order j)) =
      ∏ j, renormalizedDirectionMass (order j) := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : order j = [] := by simpa [S] using hj
    simp [hz, renormalizedDirectionMass]
  have he := renormalizedMarkedGram_variable_bound n
    (renormalizedMixedColumnJet A order x) left right S
    (fun j => b * renormalizedDirectionMass (order j))
    (fun j => mul_nonneg (by linarith) (renormalizedDirectionMass_nonneg _))
    hl hr hmarked hgram
  rw [Finset.prod_mul_distrib, Finset.prod_const, hprod] at he
  calc
    _ ≤ (n.descFactorial S.card : ℝ) *
        (b ^ S.card * ∏ j, renormalizedDirectionMass (order j)) := he
    _ ≤ (n : ℝ) ^ S.card *
        (b ^ S.card * ∏ j, renormalizedDirectionMass (order j)) := by
      apply mul_le_mul_of_nonneg_right _
        (mul_nonneg (pow_nonneg (by linarith) _)
          (Finset.prod_nonneg (fun j _ => renormalizedDirectionMass_nonneg _)))
      exact_mod_cast Nat.descFactorial_le_pow n S.card
    _ = ((n : ℝ) * b) ^ S.card * ∏ j, renormalizedDirectionMass (order j) := by
      rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hnb (hcard.trans horder))
      (Finset.prod_nonneg (fun j _ => renormalizedDirectionMass_nonneg _))

/-- Every mixed column choice is bounded with ALL direction norms kept.
There is no restriction that the directions be equal. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedMixedDeterminantJet_bound {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (hn : 1 ≤ n) (A : E → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, ContDiff ℝ ∞ (fun y => A y i j))
    (x : E) (left right : Fin n → H) (b : ℝ) (hb : 1 ≤ b) (d : ℕ)
    (hl : ∀ i, ‖left i‖ ≤ 1) (hr : ∀ j, ‖right j‖ ≤ 1)
    (hzero : ∀ i j, A x i j = inner ℂ (left i) (right j))
    (hentry : ∀ k, 0 < k → k ≤ d → ∀ i j,
      ‖iteratedFDeriv ℝ k (fun y => A y i j) x‖ ≤ b)
    (order : Fin n → List E) (vs : List E)
    (horder : (∑ j, (order j).length) + vs.length ≤ d) :
    ‖renormalizedMixedDeterminantJet A order vs x‖ ≤
      (n : ℝ) ^ vs.length * ((n : ℝ) * b) ^ d *
        (∏ j, renormalizedDirectionMass (order j)) * renormalizedDirectionMass vs := by
  classical
  induction vs generalizing order with
  | nil =>
      simpa [renormalizedMixedDeterminantJet, renormalizedDirectionMass] using
        renormalizedMixedColumnJet_det_bound n hn A hA x left right b hb d
          hl hr hzero hentry order (by simpa using horder)
  | cons v vs ih =>
      have hlen (j : Fin n) :
          (∑ l, (Function.update order j (v :: order j) l).length) =
            (∑ l, (order l).length) + 1 := by
        have he : (fun l => (Function.update order j (v :: order j) l).length) =
            Function.update (fun l => (order l).length) j ((order j).length + 1) := by
          funext l
          by_cases hlj : l = j <;> simp [hlj]
        rw [he]
        exact renormalizedColumnOrder_sum_update (fun l => (order l).length) j
      have hmass (j : Fin n) :
          (∏ l, renormalizedDirectionMass (Function.update order j (v :: order j) l)) =
            ‖v‖ * ∏ l, renormalizedDirectionMass (order l) := by
        have he : (fun l => renormalizedDirectionMass
            (Function.update order j (v :: order j) l)) =
            Function.update (fun l => renormalizedDirectionMass (order l)) j
              (‖v‖ * renormalizedDirectionMass (order j)) := by
          funext l
          by_cases hlj : l = j <;> simp [hlj, renormalizedDirectionMass]
        rw [he, Finset.prod_update_of_mem (Finset.mem_univ j),
          Finset.sdiff_singleton_eq_erase, mul_assoc]
        congr 1
        exact Finset.mul_prod_erase _ (fun l => renormalizedDirectionMass (order l))
          (Finset.mem_univ j)
      calc
        _ ≤ ∑ j, ‖renormalizedMixedDeterminantJet A
            (Function.update order j (v :: order j)) vs x‖ := norm_sum_le _ _
        _ ≤ ∑ j, (n : ℝ) ^ vs.length * ((n : ℝ) * b) ^ d *
            (‖v‖ * ∏ l, renormalizedDirectionMass (order l)) * renormalizedDirectionMass vs := by
          apply Finset.sum_le_sum
          intro j _
          have hh := ih (Function.update order j (v :: order j)) (by
            rw [hlen]
            simp only [List.length_cons] at horder
            omega)
          simpa only [hmass] using hh
        _ = _ := by
          simp only [List.length_cons, renormalizedDirectionMass, List.map_cons, List.prod_cons,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
          ring

/-- A list of actual directional insertions is the corresponding
evaluation of the full Fréchet derivative. -/
theorem renormalizedDirectionalInsertions_ofFn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℂ) (hF : ContDiff ℝ ∞ F) (r : ℕ) (v : Fin r → E) (x : E) :
    renormalizedDirectionalInsertions F (List.ofFn v) x = iteratedFDeriv ℝ r F x v := by
  induction r generalizing x with
  | zero => simp [renormalizedDirectionalInsertions, iteratedFDeriv_zero_apply]
  | succ r ih =>
      rw [List.ofFn_succ]
      change fderiv ℝ (renormalizedDirectionalInsertions F (List.ofFn (Fin.tail v))) x (v 0) = _
      have he : renormalizedDirectionalInsertions F (List.ofFn (Fin.tail v)) =
          fun y => iteratedFDeriv ℝ r F y (Fin.tail v) := funext (fun y => ih _ y)
      rw [he]
      have hfinite : (r : ℕ∞ω) < ∞ := by
        exact_mod_cast (WithTop.coe_lt_top r : (r : ℕ∞) < ⊤)
      exact (hF.contDiffAt.differentiableAt_iteratedFDeriv hfinite
        |>.iteratedFDeriv_succ_apply_left').symm

/-- Full operator-norm determinant jets from entrywise Fréchet jets and
ONLY the zero-order Gram representation. This is the missing promotion
from the real-path estimate to arbitrary mixed Wick insertions; the
unmarked residual degree is not paid by a factorial. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedDeterminant_iteratedFDeriv_bound {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (hn : 1 ≤ n) (A : E → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, ContDiff ℝ ∞ (fun y => A y i j))
    (r : ℕ) (x : E) (left right : Fin n → H) (b : ℝ) (hb : 1 ≤ b)
    (hl : ∀ i, ‖left i‖ ≤ 1) (hr : ∀ j, ‖right j‖ ≤ 1)
    (hzero : ∀ i j, A x i j = inner ℂ (left i) (right j))
    (hentry : ∀ k, 0 < k → k ≤ r → ∀ i j,
      ‖iteratedFDeriv ℝ k (fun y => A y i j) x‖ ≤ b) :
    ‖iteratedFDeriv ℝ r (fun y => (A y).det) x‖ ≤
      (n : ℝ) ^ r * ((n : ℝ) * b) ^ r := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [← renormalizedDirectionalInsertions_ofFn _ (renormalizedDeterminant_smooth A hA)]
  have ht := congrFun (renormalizedMixedDeterminantJet_eq_insertions A hA
    (fun _ => []) (List.ofFn v).reverse) x
  have he (y : E) : renormalizedMixedColumnJet A (fun _ => []) y = A y := by
    ext i j
    rfl
  simp only [List.reverse_reverse] at ht
  simp_rw [he] at ht
  rw [ht]
  have hh := renormalizedMixedDeterminantJet_bound n hn A hA x left right b hb r
    hl hr hzero hentry (fun _ => []) (List.ofFn v).reverse (by simp)
  simpa [renormalizedDirectionMass, List.map_reverse, List.prod_reverse,
    List.map_ofFn, List.prod_ofFn] using hh

/-- The full mixed determinant estimate retains one shell-scale factor
per derivative. Dilation is used only in the proof; the statement is
about the original matrix and its actual Fréchet jets. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedDeterminant_iteratedFDeriv_scaled_bound {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (hn : 1 ≤ n) (A : E → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, ContDiff ℝ ∞ (fun y => A y i j))
    (s : ℝ) (hs : 0 < s) (r : ℕ) (x : E)
    (left right : Fin n → H) (b : ℝ) (hb : 1 ≤ b)
    (hl : ∀ i, ‖left i‖ ≤ 1) (hr : ∀ j, ‖right j‖ ≤ 1)
    (hzero : ∀ i j, A x i j = inner ℂ (left i) (right j))
    (hentry : ∀ k, 0 < k → k ≤ r → ∀ i j,
      ‖iteratedFDeriv ℝ k (fun y => A y i j) x‖ ≤ s ^ k * b) :
    ‖iteratedFDeriv ℝ r (fun y => (A y).det) x‖ ≤
      s ^ r * ((n : ℝ) ^ r * ((n : ℝ) * b) ^ r) := by
  let B : E → Matrix (Fin n) (Fin n) ℂ := fun y => A (s⁻¹ • y)
  have hB (i j : Fin n) : ContDiff ℝ ∞ (fun y => B y i j) :=
    (hA i j).comp (contDiff_const.smul contDiff_id)
  have hxx : s⁻¹ • (s • x) = x := inv_smul_smul₀ hs.ne' x
  have hBentry k (hk : 0 < k) (hkr : k ≤ r) (i j : Fin n) :
      ‖iteratedFDeriv ℝ k (fun y => B y i j) (s • x)‖ ≤ b := by
    have he := congrFun (iteratedFDeriv_comp_const_smul s⁻¹
      ((hA i j).of_le (by simp : (k : ℕ∞ω) ≤ ∞))) (s • x)
    change ‖iteratedFDeriv ℝ k (fun y => A (s⁻¹ • y) i j) (s • x)‖ ≤ b
    rw [he, hxx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs.le) _)]
    calc
      _ ≤ (s⁻¹) ^ k * (s ^ k * b) := mul_le_mul_of_nonneg_left
        (hentry k hk hkr i j) (pow_nonneg (inv_nonneg.mpr hs.le) _)
      _ = b := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs.ne', one_pow, one_mul]
  have hh := renormalizedDeterminant_iteratedFDeriv_bound n hn B hB r (s • x)
    left right b hb hl hr (fun i j => by simpa [B, hxx] using hzero i j) hBentry
  have he := congrFun (iteratedFDeriv_comp_const_smul s⁻¹
    ((renormalizedDeterminant_smooth A hA).of_le (by simp : (r : ℕ∞ω) ≤ ∞))) (s • x)
  change ‖iteratedFDeriv ℝ r (fun y => (A (s⁻¹ • y)).det) (s • x)‖ ≤ _ at hh
  rw [he, hxx, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs.le) _)] at hh
  calc
    _ = s ^ r * ((s⁻¹) ^ r * ‖iteratedFDeriv ℝ r (fun y => (A y).det) x‖) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)

/-- Ordered integral realization of R at every output arity. The two
relevant/marginal branches are their actual Taylor integrals; in the
other label classes R is the identity. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
@[expose] noncomputable def renormalizedTestRemainderIntegral :
    (n : ℕ) → (Fin n → Fin 4) → RenormalizedTest n → RenormalizedTest n
  | 2, α, F => if InfraredQuadraticLabels α then fun x =>
      ∫ t in (0 : ℝ)..1, (1 - t) • renormalizedDirectionalInsertions F
        [x - renormalizedCollapsed x, x - renormalizedCollapsed x]
        (renormalizedTaylorPath x t) else F
  | 4, α, F => if Function.Injective α then fun x =>
      ∫ t in (0 : ℝ)..1, renormalizedDirectionalInsertions F
        [x - renormalizedCollapsed x] (renormalizedTaylorPath x t) else F
  | _, _, F => F

/-- Exact pointwise conversion to insertion integrals in ALL label
classes. This is used at a child BEFORE applying Tonelli; it does not
assert any interchange for a divergent spatial sum. -/
theorem renormalizedTestRemainder_eq_integral (n : ℕ) (α : Fin n → Fin 4)
    (F : RenormalizedTest n) (hF : ContDiff ℝ ∞ F) :
    renormalizedTestRemainder n α F = renormalizedTestRemainderIntegral n α F := by
  rcases n with (_ | (_ | (_ | (_ | (_ | n)))))
  · funext x; change F x - 0 = F x; exact sub_zero _
  · funext x; change F x - 0 = F x; exact sub_zero _
  · by_cases hα : InfraredQuadraticLabels α
    · funext x
      simpa only [renormalizedTestRemainderIntegral, hα, ite_true] using
        renormalizedQuadraticRemainder_eq_insertion_integral α hα F hF x
    · funext x
      rw [renormalizedTestRemainderIntegral, if_neg hα]
      rw [renormalizedTestRemainder, renormalizedTestLocalization, if_neg hα]
      exact sub_zero _
  · funext x; change F x - 0 = F x; exact sub_zero _
  · by_cases hα : Function.Injective α
    · funext x
      simpa only [renormalizedTestRemainderIntegral, hα, ite_true] using
        renormalizedQuarticRemainder_eq_insertion_integral α hα F hF x
    · funext x
      rw [renormalizedTestRemainderIntegral, if_neg hα]
      rw [renormalizedTestRemainder, renormalizedTestLocalization, if_neg hα]
      exact sub_zero _
  · funext x; change F x - 0 = F x; exact sub_zero _

/-- Smoothness needed at the actual child slices of a tensor fold.
This is a helper predicate, NOT a hypothesis of the short-memory node.
It records precisely the derivative/sum regularity which the absolute
mixed-jet estimates must discharge for recursively evaluated children. -/
@[expose] def RenormalizedTensorSmoothTails {s : ℕ} (degree : Fin s → ℕ)
    (child : (i : Fin s) → (RenormalizedTest (degree i) → ℂ))
    (F : ((i : Fin s) → RenormalizedPositions (degree i)) → ℂ) : List (Fin s) → Prop
  | [] => True
  | i :: l => RenormalizedTensorSmoothTails degree child F l ∧
      ∀ x, ContDiff ℝ ∞ (fun y =>
        (l.foldr (fun j rest z => child j (fun w => rest (Function.update z j w))) F)
          (Function.update x i y))

/-- Structural transport of an actual nested tensor fold. Child
identities are needed only on its smooth slices, not on arbitrary tests.
The induction retains the whole coupled Wick test and evaluation order.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedTensor_fold_eq_of_smoothChildIdentity {s : ℕ}
    (degree : Fin s → ℕ)
    (child inserted : (i : Fin s) → (RenormalizedTest (degree i) → ℂ))
    (hchild : ∀ i F, ContDiff ℝ ∞ F → child i F = inserted i F)
    (F : ((i : Fin s) → RenormalizedPositions (degree i)) → ℂ)
    (l : List (Fin s)) (hF : RenormalizedTensorSmoothTails degree child F l) :
    l.foldr (fun i rest x => child i (fun y => rest (Function.update x i y))) F =
      l.foldr (fun i rest x => inserted i (fun y => rest (Function.update x i y))) F := by
  induction l with
  | nil => rfl
  | cons i l ih =>
      funext x
      change child i _ = inserted i _
      rw [hchild i _ (hF.2 x)]
      rw [ih hF.1]

/-- Initial-kernel children with their actual R evaluations become
nested insertion-integral children. No sum/integral interchange is hidden
in this identity: the fold stays nested in its original order. Absolute
convergence and a subsequent joint Tonelli step remain separate checks.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedTensorEvaluation_remainders_eq_insertionIntegrals {s : ℕ}
    (degree : Fin s → ℕ) (α : (i : Fin s) → Fin (degree i) → Fin 4)
    {Y : Fin s → Type*} (K : (i : Fin s) → Y i → ℂ)
    (position : (i : Fin s) → Y i → RenormalizedPositions (degree i))
    (F : ((i : Fin s) → RenormalizedPositions (degree i)) → ℂ)
    (hF : RenormalizedTensorSmoothTails degree
      (fun i test => ∑' y, K i y * renormalizedTestRemainder (degree i) (α i) test (position i y))
      F (List.finRange s)) :
    renormalizedTensorEvaluation degree
      (fun i test => ∑' y, K i y * renormalizedTestRemainder (degree i) (α i) test (position i y)) F =
    renormalizedTensorEvaluation degree
      (fun i test => ∑' y, K i y * renormalizedTestRemainderIntegral (degree i) (α i) test
        (position i y)) F := by
  unfold renormalizedTensorEvaluation
  rw [renormalizedTensor_fold_eq_of_smoothChildIdentity degree _ _ (fun i G hG => by
    rw [renormalizedTestRemainder_eq_integral _ _ G hG]) F _ hF]

/-- Pointwise raw jets permit spatial weights depending on the remaining
free test positions. Only the factor jets at x enter this finite
Leibniz estimate. Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedWickProduct_pointwise_rawJet_bound {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (f : I → E → ℂ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (b : I → ℕ → ℝ) (w : I → ℝ) (r : ℕ) (x : E)
    (hjet : ∀ i k, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ b i k * w i)
    (z : ℂ) (branches : ℕ) :
    ‖iteratedFDeriv ℝ r
      (fun y => z * (Nat.factorial branches : ℂ)⁻¹ * ∏ i, f i y) x‖ ≤
      (‖z‖ * (Nat.factorial branches : ℝ)⁻¹ * renormalizedWickJetChannels b r) *
        ∏ i, w i := by
  classical
  have hs : ContDiff ℝ ∞ (fun y => ∏ i, f i y) := contDiff_prod (fun i _ => hf i)
  have he := iteratedFDeriv_const_smul_apply'
    (𝕜 := ℝ) (a := z * (Nat.factorial branches : ℂ)⁻¹)
    ((hs.of_le (by simp : (r : ℕ∞ω) ≤ ∞)).contDiffAt (x := x))
  simp only [smul_eq_mul] at he
  rw [he, norm_smul, norm_mul, norm_inv, Complex.norm_natCast]
  have hp : ‖iteratedFDeriv ℝ r (fun y => ∏ i, f i y) x‖ ≤
      renormalizedWickJetChannels b r * ∏ i, w i := by
    apply (norm_iteratedFDeriv_prod_le (𝕜 := ℝ)
      (fun i _ => hf i) (x := x) (n := r) (by simp)).trans
    unfold renormalizedWickJetChannels
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p _
    have hh := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => norm_nonneg (iteratedFDeriv ℝ ((p : Multiset I).count i) (f i) x))
      (fun i _ => hjet i ((p : Multiset I).count i))
    have hh' := mul_le_mul_of_nonneg_left hh
      (Nat.cast_nonneg (α := ℝ) (p : Multiset I).countPerms)
    simpa only [Finset.prod_mul_distrib, mul_assoc] using hh'
  exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring)

/-- Raw coupled Wick integrands: determinant jets are DERIVED from the
entry jets and Gram bound, and Leibniz distributes the derivatives over
the actual remaining shell/child/test factors. The finite channel sum
retains both repeated marks and the exact vertex factorial. There is no
raw-integrand or post-insertion bound among the hypotheses.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedWickIntegrand_rawJet_bound {E H I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (hn : 1 ≤ n) (A : E → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, ContDiff ℝ ∞ (fun y => A y i j))
    (s : ℝ) (hs : 0 < s) (x : E) (left right : Fin n → H)
    (B : ℕ → ℝ) (hB : ∀ d, 1 ≤ B d)
    (hl : ∀ i, ‖left i‖ ≤ 1) (hr : ∀ j, ‖right j‖ ≤ 1)
    (hzero : ∀ i j, A x i j = inner ℂ (left i) (right j))
    (hentry : ∀ d k, 0 < k → k ≤ d → ∀ i j,
      ‖iteratedFDeriv ℝ k (fun y => A y i j) x‖ ≤ s ^ k * B d)
    (f : I → E → ℂ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (c : I → ℕ → ℝ) (w : I → ℝ)
    (hfactor : ∀ i k, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ c i k * w i)
    (z : ℂ) (branches r : ℕ) :
    ‖iteratedFDeriv ℝ r
      (fun y => z * (Nat.factorial branches : ℂ)⁻¹ * ((A y).det * ∏ i, f i y)) x‖ ≤
      (‖z‖ * (Nat.factorial branches : ℝ)⁻¹ *
        renormalizedWickJetChannels (fun (j : Option I) k => match j with
          | none => s ^ k * ((n : ℝ) ^ k * ((n : ℝ) * B k) ^ k)
          | some i => c i k) r) * ∏ i, w i := by
  let g : Option I → E → ℂ := fun j => match j with
    | none => fun y => (A y).det
    | some i => f i
  let a : Option I → ℕ → ℝ := fun j k => match j with
    | none => s ^ k * ((n : ℝ) ^ k * ((n : ℝ) * B k) ^ k)
    | some i => c i k
  let mass : Option I → ℝ := fun j => match j with
    | none => 1
    | some i => w i
  have hg : ∀ j, ContDiff ℝ ∞ (g j) := by
    intro j
    cases j with
    | none => exact renormalizedDeterminant_smooth A hA
    | some i => exact hf i
  have hj : ∀ j k, ‖iteratedFDeriv ℝ k (g j) x‖ ≤ a j k * mass j := by
    intro j k
    cases j with
    | none =>
        simpa only [g, a, mass, mul_one] using
          renormalizedDeterminant_iteratedFDeriv_scaled_bound n hn A hA s hs k x
            left right (B k) (hB k) hl hr hzero (hentry k)
    | some i => exact hfactor i k
  have hh := renormalizedWickProduct_pointwise_rawJet_bound g hg a mass r x hj z branches
  simpa only [g, a, mass, Fintype.prod_option, one_mul] using hh

end TiltedIsing.Impl.RG

/-!
## Statements (helpers; not the source node)

The following are the verbatim Lean statements of the three main helpers, followed by clause correspondences.

```lean
theorem renormalizedWickIntegrand_rawJet_bound {E H I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (hn : 1 ≤ n) (A : E → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, ContDiff ℝ ∞ (fun y => A y i j))
    (s : ℝ) (hs : 0 < s) (x : E) (left right : Fin n → H)
    (B : ℕ → ℝ) (hB : ∀ d, 1 ≤ B d)
    (hl : ∀ i, ‖left i‖ ≤ 1) (hr : ∀ j, ‖right j‖ ≤ 1)
    (hzero : ∀ i j, A x i j = inner ℂ (left i) (right j))
    (hentry : ∀ d k, 0 < k → k ≤ d → ∀ i j,
      ‖iteratedFDeriv ℝ k (fun y => A y i j) x‖ ≤ s ^ k * B d)
    (f : I → E → ℂ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (c : I → ℕ → ℝ) (w : I → ℝ)
    (hfactor : ∀ i k, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ c i k * w i)
    (z : ℂ) (branches r : ℕ) :
    ‖iteratedFDeriv ℝ r
      (fun y => z * (Nat.factorial branches : ℂ)⁻¹ * ((A y).det * ∏ i, f i y)) x‖ ≤
      (‖z‖ * (Nat.factorial branches : ℝ)⁻¹ *
        renormalizedWickJetChannels (fun (j : Option I) k => match j with
          | none => s ^ k * ((n : ℝ) ^ k * ((n : ℝ) * B k) ^ k)
          | some i => c i k) r) * ∏ i, w i
```

* Original coupled product: the left side contains the actual matrix
  determinant and the actual factors f, differentiated in the full space E.
* Gram input: hzero, hl, hr; no differentiated Gram factorization is assumed.
* Shell derivatives: hentry, with the factor s^k; hB fixes their positive bounds.
* Child/spanning-line/external-test jets: hfactor, separately for each factor.
* Exact finite channels: Option I reserves none for the determinant and
  some i for factor i; countPerms retains all Leibniz multiplicities.
* Vertex normalization: branches! on both sides; child factorials remain in w.
* The displayed estimate is DERIVED, not supplied as a raw-integrand premise.

```lean
theorem renormalizedDeterminant_iteratedFDeriv_scaled_bound {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (hn : 1 ≤ n) (A : E → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, ContDiff ℝ ∞ (fun y => A y i j))
    (s : ℝ) (hs : 0 < s) (r : ℕ) (x : E)
    (left right : Fin n → H) (b : ℝ) (hb : 1 ≤ b)
    (hl : ∀ i, ‖left i‖ ≤ 1) (hr : ∀ j, ‖right j‖ ≤ 1)
    (hzero : ∀ i j, A x i j = inner ℂ (left i) (right j))
    (hentry : ∀ k, 0 < k → k ≤ r → ∀ i j,
      ‖iteratedFDeriv ℝ k (fun y => A y i j) x‖ ≤ s ^ k * b) :
    ‖iteratedFDeriv ℝ r (fun y => (A y).det) x‖ ≤
      s ^ r * ((n : ℝ) ^ r * ((n : ℝ) * b) ^ r)
```

* Every residual degree n >= 1: n and hn, before r, x and the Gram vectors.
* Original entries and every mixed ordering: hentry uses full Frechet norms.
* Only undifferentiated Gram data: hzero, hl and hr.
* One shell-scale factor per derivative: s^r in the conclusion.
* Residual-degree cost: n^r (n b)^r, with no n! loss.

```lean
theorem renormalizedTensorEvaluation_remainders_eq_insertionIntegrals {s : ℕ}
    (degree : Fin s → ℕ) (α : (i : Fin s) → Fin (degree i) → Fin 4)
    {Y : Fin s → Type*} (K : (i : Fin s) → Y i → ℂ)
    (position : (i : Fin s) → Y i → RenormalizedPositions (degree i))
    (F : ((i : Fin s) → RenormalizedPositions (degree i)) → ℂ)
    (hF : RenormalizedTensorSmoothTails degree
      (fun i test => ∑' y, K i y * renormalizedTestRemainder (degree i) (α i) test (position i y))
      F (List.finRange s)) :
    renormalizedTensorEvaluation degree
      (fun i test => ∑' y, K i y * renormalizedTestRemainder (degree i) (α i) test (position i y)) F =
    renormalizedTensorEvaluation degree
      (fun i test => ∑' y, K i y * renormalizedTestRemainderIntegral (degree i) (α i) test
        (position i y)) F
```

* Original child evaluation: the left side retains K, position and actual R.
* Integral realization of each R: the right side uses the exact ordered
  quadratic/quartic insertion integrals, and identity in other classes.
* Actual fold order and full coupled test: renormalizedTensorEvaluation and F.
* Smooth-tail regularity is EXPLICIT in hF; this is a conditional helper,
  not a completed short-memory node or a proved whole-tree transport.
* Neither side reorders a spatial sum and a Taylor integral.

## Exact remaining recursive obligation

The raw finite Wick-product inequality and the mixed determinant jets
are now proved above. Applying them to the recursively selected child
functionals still requires the factor budgets to be transported through
the ACTUAL tensor fold. Specifically, for every suffix l of the child
list and free child i, let

  T_l(x) = l.foldr (fun j rest z => child j
    (fun y => rest (Function.update z j y))) F x,

where child j is renormalizedTreeFunctional V0 H (childTree j) with its
actual flags. One must derive the weighted all-order bound

  ‖D^d (fun y => T_l(Function.update x i y)) z‖
    <= (sum over Wick channels of c_d / branches!
          * product child weighted masses * product shell-row masses) * W(z).

The common majorants must be summable in all spatial indices and uniform
on compact Taylor-parameter sets. This supplies BOTH the hF smooth-tail
premise above and the actual joint envelope required by insertedSeries.
It has NOT been proved for these recursive child functionals. Hence
hvertex, the unconditional weighted comparison and the source node are
not claimed.

Scale bookkeeping: sum f_i=2q+n; shell/Gram costs give
sigma^(q-2(m-1)), child dimensions sigma^(2m-q-n/2), hence sigma^(2-n/2).
Localization moments retain product_i (t_i/sigma_i)^(r_i). Across gap d,
r(2)=2, r(4)=1, r(n)=0 for even n>=6; the required exponent is
(2-n/2-r(n)+loss*n)d. Summing the finite derivative channels with the
field-selection and child factorial reserves remains part of hvertex.
All #print checks above use only [propext, choice, Quot.sound].
-/
