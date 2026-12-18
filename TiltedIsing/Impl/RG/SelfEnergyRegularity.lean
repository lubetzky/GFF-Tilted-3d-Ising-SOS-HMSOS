-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepZeroSource
public import TiltedIsing.Impl.RG.BulkFirstStepNode
public import TiltedIsing.Impl.RG.FirstTreesGlobalConvergence
public import TiltedIsing.Impl.RG.InfraredCovarianceFourier
public import TiltedIsing.Impl.RG.RenormalizedTreeVertexEstimate
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Paired quadratic kernel and its Fourier symbol

Eq. (5.12) [`eq:self-energy-derivatives`]; the proof of Proposition 5.16 [`prop:infrared-input`]. The support below uses black label `0`
first and white label `1` second, matching `st:first-balance`. This file
records the actual zero-source first-step kernel, quantitative coordinate
moments and Fourier derivative series, and realness of the actual finite
replica cumulant. The termwise reality argument through the actual Berezin
cumulant series is in a module not included in this release.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
open scoped ComplexConjugate
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- The ordered black-at-zero, white-at-`y` quadratic support of the first-step
interaction (the proof of Proposition 5.16 [`prop:infrared-input`]). -/
@[expose] def firstStepSelfEnergyPairSupport (y : ℤ × ℤ) : Finset FieldOccurrence :=
  {(0, (0, 0)), (1, y)}

/-- The paired two-field coefficient of the actual canonical first-step
effective interaction, evaluated at the unit twist. The empty-source identity
identifies it with the zero-source mixed kernel (eq. (5.12) [`eq:self-energy-derivatives`]; the proof of Proposition 5.16 [`prop:infrared-input`]). -/
@[expose] noncomputable def firstStepSelfEnergyPairedKernel
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ}
    {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (sites : ℕ ≃ (ℤ × ℤ)) :
    (ℤ × ℤ) → ℂ := fun y =>
      firstTreeSourceEffectiveKernel Q L T D (fun _ => 1) ζ radius sites
        (firstStepSelfEnergyPairSupport y)

/-- Fourier series of a paired black-white two-field kernel, with the source
convention `e^{i k⋅y}` (Proposition 5.16 [`prop:infrared-input`]). -/
@[expose] noncomputable def pairedKernelFourierSymbol
    (w : (ℤ × ℤ) → ℂ) (k : ℝ × ℝ) : ℂ :=
  ∑' y : ℤ × ℤ, w y * Complex.exp
    (Complex.I * ((momentumPairing k ((y.1 : ℝ), (y.2 : ℝ)) : ℝ) : ℂ))

/-- A real paired kernel has the source conjugation symmetry
`Σ(-k)=overline{Σ(k)}`. -/
theorem pairedKernelFourierSymbol_conj_of_real
    (w : (ℤ × ℤ) → ℂ) (hreal : ∀ y, conj (w y) = w y)
    (k : ℝ × ℝ) :
    pairedKernelFourierSymbol w (-k) = conj (pairedKernelFourierSymbol w k) := by
  unfold pairedKernelFourierSymbol
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro y
  rw [map_mul, hreal]
  congr 1
  calc
    Complex.exp
        (Complex.I * ((momentumPairing (-k) ((y.1 : ℝ), (y.2 : ℝ)) : ℝ) : ℂ)) =
      Complex.exp (conj (Complex.I *
        ((momentumPairing k ((y.1 : ℝ), (y.2 : ℝ)) : ℝ) : ℂ))) := by
          congr 1
          simp [momentumPairing]
          ring
    _ = conj (Complex.exp (Complex.I *
        ((momentumPairing k ((y.1 : ℝ), (y.2 : ℝ)) : ℝ) : ℂ))) := by
          rw [← Complex.exp_conj]

/-- A one-coordinate slice of the paired Fourier series. -/
@[expose] noncomputable def pairedKernelFourierSlice
    (w : (ℤ × ℤ) → ℂ) (s t : ℝ) : ℂ :=
  pairedKernelFourierSymbol w (t, s)

/-- Termwise differentiation of the actual Fourier series in its first coordinate. The two
summability assumptions are exactly the zeroth and first spatial moments needed by the
`hasDerivAt_tsum` theorem (the proof of Proposition 5.16 [`prop:infrared-input`]). -/
theorem pairedKernelFourierSlice_hasDerivAt
    (w : (ℤ × ℤ) → ℂ) (s t : ℝ)
    (h₀ : Summable (fun y : ℤ × ℤ => ‖w y‖))
    (h₁ : Summable (fun y : ℤ × ℤ => ‖w y‖ * |(y.1 : ℝ)|)) :
    HasDerivAt (pairedKernelFourierSlice w s) (∑' y : ℤ × ℤ,
      w y * (Complex.exp (Complex.I *
        ((momentumPairing (t, s) ((y.1 : ℝ), (y.2 : ℝ)) : ℝ) : ℂ)) *
          (Complex.I * (y.1 : ℝ)))) t := by
  unfold pairedKernelFourierSlice pairedKernelFourierSymbol
  refine hasDerivAt_tsum
    (y₀ := t)
    (g := fun y u => w y * Complex.exp (Complex.I *
      ((momentumPairing (u, s) ((y.1 : ℝ), (y.2 : ℝ)) : ℝ) : ℂ)))
    (g' := fun y u => w y * (Complex.exp (Complex.I *
      ((momentumPairing (u, s) ((y.1 : ℝ), (y.2 : ℝ)) : ℝ) : ℂ)) *
        (Complex.I * (y.1 : ℝ)))) h₁ ?_ ?_ ?_ t
  · intro y u
    let q : ℝ × ℝ := ((y.1 : ℝ), (y.2 : ℝ))
    have hlinearReal : HasDerivAt (fun v : ℝ => momentumPairing (v, s) q) q.1 u := by
      simpa [momentumPairing, q] using
        (((hasDerivAt_id u).mul_const q.1).add_const (s * q.2))
    have hlinear : HasDerivAt
        (fun v : ℝ => ((momentumPairing (v, s) q : ℝ) : ℂ)) (q.1 : ℂ) u :=
      hlinearReal.ofReal_comp
    have harg : HasDerivAt
        (fun v : ℝ => Complex.I * ((momentumPairing (v, s) q : ℝ) : ℂ))
        (Complex.I * (q.1 : ℂ)) u := hlinear.const_mul Complex.I
    simpa [q, mul_assoc] using (harg.cexp).const_mul (w y)
  · intro y u
    let q : ℝ × ℝ := ((y.1 : ℝ), (y.2 : ℝ))
    have hnorm : ‖w y * (Complex.exp (Complex.I *
        ((momentumPairing (u, s) q : ℝ) : ℂ)) *
          (Complex.I * (y.1 : ℝ)))‖ = ‖w y‖ * |(y.1 : ℝ)| := by
      simp [Complex.norm_exp_I_mul_ofReal, Complex.norm_real]
    rw [hnorm]
  · apply h₀.of_norm_bounded
    intro y
    simp only [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    exact le_rfl

/-- The Fourier summand after `m` differentiations in the first coordinate. -/
@[expose] noncomputable def pairedKernelFourierSliceDerivativeTerm
    (w : (ℤ × ℤ) → ℂ) (s : ℝ) (m : ℕ) (y : ℤ × ℤ) (t : ℝ) : ℂ :=
  w y * (Complex.I * (y.1 : ℝ)) ^ m * Complex.exp (Complex.I *
    ((momentumPairing (t, s) ((y.1 : ℝ), (y.2 : ℝ)) : ℝ) : ℂ))

/-- Termwise differentiation of every order of a one-coordinate Fourier slice. The hypotheses
are the `m`th and `(m+1)`st absolute spatial moments; the exponential anchored norm supplies all
of them at the fixed cutoff (the proof of Proposition 5.16 [`prop:infrared-input`]). -/
theorem pairedKernelFourierSliceDerivativeSeries_hasDerivAt
    (w : (ℤ × ℤ) → ℂ) (s t : ℝ) (m : ℕ)
    (hₘ : Summable (fun y : ℤ × ℤ => ‖w y‖ * |(y.1 : ℝ)| ^ m))
    (hₘ₁ : Summable (fun y : ℤ × ℤ => ‖w y‖ * |(y.1 : ℝ)| ^ (m + 1))) :
    HasDerivAt (fun u => ∑' y : ℤ × ℤ,
      pairedKernelFourierSliceDerivativeTerm w s m y u)
      (∑' y : ℤ × ℤ, pairedKernelFourierSliceDerivativeTerm w s (m + 1) y t) t := by
  refine hasDerivAt_tsum
    (y₀ := t)
    (g := fun y u => pairedKernelFourierSliceDerivativeTerm w s m y u)
    (g' := fun y u => pairedKernelFourierSliceDerivativeTerm w s (m + 1) y u)
    hₘ₁ ?_ ?_ ?_ t
  · intro y u
    let q : ℝ × ℝ := ((y.1 : ℝ), (y.2 : ℝ))
    have hlinearReal : HasDerivAt (fun v : ℝ => momentumPairing (v, s) q) q.1 u := by
      simpa [momentumPairing, q] using
        (((hasDerivAt_id u).mul_const q.1).add_const (s * q.2))
    have hlinear : HasDerivAt
        (fun v : ℝ => ((momentumPairing (v, s) q : ℝ) : ℂ)) (q.1 : ℂ) u :=
      hlinearReal.ofReal_comp
    have harg : HasDerivAt
        (fun v : ℝ => Complex.I * ((momentumPairing (v, s) q : ℝ) : ℂ))
        (Complex.I * (q.1 : ℂ)) u := hlinear.const_mul Complex.I
    let a := w y * (Complex.I * (y.1 : ℝ)) ^ m
    simpa [pairedKernelFourierSliceDerivativeTerm, a, q, pow_succ, mul_assoc,
      mul_left_comm, mul_comm] using (harg.cexp).const_mul a
  · intro y u
    have hnorm : ‖pairedKernelFourierSliceDerivativeTerm w s (m + 1) y u‖ =
        ‖w y‖ * |(y.1 : ℝ)| ^ (m + 1) := by
      simp [pairedKernelFourierSliceDerivativeTerm, Complex.norm_exp_I_mul_ofReal,
        Complex.norm_real, Complex.norm_I]
    rw [hnorm]
  · exact hₘ.of_norm_bounded fun y => by
      simp [pairedKernelFourierSliceDerivativeTerm, Complex.norm_exp_I_mul_ofReal,
        Complex.norm_real, Complex.norm_I]

/-- A Fourier summand after `m` derivatives in the first momentum coordinate and `n`
derivatives in the second. -/
@[expose] noncomputable def pairedKernelFourierMixedDerivativeTerm
    (w : (ℤ × ℤ) → ℂ) (m n : ℕ) (y : ℤ × ℤ) (k : ℝ × ℝ) : ℂ :=
  w y * (Complex.I * (y.1 : ℝ)) ^ m * (Complex.I * (y.2 : ℝ)) ^ n *
    Complex.exp (Complex.I *
      ((momentumPairing k ((y.1 : ℝ), (y.2 : ℝ)) : ℝ) : ℂ))

/-- Termwise differentiation of a mixed two-coordinate derivative series. The two absolute
moment assumptions are the mixed spatial moments of orders `(m,n)` and `(m+1,n)`;
exponential anchored summability supplies them for every pair of orders. -/
theorem pairedKernelFourierMixedDerivativeSeries_hasDerivAt_first
    (w : (ℤ × ℤ) → ℂ) (s t : ℝ) (m n : ℕ)
    (hₘₙ : Summable (fun y : ℤ × ℤ =>
      ‖w y‖ * |(y.1 : ℝ)| ^ m * |(y.2 : ℝ)| ^ n))
    (hsucc : Summable (fun y : ℤ × ℤ =>
      ‖w y‖ * |(y.1 : ℝ)| ^ (m + 1) * |(y.2 : ℝ)| ^ n)) :
    HasDerivAt
      (fun u => ∑' y : ℤ × ℤ,
        pairedKernelFourierMixedDerivativeTerm w m n y (u, s))
      (∑' y : ℤ × ℤ,
        pairedKernelFourierMixedDerivativeTerm w (m + 1) n y (t, s)) t := by
  refine hasDerivAt_tsum
    (y₀ := t)
    (g := fun y u => pairedKernelFourierMixedDerivativeTerm w m n y (u, s))
    (g' := fun y u => pairedKernelFourierMixedDerivativeTerm w (m + 1) n y (u, s))
    hsucc ?_ ?_ ?_ t
  · intro y u
    let q : ℝ × ℝ := ((y.1 : ℝ), (y.2 : ℝ))
    have hlinearReal : HasDerivAt (fun v : ℝ => momentumPairing (v, s) q) q.1 u := by
      simpa [momentumPairing, q] using
        (((hasDerivAt_id u).mul_const q.1).add_const (s * q.2))
    have hlinear : HasDerivAt
        (fun v : ℝ => ((momentumPairing (v, s) q : ℝ) : ℂ)) (q.1 : ℂ) u :=
      hlinearReal.ofReal_comp
    have harg : HasDerivAt
        (fun v : ℝ => Complex.I * ((momentumPairing (v, s) q : ℝ) : ℂ))
        (Complex.I * (q.1 : ℂ)) u := hlinear.const_mul Complex.I
    let a := w y * (Complex.I * (y.1 : ℝ)) ^ m *
      (Complex.I * (y.2 : ℝ)) ^ n
    simpa [pairedKernelFourierMixedDerivativeTerm, a, q, pow_succ, mul_assoc,
      mul_left_comm, mul_comm] using (harg.cexp).const_mul a
  · intro y u
    have hnorm : ‖pairedKernelFourierMixedDerivativeTerm w (m + 1) n y (u, s)‖ =
        ‖w y‖ * |(y.1 : ℝ)| ^ (m + 1) * |(y.2 : ℝ)| ^ n := by
      simp [pairedKernelFourierMixedDerivativeTerm, Complex.norm_exp_I_mul_ofReal,
        Complex.norm_real, Complex.norm_I]
    rw [hnorm]
  · exact hₘₙ.of_norm_bounded fun y => by
      simp [pairedKernelFourierMixedDerivativeTerm, Complex.norm_exp_I_mul_ofReal,
        Complex.norm_real, Complex.norm_I]

/-- The same mixed derivative series differentiates term by term in its second momentum
coordinate, with the adjacent moment `(m,n+1)`. -/
theorem pairedKernelFourierMixedDerivativeSeries_hasDerivAt_second
    (w : (ℤ × ℤ) → ℂ) (s t : ℝ) (m n : ℕ)
    (hₘₙ : Summable (fun y : ℤ × ℤ =>
      ‖w y‖ * |(y.1 : ℝ)| ^ m * |(y.2 : ℝ)| ^ n))
    (hsucc : Summable (fun y : ℤ × ℤ =>
      ‖w y‖ * |(y.1 : ℝ)| ^ m * |(y.2 : ℝ)| ^ (n + 1))) :
    HasDerivAt
      (fun u => ∑' y : ℤ × ℤ,
        pairedKernelFourierMixedDerivativeTerm w m n y (s, u))
      (∑' y : ℤ × ℤ,
        pairedKernelFourierMixedDerivativeTerm w m (n + 1) y (s, t)) t := by
  refine hasDerivAt_tsum
    (y₀ := t)
    (g := fun y u => pairedKernelFourierMixedDerivativeTerm w m n y (s, u))
    (g' := fun y u => pairedKernelFourierMixedDerivativeTerm w m (n + 1) y (s, u))
    hsucc ?_ ?_ ?_ t
  · intro y u
    let q : ℝ × ℝ := ((y.1 : ℝ), (y.2 : ℝ))
    have hlinearReal : HasDerivAt (fun v : ℝ => momentumPairing (s, v) q) q.2 u := by
      simpa [momentumPairing, q, add_comm] using
        (((hasDerivAt_id u).mul_const q.2).add_const (s * q.1))
    have hlinear : HasDerivAt
        (fun v : ℝ => ((momentumPairing (s, v) q : ℝ) : ℂ)) (q.2 : ℂ) u :=
      hlinearReal.ofReal_comp
    have harg : HasDerivAt
        (fun v : ℝ => Complex.I * ((momentumPairing (s, v) q : ℝ) : ℂ))
        (Complex.I * (q.2 : ℂ)) u := hlinear.const_mul Complex.I
    let a := w y * (Complex.I * (y.1 : ℝ)) ^ m *
      (Complex.I * (y.2 : ℝ)) ^ n
    simpa [pairedKernelFourierMixedDerivativeTerm, a, q, pow_succ, mul_assoc,
      mul_left_comm, mul_comm] using (harg.cexp).const_mul a
  · intro y u
    have hnorm : ‖pairedKernelFourierMixedDerivativeTerm w m (n + 1) y (s, u)‖ =
        ‖w y‖ * |(y.1 : ℝ)| ^ m * |(y.2 : ℝ)| ^ (n + 1) := by
      simp [pairedKernelFourierMixedDerivativeTerm, Complex.norm_exp_I_mul_ofReal,
        Complex.norm_real, Complex.norm_I]
    rw [hnorm]
  · exact hₘₙ.of_norm_bounded fun y => by
      simp [pairedKernelFourierMixedDerivativeTerm, Complex.norm_exp_I_mul_ofReal,
        Complex.norm_real, Complex.norm_I]

/-- Each mixed Fourier derivative series is continuous under its corresponding absolute spatial
moment bound. This is the local uniform convergence step needed to iterate the termwise derivative
identities (the proof of Proposition 5.16 [`prop:infrared-input`]). -/
theorem pairedKernelFourierMixedDerivativeSeries_continuous
    (w : (ℤ × ℤ) → ℂ) (m n : ℕ)
    (h : Summable (fun y : ℤ × ℤ =>
      ‖w y‖ * |(y.1 : ℝ)| ^ m * |(y.2 : ℝ)| ^ n)) :
    Continuous (fun k : ℝ × ℝ => ∑' y : ℤ × ℤ,
      pairedKernelFourierMixedDerivativeTerm w m n y k) := by
  refine continuous_tsum (u := fun y : ℤ × ℤ =>
    ‖w y‖ * |(y.1 : ℝ)| ^ m * |(y.2 : ℝ)| ^ n) ?_ h ?_
  · intro y
    unfold pairedKernelFourierMixedDerivativeTerm momentumPairing
    fun_prop
  · intro y k
    simp [pairedKernelFourierMixedDerivativeTerm, Complex.norm_exp_I_mul_ofReal,
      Complex.norm_real, Complex.norm_I]

/-- The ordered two-color support always contains the black field at the origin. -/
theorem firstStepSelfEnergyPairSupport_black_mem (y : ℤ × ℤ) :
    (0, (0, 0)) ∈ firstStepSelfEnergyPairSupport y := by
  simp [firstStepSelfEnergyPairSupport]

/-- The ordered two-field supports distinguish the displacement. -/
theorem firstStepSelfEnergyPairSupport_injective :
    Function.Injective firstStepSelfEnergyPairSupport := by
  intro y z hyz
  have hmem : (1, y) ∈ firstStepSelfEnergyPairSupport z := by
    rw [← hyz]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp [firstStepSelfEnergyPairSupport] at hmem
  exact hmem

/-- The anchored norm controls the full spatially weighted sum of the ordered quadratic
coefficients, with its exact source weight. This is the extraction of the two-field part of
the anchored bound used in the proof of Proposition 5.16 [`prop:infrared-input`]. -/
theorem firstStepSelfEnergyPair_weighted_sum_le
    (w : Finset FieldOccurrence → ℂ) (a c : {x : ℝ // 0 < x}) (δ : ℝ≥0∞)
    (hbound : anchoredKernelNorm w a c ≤ δ) :
    ∑' y : ℤ × ℤ, ENNReal.ofReal
      (‖w (firstStepSelfEnergyPairSupport y)‖ * c.1 ^ 2 *
        Real.exp (a.1 * anchoredTreeLength (firstStepSelfEnergyPairSupport y))) ≤ δ := by
  let root : FieldOccurrence := (0, (0, 0))
  let f : Finset FieldOccurrence → ℝ≥0∞ := fun S =>
    if root ∈ S then ENNReal.ofReal
      (‖w S‖ * c.1 ^ S.card * Real.exp (a.1 * anchoredTreeLength S)) else 0
  have hroot : (∑' S : Finset FieldOccurrence, f S) ≤ δ := by
    exact (le_iSup_of_le root le_rfl).trans hbound
  have hsum :
      (∑' y : ℤ × ℤ,
        ENNReal.ofReal (‖w (firstStepSelfEnergyPairSupport y)‖ * c.1 ^ 2 *
          Real.exp (a.1 * anchoredTreeLength (firstStepSelfEnergyPairSupport y)))) =
      ∑' y : ℤ × ℤ, f (firstStepSelfEnergyPairSupport y) := by
    apply tsum_congr
    intro y
    have hrootmem := firstStepSelfEnergyPairSupport_black_mem y
    have hcard : (firstStepSelfEnergyPairSupport y).card = 2 := by
      simp [firstStepSelfEnergyPairSupport]
    simp [f, root, hrootmem, hcard]
  calc
    _ = ∑' y : ℤ × ℤ, f (firstStepSelfEnergyPairSupport y) := hsum
    _ ≤ ∑' S : Finset FieldOccurrence, f S :=
      ENNReal.tsum_comp_le_tsum_of_injective firstStepSelfEnergyPairSupport_injective f
    _ ≤ δ := hroot

private theorem twoPointSupportTreeCost_eq_edgeCost
    (S : Finset FieldOccurrence) (x y : FieldOccurrence) (hxy : x ≠ y)
    (hS : S = {x, y}) (G : SimpleGraph {v // v ∈ S}) (hG : G.IsTree) :
    supportTreeCost S G = occurrenceEdgeCost x y := by
  classical
  let V := {v // v ∈ S}
  let vx : V := ⟨x, by rw [hS]; simp⟩
  let vy : V := ⟨y, by rw [hS]; simp⟩
  have hV : Fintype.card V = 2 := by
    change Fintype.card S = 2
    rw [Fintype.card_coe]
    rw [hS]
    simp [hxy]
  let e : Sym2 V := Sym2.mk vx vy
  have hpossible : G.edgeFinset ⊆ {e} := by
    intro q hq
    have hdiag : ¬ q.IsDiag := G.not_isDiag_of_mem_edgeFinset hq
    have hleft : q.out.1.val = x ∨ q.out.1.val = y := by
      have hmem := q.out.1.property
      have hmem' : q.out.1.val ∈ ({x, y} : Finset FieldOccurrence) := hS ▸ hmem
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem'
    have hright : q.out.2.val = x ∨ q.out.2.val = y := by
      have hmem := q.out.2.property
      have hmem' : q.out.2.val ∈ ({x, y} : Finset FieldOccurrence) := hS ▸ hmem
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem'
    have hvalNe : q.out.1.val ≠ q.out.2.val := by
      intro hval
      apply hdiag
      rw [← Sym2.mk_fst_out_snd_out q, Sym2.mk_isDiag_iff]
      exact Subtype.ext hval
    have hqeq : q = e := by
      rw [← Sym2.mk_fst_out_snd_out q]
      change Sym2.mk q.out.1 q.out.2 = Sym2.mk vx vy
      rcases hleft with hleft | hleft <;>
        rcases hright with hright | hright
      · exact False.elim (hvalNe (hleft.trans hright.symm))
      · have hp : (q.out.1, q.out.2) = (vx, vy) :=
          Prod.ext (Subtype.ext hleft) (Subtype.ext hright)
        exact Sym2.mk_eq_mk_iff.mpr (Or.inl hp)
      · have hp : (q.out.1, q.out.2) = (vy, vx) :=
          Prod.ext (Subtype.ext hleft) (Subtype.ext hright)
        have hp' : (q.out.1, q.out.2) = (vx, vy).swap := by
          change (q.out.1, q.out.2) = (vy, vx)
          exact hp
        exact Sym2.mk_eq_mk_iff.mpr (Or.inr hp')
      · exact False.elim (hvalNe (hleft.trans hright.symm))
    simpa [hqeq]
  have hcard : G.edgeFinset.card = 1 := by
    have htree := hG.card_edgeFinset
    rw [hV] at htree
    omega
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
  have hqEq : q = e := by
    have hqmem : q ∈ G.edgeFinset := by rw [hq]; simp
    exact Finset.mem_singleton.mp (hpossible hqmem)
  have hedge : G.edgeFinset = {e} := by simpa [hqEq] using hq
  unfold supportTreeCost
  change (∑ q ∈ G.edgeFinset, supportTreeEdgeCost q) = _
  calc
    _ = ∑ q ∈ ({e} : Finset (Sym2 V)), supportTreeEdgeCost q := by
      exact congrArg
        (fun E : Finset (Sym2 V) => ∑ q ∈ E, supportTreeEdgeCost q) hedge
    _ = occurrenceEdgeCost x y := by
      simp [supportTreeEdgeCost, occurrenceEdgeCost, e, vx, vy, V]

/-- On the two-point black-white support, the source tree length is exactly its stretched
black-white separation. -/
theorem firstStepSelfEnergyPairSupport_anchoredTreeLength (y : ℤ × ℤ) :
    anchoredTreeLength (firstStepSelfEnergyPairSupport y) =
      occurrenceEdgeCost (0, (0, 0)) (1, y) := by
  classical
  let x : FieldOccurrence := (0, (0, 0))
  let z : FieldOccurrence := (1, y)
  have hxz : x ≠ z := by simp [x, z]
  have hS : firstStepSelfEnergyPairSupport y = {x, z} := by
    simp [firstStepSelfEnergyPairSupport, x, z]
  have hnonempty : (firstStepSelfEnergyPairSupport y).Nonempty := by
    rw [hS]
    simp
  obtain ⟨G, hG, hlen, hmin⟩ :=
    anchoredTreeLength_attains_minimum (firstStepSelfEnergyPairSupport y) hnonempty
  rw [hlen]
  exact twoPointSupportTreeCost_eq_edgeCost _ x z hxz hS G hG

/-- The source-tree length of the paired black-white support is precisely
`√(1 + |y|)` in the Fourier momentum norm convention
(the proof of Proposition 5.16 [`prop:infrared-input`]). -/
theorem firstStepSelfEnergyPairSupport_anchoredTreeLength_eq_momentumNorm
    (y : ℤ × ℤ) :
    anchoredTreeLength (firstStepSelfEnergyPairSupport y) =
      Real.sqrt (1 + momentumNorm ((y.1 : ℝ), (y.2 : ℝ))) := by
  rw [firstStepSelfEnergyPairSupport_anchoredTreeLength]
  simp [occurrenceEdgeCost, momentumNorm]

/-- The actual zero-source anchored norm controls the spatially weighted
black-white kernel sum in the momentum convention used for Fourier
differentiation (the proof of Proposition 5.16 [`prop:infrared-input`]). -/
theorem firstStepSelfEnergyPair_momentumWeighted_sum_le
    (w : Finset FieldOccurrence → ℂ) (a c : {x : ℝ // 0 < x})
    (δ : ℝ≥0∞)
    (hbound : anchoredKernelNorm w a c ≤ δ) :
    ∑' y : ℤ × ℤ, ENNReal.ofReal
      (‖w (firstStepSelfEnergyPairSupport y)‖ * c.1 ^ 2 *
        Real.exp (a.1 * Real.sqrt
          (1 + momentumNorm ((y.1 : ℝ), (y.2 : ℝ))))) ≤ δ := by
  have hsum := firstStepSelfEnergyPair_weighted_sum_le w a c δ hbound
  calc
    _ = ∑' y : ℤ × ℤ, ENNReal.ofReal
        (‖w (firstStepSelfEnergyPairSupport y)‖ * c.1 ^ 2 *
          Real.exp (a.1 * anchoredTreeLength (firstStepSelfEnergyPairSupport y))) := by
      apply tsum_congr
      intro y
      rw [firstStepSelfEnergyPairSupport_anchoredTreeLength_eq_momentumNorm]
    _ ≤ δ := hsum

private theorem firstStepSelfEnergyPair_weighted_summable
    (w : Finset FieldOccurrence → ℂ) (a c : {x : ℝ // 0 < x})
    (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hbound : anchoredKernelNorm w a c ≤ δ) :
    Summable (fun y : ℤ × ℤ => ‖w (firstStepSelfEnergyPairSupport y)‖ *
      Real.exp (a.1 * Real.sqrt
        (1 + momentumNorm ((y.1 : ℝ), (y.2 : ℝ))))) := by
  have hsum := firstStepSelfEnergyPair_momentumWeighted_sum_le w a c δ hbound
  have htop : (∑' y : ℤ × ℤ, ENNReal.ofReal
      (‖w (firstStepSelfEnergyPairSupport y)‖ * c.1 ^ 2 *
        Real.exp (a.1 * Real.sqrt
          (1 + momentumNorm ((y.1 : ℝ), (y.2 : ℝ)))))) ≠ ∞ := by
    exact ne_of_lt (lt_of_le_of_lt hsum (lt_top_iff_ne_top.mpr hδ))
  have hreal : Summable (fun y : ℤ × ℤ => ‖w (firstStepSelfEnergyPairSupport y)‖ *
      c.1 ^ 2 * Real.exp (a.1 * Real.sqrt
        (1 + momentumNorm ((y.1 : ℝ), (y.2 : ℝ))))) := by
    convert ENNReal.summable_toReal htop using 1
    funext y
    rw [ENNReal.toReal_ofReal (by positivity)]
  have hc : c.1 ^ 2 ≠ 0 := ne_of_gt (pow_pos c.2 2)
  have hscale := hreal.mul_left ((c.1 ^ 2)⁻¹)
  apply hscale.congr
  intro y
  calc
    (c.1 ^ 2)⁻¹ * (‖w (firstStepSelfEnergyPairSupport y)‖ * c.1 ^ 2 *
        Real.exp (a.1 * Real.sqrt
          (1 + momentumNorm ((y.1 : ℝ), (y.2 : ℝ))))) =
      ((c.1 ^ 2)⁻¹ * c.1 ^ 2) *
        (‖w (firstStepSelfEnergyPairSupport y)‖ *
          Real.exp (a.1 * Real.sqrt
            (1 + momentumNorm ((y.1 : ℝ), (y.2 : ℝ))))) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hc, one_mul]

private theorem selfEnergyPair_coordinate_moment_summable
    (w : Finset FieldOccurrence → ℂ) (a c : {x : ℝ // 0 < x})
    (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hbound : anchoredKernelNorm w a c ≤ δ)
    (coordinate : ℤ × ℤ → ℝ)
    (hcoordinate : ∀ y, |coordinate y| ≤
      momentumNorm ((y.1 : ℝ), (y.2 : ℝ))) (m : ℕ) :
    Summable (fun y : ℤ × ℤ => ‖w (firstStepSelfEnergyPairSupport y)‖ *
      |coordinate y| ^ m) := by
  let K := Classical.choose (renormalizedSpatialWeight_le_stretched a.1 a.2 m)
  have hK : 0 < K :=
    (Classical.choose_spec (renormalizedSpatialWeight_le_stretched a.1 a.2 m)).1
  have hpoly : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ m ≤ K * Real.exp (a.1 * Real.sqrt t) :=
    (Classical.choose_spec (renormalizedSpatialWeight_le_stretched a.1 a.2 m)).2
  have hweight := firstStepSelfEnergyPair_weighted_summable w a c δ hδ hbound
  have ht (y : ℤ × ℤ) : 0 ≤ momentumNorm ((y.1 : ℝ), (y.2 : ℝ)) :=
    momentumNorm_nonneg _
  have hle (y : ℤ × ℤ) : |coordinate y| ^ m ≤ K *
      Real.exp (a.1 * Real.sqrt
        (1 + momentumNorm ((y.1 : ℝ), (y.2 : ℝ)))) := by
    let t := momentumNorm ((y.1 : ℝ), (y.2 : ℝ))
    have hc := hcoordinate y
    have hp := hpoly t (ht y)
    have hroot : Real.sqrt t ≤ Real.sqrt (1 + t) :=
      Real.sqrt_le_sqrt (by linarith [ht y])
    have hexp : Real.exp (a.1 * Real.sqrt t) ≤ Real.exp (a.1 * Real.sqrt (1 + t)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hroot a.2.le)
    calc
      |coordinate y| ^ m ≤ (1 + t) ^ m := by
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [hc]) m
      _ ≤ K * Real.exp (a.1 * Real.sqrt t) := hp
      _ ≤ K * Real.exp (a.1 * Real.sqrt (1 + t)) := by gcongr
  apply (hweight.mul_left K).of_nonneg_of_le (fun y => by positivity)
  intro y
  calc
    ‖w (firstStepSelfEnergyPairSupport y)‖ * |coordinate y| ^ m ≤
        ‖w (firstStepSelfEnergyPairSupport y)‖ * (K *
          Real.exp (a.1 * Real.sqrt
            (1 + momentumNorm ((y.1 : ℝ), (y.2 : ℝ))))) :=
      mul_le_mul_of_nonneg_left (hle y) (norm_nonneg _)
    _ = K * (‖w (firstStepSelfEnergyPairSupport y)‖ *
          Real.exp (a.1 * Real.sqrt
            (1 + momentumNorm ((y.1 : ℝ), (y.2 : ℝ))))) := by ring

/-- Explicit moment constant for a stretched-exponential weight. -/
@[expose] noncomputable def selfEnergySpatialMomentConstant (a : ℝ) (m : ℕ) : ℝ :=
  2 ^ (m - 1) * (1 + (Nat.factorial (2 * m) : ℝ) / a ^ (2 * m))

/-- Direct polynomial absorption into the stretched-exponential weight with the explicit
constant used by the Gevrey estimate (the proof of Proposition 5.16 [`prop:infrared-input`]). -/
theorem selfEnergyPolynomial_le_explicit_stretched
    (a : ℝ) (ha : 0 < a) (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (1 + t) ^ m ≤ selfEnergySpatialMomentConstant a m * Real.exp (a * Real.sqrt t) := by
  let D : ℝ := (Nat.factorial (2 * m) : ℝ) / a ^ (2 * m)
  have hs : (Real.sqrt t) ^ (2 * m) = t ^ m := by
    rw [pow_mul, Real.sq_sqrt ht]
  have hp := Real.pow_div_factorial_le_exp (a * Real.sqrt t)
    (mul_nonneg ha.le (Real.sqrt_nonneg t)) (2 * m)
  rw [mul_pow, hs] at hp
  have hf : (0 : ℝ) < Nat.factorial (2 * m) := by positivity
  have ha' : 0 < a ^ (2 * m) := pow_pos ha _
  have hp' : t ^ m ≤ D * Real.exp (a * Real.sqrt t) := by
    dsimp [D]
    have hh := (div_le_iff₀ hf).mp hp
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ ha').mpr
    nlinarith only [hh]
  have he : 1 ≤ Real.exp (a * Real.sqrt t) :=
    Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg t))
  calc
    (1 + t) ^ m ≤ 2 ^ (m - 1) * (1 ^ m + t ^ m) :=
      add_pow_le zero_le_one ht m
    _ ≤ 2 ^ (m - 1) *
        (Real.exp (a * Real.sqrt t) + D * Real.exp (a * Real.sqrt t)) := by
      exact mul_le_mul_of_nonneg_left (by simpa using add_le_add he hp') (by positivity)
    _ = selfEnergySpatialMomentConstant a m * Real.exp (a * Real.sqrt t) := by
      simp [selfEnergySpatialMomentConstant, D]
      ring

/-- Quantitative version of the coordinate-moment extraction from the anchored norm. The
moment constant is retained explicitly, so it can be estimated by the factorial-square bound
from the proof of Proposition 5.16 [`prop:infrared-input`]. -/
theorem firstStepSelfEnergyPair_coordinate_moment_tsum_le
    (w : Finset FieldOccurrence → ℂ) (a c : {x : ℝ // 0 < x})
    (δ : ℝ≥0∞) (hbound : anchoredKernelNorm w a c ≤ δ)
    (coordinate : ℤ × ℤ → ℝ)
    (hcoordinate : ∀ y, |coordinate y| ≤ momentumNorm ((y.1 : ℝ), (y.2 : ℝ)))
    (m : ℕ) :
    ∑' y : ℤ × ℤ, ENNReal.ofReal
      (‖w (firstStepSelfEnergyPairSupport y)‖ * |coordinate y| ^ m) ≤
      ENNReal.ofReal
        (selfEnergySpatialMomentConstant a.1 m / c.1 ^ 2) * δ := by
  let K := selfEnergySpatialMomentConstant a.1 m
  have hK : 0 < K := by
    dsimp [K, selfEnergySpatialMomentConstant]
    have hfact : 0 < (Nat.factorial (2 * m) : ℝ) := by positivity
    have hden : 0 < a.1 ^ (2 * m) := pow_pos a.2 _
    have hratio : 0 < (Nat.factorial (2 * m) : ℝ) / a.1 ^ (2 * m) :=
      div_pos hfact hden
    exact mul_pos (by positivity) (by linarith)
  have hpoly : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ m ≤ K * Real.exp (a.1 * Real.sqrt t) := by
    intro t ht
    simpa [K] using selfEnergyPolynomial_le_explicit_stretched a.1 a.2 m t ht
  have hweighted := firstStepSelfEnergyPair_momentumWeighted_sum_le w a c δ hbound
  have hc : c.1 ^ 2 ≠ 0 := ne_of_gt (pow_pos c.2 2)
  have hpoint (y : ℤ × ℤ) :
      ENNReal.ofReal (‖w (firstStepSelfEnergyPairSupport y)‖ * |coordinate y| ^ m) ≤
        ENNReal.ofReal (K / c.1 ^ 2) * ENNReal.ofReal
          (‖w (firstStepSelfEnergyPairSupport y)‖ * c.1 ^ 2 *
            Real.exp (a.1 * Real.sqrt
              (1 + momentumNorm ((y.1 : ℝ), (y.2 : ℝ))))) := by
    rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ K / c.1 ^ 2)]
    apply ENNReal.ofReal_le_ofReal
    let t := momentumNorm ((y.1 : ℝ), (y.2 : ℝ))
    calc
      _ ≤ ‖w (firstStepSelfEnergyPairSupport y)‖ *
            (K * Real.exp (a.1 * Real.sqrt (1 + t))) := by
        have ht : 0 ≤ t := momentumNorm_nonneg _
        have hroot : Real.sqrt t ≤ Real.sqrt (1 + t) :=
          Real.sqrt_le_sqrt (by linarith)
        have hexp : Real.exp (a.1 * Real.sqrt t) ≤ Real.exp (a.1 * Real.sqrt (1 + t)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hroot a.2.le)
        have hcoordinate' : |coordinate y| ^ m ≤ K *
            Real.exp (a.1 * Real.sqrt (1 + t)) := by
          calc
            |coordinate y| ^ m ≤ (1 + t) ^ m := by
              exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [hcoordinate y]) m
            _ ≤ K * Real.exp (a.1 * Real.sqrt t) := hpoly t (by linarith)
            _ ≤ K * Real.exp (a.1 * Real.sqrt (1 + t)) := by gcongr
        exact mul_le_mul_of_nonneg_left hcoordinate' (norm_nonneg _)
      _ = (K / c.1 ^ 2) *
            (‖w (firstStepSelfEnergyPairSupport y)‖ * c.1 ^ 2 *
              Real.exp (a.1 * Real.sqrt (1 + t))) := by
        field_simp [ne_of_gt c.2]
        <;> ring_nf
  calc
    _ ≤ ∑' y : ℤ × ℤ, ENNReal.ofReal (K / c.1 ^ 2) *
          ENNReal.ofReal (‖w (firstStepSelfEnergyPairSupport y)‖ * c.1 ^ 2 *
            Real.exp (a.1 * Real.sqrt
              (1 + momentumNorm ((y.1 : ℝ), (y.2 : ℝ))))) :=
      ENNReal.tsum_le_tsum hpoint
    _ = ENNReal.ofReal (K / c.1 ^ 2) *
          ∑' y : ℤ × ℤ, ENNReal.ofReal
            (‖w (firstStepSelfEnergyPairSupport y)‖ * c.1 ^ 2 *
              Real.exp (a.1 * Real.sqrt
                (1 + momentumNorm ((y.1 : ℝ), (y.2 : ℝ))))) := by
      rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (K / c.1 ^ 2) * δ := by gcongr
    _ = ENNReal.ofReal
          (selfEnergySpatialMomentConstant a.1 m / c.1 ^ 2) * δ := by simp [K]

/-- The anchored norm controls every mixed coordinate moment. The two coordinates are each
bounded by `momentumNorm`, so the product of powers is bounded by the moment of their sum. -/
theorem firstStepSelfEnergyPair_mixed_moment_summable
    (w : Finset FieldOccurrence → ℂ) (a c : {x : ℝ // 0 < x})
    (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hbound : anchoredKernelNorm w a c ≤ δ) (m n : ℕ) :
    Summable (fun y : ℤ × ℤ => ‖w (firstStepSelfEnergyPairSupport y)‖ *
      |(y.1 : ℝ)| ^ m * |(y.2 : ℝ)| ^ n) := by
  have htotal := selfEnergyPair_coordinate_moment_summable w a c δ hδ hbound
    (coordinate := fun y => momentumNorm ((y.1 : ℝ), (y.2 : ℝ)))
    (hcoordinate := by
      intro y
      rw [abs_of_nonneg (momentumNorm_nonneg ((y.1 : ℝ), (y.2 : ℝ)))]) (m + n)
  have hcoord : ∀ y : ℤ × ℤ,
      |(y.1 : ℝ)| ≤ momentumNorm ((y.1 : ℝ), (y.2 : ℝ)) ∧
      |(y.2 : ℝ)| ≤ momentumNorm ((y.1 : ℝ), (y.2 : ℝ)) := by
    intro y
    have h := momentumProductNorm_le ((y.1 : ℝ), (y.2 : ℝ))
    have hfst : |(y.1 : ℝ)| ≤ ‖((y.1 : ℝ), (y.2 : ℝ))‖ := by
      rw [Prod.norm_def]
      simp only [Real.norm_eq_abs]
      exact le_max_left _ _
    have hsnd : |(y.2 : ℝ)| ≤ ‖((y.1 : ℝ), (y.2 : ℝ))‖ := by
      rw [Prod.norm_def]
      simp only [Real.norm_eq_abs]
      exact le_max_right _ _
    exact ⟨hfst.trans h, hsnd.trans h⟩
  apply htotal.of_nonneg_of_le (fun y => by positivity)
  intro y
  have hm := pow_le_pow_left₀ (abs_nonneg _) (hcoord y).1 m
  have hn := pow_le_pow_left₀ (abs_nonneg _) (hcoord y).2 n
  have hprod : |(y.1 : ℝ)| ^ m * |(y.2 : ℝ)| ^ n ≤
      momentumNorm ((y.1 : ℝ), (y.2 : ℝ)) ^ (m + n) := by
    calc
      _ ≤ momentumNorm ((y.1 : ℝ), (y.2 : ℝ)) ^ m * |(y.2 : ℝ)| ^ n :=
        mul_le_mul_of_nonneg_right hm (pow_nonneg (abs_nonneg _) _)
      _ ≤ momentumNorm ((y.1 : ℝ), (y.2 : ℝ)) ^ m *
          momentumNorm ((y.1 : ℝ), (y.2 : ℝ)) ^ n :=
        mul_le_mul_of_nonneg_left hn (pow_nonneg (momentumNorm_nonneg _) _)
      _ = momentumNorm ((y.1 : ℝ), (y.2 : ℝ)) ^ (m + n) := by rw [pow_add]
  calc
    _ = ‖w (firstStepSelfEnergyPairSupport y)‖ *
        (|(y.1 : ℝ)| ^ m * |(y.2 : ℝ)| ^ n) := by ring
    _ ≤ ‖w (firstStepSelfEnergyPairSupport y)‖ *
        momentumNorm ((y.1 : ℝ), (y.2 : ℝ)) ^ (m + n) :=
      mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖w (firstStepSelfEnergyPairSupport y)‖ *
        |momentumNorm ((y.1 : ℝ), (y.2 : ℝ))| ^ (m + n) := by
      rw [abs_of_nonneg (momentumNorm_nonneg _)]

theorem firstStepSelfEnergyPair_firstCoordinate_moment_summable
    (w : Finset FieldOccurrence → ℂ) (a c : {x : ℝ // 0 < x})
    (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hbound : anchoredKernelNorm w a c ≤ δ) (m : ℕ) :
    Summable (fun y : ℤ × ℤ => ‖w (firstStepSelfEnergyPairSupport y)‖ *
      |(y.1 : ℝ)| ^ m) := by
  apply selfEnergyPair_coordinate_moment_summable w a c δ hδ hbound
    (fun y => (y.1 : ℝ)) (by
      intro y
      have h := momentumProductNorm_le ((y.1 : ℝ), (y.2 : ℝ))
      have hfst : |(y.1 : ℝ)| ≤ ‖((y.1 : ℝ), (y.2 : ℝ))‖ := by
        rw [Prod.norm_def]
        simp only [Real.norm_eq_abs]
        exact le_max_left _ _
      exact hfst.trans h) m

theorem firstStepSelfEnergyPair_secondCoordinate_moment_summable
    (w : Finset FieldOccurrence → ℂ) (a c : {x : ℝ // 0 < x})
    (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hbound : anchoredKernelNorm w a c ≤ δ) (m : ℕ) :
    Summable (fun y : ℤ × ℤ => ‖w (firstStepSelfEnergyPairSupport y)‖ *
      |(y.2 : ℝ)| ^ m) := by
  apply selfEnergyPair_coordinate_moment_summable w a c δ hδ hbound
    (fun y => (y.2 : ℝ)) (by
      intro y
      have h := momentumProductNorm_le ((y.1 : ℝ), (y.2 : ℝ))
      have hsnd : |(y.2 : ℝ)| ≤ ‖((y.1 : ℝ), (y.2 : ℝ))‖ := by
        rw [Prod.norm_def]
        simp only [Real.norm_eq_abs]
        exact le_max_right _ _
      exact hsnd.trans h) m

/-- The zero-source clause of the first-step bound controls the actual canonical
effective kernel used for the paired quadratic coefficient. -/
theorem firstStepSelfEnergyEffectiveKernel_anchoredNorm_of_sources
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ}
    {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x}) (δ : ℝ≥0∞)
    (h : FirstSourcesAt Q L T D ζ radius c a 0 δ (fun _ => 1))
    (sites : ℕ ≃ (ℤ × ℤ)) :
    anchoredKernelNorm
      (firstTreeSourceEffectiveKernel Q L T D (fun _ => 1) ζ radius sites) a c ≤ δ := by
  let input := firstSourceFiniteInputMap (∅ : Finset FirstSourceEdge)
  let coefficient := firstSourceCombinedCoefficient Q D.weights (fun _ => 1)
    (fun _ => 0) ∅ (fun _ => 0) ∘ input
  have hsource := h.1.1 ∅ (fun _ => 0) (fun _ => 0)
    (by intro e; simp) (by intro e he; simp)
  have hnorm := (hsource.1 sites).2.1
  change anchoredKernelNorm
      (firstSourceEffectiveKernel (firstSourceFiniteInputMap ∅)
        (firstSourceCombinedCoefficient Q D.weights (fun _ => 1) 0 ∅ 0 ∘
          firstSourceFiniteInputMap ∅)
        L T D ζ radius sites) a c ≤ δ at hnorm
  have hkernelEq :
      firstSourceEffectiveKernel (firstSourceFiniteInputMap ∅)
        (firstSourceCombinedCoefficient Q D.weights (fun _ => 1) 0 ∅ 0 ∘
          firstSourceFiniteInputMap ∅) L T D ζ radius sites =
        firstTreeSourceEffectiveKernel Q L T D (fun _ => 1) ζ radius sites := by
    funext S
    exact firstBulkZeroSourceEffectiveKernel_eq Q L T D (fun _ => 1) ζ radius sites S
  have hnormEq := congrArg (fun K => anchoredKernelNorm K a c) hkernelEq
  calc
    _ = anchoredKernelNorm
        (firstSourceEffectiveKernel (firstSourceFiniteInputMap ∅)
          (firstSourceCombinedCoefficient Q D.weights (fun _ => 1) 0 ∅ 0 ∘
            firstSourceFiniteInputMap ∅)
          L T D ζ radius sites) a c := hnormEq.symm
    _ ≤ δ := hnorm

/-- The actual paired first-step coefficient inherits the quantitative coordinate moment bound
from its source anchored norm. This is the absolute majorant used for differentiated Fourier
series (the proof of Proposition 5.16 [`prop:infrared-input`]). -/
theorem firstStepSelfEnergyPairedKernel_coordinate_moment_tsum_le
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ}
    {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x})
    (δ : ℝ≥0∞) (hSources : FirstSourcesAt Q L T D ζ radius c a 0 δ (fun _ => 1))
    (sites : ℕ ≃ (ℤ × ℤ)) (coordinate : ℤ × ℤ → ℝ)
    (hcoordinate : ∀ y, |coordinate y| ≤ momentumNorm ((y.1 : ℝ), (y.2 : ℝ)))
    (m : ℕ) :
    ∑' y : ℤ × ℤ, ENNReal.ofReal
      (‖firstStepSelfEnergyPairedKernel Q L T D ζ radius sites y‖ * |coordinate y| ^ m) ≤
      ENNReal.ofReal
        (selfEnergySpatialMomentConstant a.1 m / c.1 ^ 2) * δ := by
  change ∑' y : ℤ × ℤ, ENNReal.ofReal
      (‖firstTreeSourceEffectiveKernel Q L T D (fun _ => 1) ζ radius sites
          (firstStepSelfEnergyPairSupport y)‖ * |coordinate y| ^ m) ≤ _
  exact firstStepSelfEnergyPair_coordinate_moment_tsum_le
    (firstTreeSourceEffectiveKernel Q L T D (fun _ => 1) ζ radius sites)
    a c δ (firstStepSelfEnergyEffectiveKernel_anchoredNorm_of_sources
      Q L T D ζ radius c a δ hSources sites) coordinate hcoordinate m

/-- The fixed-cutoff source bound gives every coordinate moment of the actual paired cumulant
kernel. This connects the anchored coefficient norm to the summability hypotheses used in the
Fourier-series differentiation theorem (the proof of Proposition 5.16 [`prop:infrared-input`]). -/
theorem firstStepSelfEnergyPairedKernel_firstCoordinate_moment_summable
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ}
    {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x})
    (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hSources : FirstSourcesAt Q L T D ζ radius c a 0 δ (fun _ => 1))
    (sites : ℕ ≃ (ℤ × ℤ)) (m : ℕ) :
    Summable (fun y : ℤ × ℤ => ‖firstStepSelfEnergyPairedKernel Q L T D ζ radius sites y‖ *
      |(y.1 : ℝ)| ^ m) := by
  change Summable (fun y : ℤ × ℤ =>
    ‖firstTreeSourceEffectiveKernel Q L T D (fun _ => 1) ζ radius sites
        (firstStepSelfEnergyPairSupport y)‖ * |(y.1 : ℝ)| ^ m)
  exact firstStepSelfEnergyPair_firstCoordinate_moment_summable
    (firstTreeSourceEffectiveKernel Q L T D (fun _ => 1) ζ radius sites)
    a c δ hδ (firstStepSelfEnergyEffectiveKernel_anchoredNorm_of_sources
      Q L T D ζ radius c a δ hSources sites) m

/-- The second coordinate moments of the same actual paired cumulant kernel are summable. -/
theorem firstStepSelfEnergyPairedKernel_secondCoordinate_moment_summable
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ}
    {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x})
    (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hSources : FirstSourcesAt Q L T D ζ radius c a 0 δ (fun _ => 1))
    (sites : ℕ ≃ (ℤ × ℤ)) (m : ℕ) :
    Summable (fun y : ℤ × ℤ => ‖firstStepSelfEnergyPairedKernel Q L T D ζ radius sites y‖ *
      |(y.2 : ℝ)| ^ m) := by
  change Summable (fun y : ℤ × ℤ =>
    ‖firstTreeSourceEffectiveKernel Q L T D (fun _ => 1) ζ radius sites
        (firstStepSelfEnergyPairSupport y)‖ * |(y.2 : ℝ)| ^ m)
  exact firstStepSelfEnergyPair_secondCoordinate_moment_summable
    (firstTreeSourceEffectiveKernel Q L T D (fun _ => 1) ζ radius sites)
    a c δ hδ (firstStepSelfEnergyEffectiveKernel_anchoredNorm_of_sources
      Q L T D ζ radius c a δ hSources sites) m

/-- Mixed coordinate moments of the actual paired first-step coefficient follow from the
anchored bound for the actual canonical source series. -/
theorem firstStepSelfEnergyPairedKernel_mixed_moment_summable
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ}
    {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x})
    (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hSources : FirstSourcesAt Q L T D ζ radius c a 0 δ (fun _ => 1))
    (sites : ℕ ≃ (ℤ × ℤ)) (m n : ℕ) :
    Summable (fun y : ℤ × ℤ =>
      ‖firstStepSelfEnergyPairedKernel Q L T D ζ radius sites y‖ *
        |(y.1 : ℝ)| ^ m * |(y.2 : ℝ)| ^ n) := by
  change Summable (fun y : ℤ × ℤ =>
    ‖firstTreeSourceEffectiveKernel Q L T D (fun _ => 1) ζ radius sites
      (firstStepSelfEnergyPairSupport y)‖ * |(y.1 : ℝ)| ^ m * |(y.2 : ℝ)| ^ n)
  exact firstStepSelfEnergyPair_mixed_moment_summable
    (firstTreeSourceEffectiveKernel Q L T D (fun _ => 1) ζ radius sites)
    a c δ hδ (firstStepSelfEnergyEffectiveKernel_anchoredNorm_of_sources
      Q L T D ζ radius c a δ hSources sites) m n

/-- Every mixed derivative series of the actual paired kernel is continuous. The required
uniform majorant is the corresponding mixed moment obtained from the actual anchored norm. -/
theorem firstStepSelfEnergyPairedKernelFourierMixedDerivativeSeries_continuous
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ}
    {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x})
    (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hSources : FirstSourcesAt Q L T D ζ radius c a 0 δ (fun _ => 1))
    (sites : ℕ ≃ (ℤ × ℤ)) (m n : ℕ) :
    Continuous (fun k : ℝ × ℝ => ∑' y : ℤ × ℤ,
      pairedKernelFourierMixedDerivativeTerm
        (firstStepSelfEnergyPairedKernel Q L T D ζ radius sites) m n y k) := by
  exact pairedKernelFourierMixedDerivativeSeries_continuous _ m n
    (firstStepSelfEnergyPairedKernel_mixed_moment_summable
      Q L T D ζ radius c a δ hδ hSources sites m n)

/-- Termwise Fourier differentiation holds at every order for the actual paired first-step
cumulant kernel. The two moment bounds are discharged from the actual anchored source estimate. -/
theorem firstStepSelfEnergyPairedKernelFourierDerivativeSeries_hasDerivAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ}
    {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x})
    (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hSources : FirstSourcesAt Q L T D ζ radius c a 0 δ (fun _ => 1))
    (sites : ℕ ≃ (ℤ × ℤ)) (s t : ℝ) (m : ℕ) :
    HasDerivAt
      (fun u => ∑' y : ℤ × ℤ,
        pairedKernelFourierSliceDerivativeTerm
          (firstStepSelfEnergyPairedKernel Q L T D ζ radius sites) s m y u)
      (∑' y : ℤ × ℤ,
        pairedKernelFourierSliceDerivativeTerm
          (firstStepSelfEnergyPairedKernel Q L T D ζ radius sites) s (m + 1) y t) t := by
  exact pairedKernelFourierSliceDerivativeSeries_hasDerivAt
    (firstStepSelfEnergyPairedKernel Q L T D ζ radius sites) s t m
    (firstStepSelfEnergyPairedKernel_firstCoordinate_moment_summable
      Q L T D ζ radius c a δ hδ hSources sites m)
    (firstStepSelfEnergyPairedKernel_firstCoordinate_moment_summable
      Q L T D ζ radius c a δ hδ hSources sites (m + 1))

/-- The differentiated actual Fourier series has an absolute bound given by its explicit
stretched-exponential moment constant. This is the quantitative step before converting that
constant to the source's factorial-square Gevrey form (the proof of Proposition 5.16 [`prop:infrared-input`]). -/
theorem firstStepSelfEnergyPairedKernelFourierDerivativeSeries_norm_le_moment
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ}
    {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x})
    (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hSources : FirstSourcesAt Q L T D ζ radius c a 0 δ (fun _ => 1))
    (sites : ℕ ≃ (ℤ × ℤ)) (s t : ℝ) (m : ℕ) :
    ENNReal.ofReal ‖∑' y : ℤ × ℤ,
        pairedKernelFourierSliceDerivativeTerm
          (firstStepSelfEnergyPairedKernel Q L T D ζ radius sites) s m y t‖ ≤
      ENNReal.ofReal
        (selfEnergySpatialMomentConstant a.1 m / c.1 ^ 2) * δ := by
  have hsum : Summable (fun y : ℤ × ℤ =>
      ‖pairedKernelFourierSliceDerivativeTerm
        (firstStepSelfEnergyPairedKernel Q L T D ζ radius sites) s m y t‖) := by
    simpa [pairedKernelFourierSliceDerivativeTerm, Complex.norm_exp_I_mul_ofReal,
      Complex.norm_real, Complex.norm_I] using
      firstStepSelfEnergyPairedKernel_firstCoordinate_moment_summable
        Q L T D ζ radius c a δ hδ hSources sites m
  have hmoment := firstStepSelfEnergyPairedKernel_coordinate_moment_tsum_le
    Q L T D ζ radius c a δ hSources sites (fun y => (y.1 : ℝ))
    (by
      intro y
      have h := momentumProductNorm_le ((y.1 : ℝ), (y.2 : ℝ))
      have hfst : |(y.1 : ℝ)| ≤ ‖((y.1 : ℝ), (y.2 : ℝ))‖ := by
        rw [Prod.norm_def]
        simp only [Real.norm_eq_abs]
        exact le_max_left _ _
      exact hfst.trans h) m
  calc
    ENNReal.ofReal ‖∑' y : ℤ × ℤ,
        pairedKernelFourierSliceDerivativeTerm
          (firstStepSelfEnergyPairedKernel Q L T D ζ radius sites) s m y t‖ ≤
        ENNReal.ofReal (∑' y : ℤ × ℤ,
          ‖pairedKernelFourierSliceDerivativeTerm
            (firstStepSelfEnergyPairedKernel Q L T D ζ radius sites) s m y t‖) :=
      ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hsum)
    _ = ∑' y : ℤ × ℤ, ENNReal.ofReal
          ‖pairedKernelFourierSliceDerivativeTerm
            (firstStepSelfEnergyPairedKernel Q L T D ζ radius sites) s m y t‖ :=
      ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum
    _ = ∑' y : ℤ × ℤ, ENNReal.ofReal
          (‖firstStepSelfEnergyPairedKernel Q L T D ζ radius sites y‖ *
            |(y.1 : ℝ)| ^ m) := by
      apply tsum_congr
      intro y
      simp [pairedKernelFourierSliceDerivativeTerm, Complex.norm_exp_I_mul_ofReal,
        Complex.norm_real, Complex.norm_I]
    _ ≤ ENNReal.ofReal
          (selfEnergySpatialMomentConstant a.1 m / c.1 ^ 2) * δ := hmoment

/-- The explicit stretched-exponential moment constant is bounded by a single
factorial-square Gevrey constant, uniformly in the derivative order. The
factorial comparison uses `(2m)! = choose (2m) m (m!)^2` and
`choose (2m) m ≤ 4^m` (the proof of Proposition 5.16 [`prop:infrared-input`]). -/
theorem renormalizedSpatialWeight_factorial_square_bound
    (a : ℝ) (ha : 0 < a) (m : ℕ) :
    selfEnergySpatialMomentConstant a m ≤
      (max 2 (8 / a ^ 2)) ^ (m + 1) * (Nat.factorial m : ℝ) ^ 2 := by
  let C : ℝ := max 2 (8 / a ^ 2)
  have hC2 : 2 ≤ C := le_max_left _ _
  have hCratio : 8 / a ^ 2 ≤ C := le_max_right _ _
  have hCnonneg : 0 ≤ C := by dsimp [C]; positivity
  have hCpow2 : (2 : ℝ) ^ m ≤ C ^ m :=
    pow_le_pow_left₀ (by norm_num) hC2 m
  have hCratiopow : (8 / a ^ 2) ^ m ≤ C ^ m :=
    pow_le_pow_left₀ (by positivity) hCratio m
  have hchoose : (Nat.choose (2 * m) m : ℝ) ≤ (4 : ℝ) ^ m := by
    calc
      (Nat.choose (2 * m) m : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
        exact_mod_cast (Nat.choose_le_two_pow (2 * m) m)
      _ = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
  have hfactorial : (Nat.factorial (2 * m) : ℝ) ≤
      (4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2 := by
    have hchooseFactorial := Nat.choose_mul_factorial_mul_factorial
      (show m ≤ 2 * m by omega)
    have hcastLinear : (Nat.choose (2 * m) m : ℝ) * (Nat.factorial m : ℝ) *
        (Nat.factorial m : ℝ) = (Nat.factorial (2 * m) : ℝ) := by
      have hsub : 2 * m - m = m := by omega
      rw [hsub] at hchooseFactorial
      exact_mod_cast hchooseFactorial
    have hcast : (Nat.choose (2 * m) m : ℝ) * (Nat.factorial m : ℝ) ^ 2 =
        (Nat.factorial (2 * m) : ℝ) := by
      simpa [pow_two, mul_assoc] using hcastLinear
    rw [← hcast]
    exact mul_le_mul_of_nonneg_right hchoose (sq_nonneg _)
  change (2 : ℝ) ^ (m - 1) *
      (1 + (Nat.factorial (2 * m) : ℝ) / a ^ (2 * m)) ≤ _
  have hpow : (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ m :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le m 1)
  have hden : 0 < a ^ (2 * m) := pow_pos ha _
  have hratio : (Nat.factorial (2 * m) : ℝ) / a ^ (2 * m) ≤
      (4 / a ^ 2) ^ m * (Nat.factorial m : ℝ) ^ 2 := by
    calc
      (Nat.factorial (2 * m) : ℝ) / a ^ (2 * m) ≤
          ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2) / a ^ (2 * m) :=
        div_le_div_of_nonneg_right hfactorial hden.le
      _ = (4 / a ^ 2) ^ m * (Nat.factorial m : ℝ) ^ 2 := by
        rw [div_pow, pow_mul]
        ring
  have hfacone : 1 ≤ (Nat.factorial m : ℝ) ^ 2 := by
    have hm : 1 ≤ (Nat.factorial m : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m))
    nlinarith [sq_nonneg ((Nat.factorial m : ℝ) - 1)]
  have hcombine : (2 : ℝ) ^ m *
        (1 + (4 / a ^ 2) ^ m * (Nat.factorial m : ℝ) ^ 2) ≤
      C ^ (m + 1) * (Nat.factorial m : ℝ) ^ 2 := by
    have hfirst : (2 : ℝ) ^ m ≤ C ^ m * (Nat.factorial m : ℝ) ^ 2 := by
      calc
        (2 : ℝ) ^ m ≤ C ^ m := hCpow2
        _ ≤ C ^ m * (Nat.factorial m : ℝ) ^ 2 := by
          exact le_mul_of_one_le_right (pow_nonneg hCnonneg _) hfacone
    have hsecond : (2 : ℝ) ^ m *
        ((4 / a ^ 2) ^ m * (Nat.factorial m : ℝ) ^ 2) ≤
        C ^ m * (Nat.factorial m : ℝ) ^ 2 := by
      have hbase : (8 / a ^ 2) ^ m ≤ C ^ m := hCratiopow
      have hidentity : (2 : ℝ) ^ m * (4 / a ^ 2) ^ m = (8 / a ^ 2) ^ m := by
        rw [← mul_pow]
        congr 1
        field_simp
        norm_num
      calc
        (2 : ℝ) ^ m * ((4 / a ^ 2) ^ m * (Nat.factorial m : ℝ) ^ 2) =
            ((2 : ℝ) ^ m * (4 / a ^ 2) ^ m) * (Nat.factorial m : ℝ) ^ 2 := by ring
        _ = (8 / a ^ 2) ^ m * (Nat.factorial m : ℝ) ^ 2 := by rw [hidentity]
        _ ≤ C ^ m * (Nat.factorial m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hbase (sq_nonneg _)
    calc
      (2 : ℝ) ^ m * (1 + (4 / a ^ 2) ^ m * (Nat.factorial m : ℝ) ^ 2) =
          (2 : ℝ) ^ m + (2 : ℝ) ^ m *
            ((4 / a ^ 2) ^ m * (Nat.factorial m : ℝ) ^ 2) := by ring
      _ ≤ C ^ m * (Nat.factorial m : ℝ) ^ 2 +
            C ^ m * (Nat.factorial m : ℝ) ^ 2 := add_le_add hfirst hsecond
      _ ≤ C ^ (m + 1) * (Nat.factorial m : ℝ) ^ 2 := by
        calc
          C ^ m * (Nat.factorial m : ℝ) ^ 2 +
              C ^ m * (Nat.factorial m : ℝ) ^ 2 =
            2 * (C ^ m * (Nat.factorial m : ℝ) ^ 2) := by ring
          _ ≤ C * (C ^ m * (Nat.factorial m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hC2
              (mul_nonneg (pow_nonneg hCnonneg _) (sq_nonneg _))
          _ = C ^ (m + 1) * (Nat.factorial m : ℝ) ^ 2 := by
            rw [pow_succ]
            ring
  calc
    (2 : ℝ) ^ (m - 1) *
        (1 + (Nat.factorial (2 * m) : ℝ) / a ^ (2 * m)) ≤
        (2 : ℝ) ^ m *
          (1 + (4 / a ^ 2) ^ m * (Nat.factorial m : ℝ) ^ 2) := by
      calc
        (2 : ℝ) ^ (m - 1) *
            (1 + (Nat.factorial (2 * m) : ℝ) / a ^ (2 * m)) ≤
            (2 : ℝ) ^ (m - 1) *
              (1 + (4 / a ^ 2) ^ m * (Nat.factorial m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hratio)
            (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
        _ ≤ (2 : ℝ) ^ m *
            (1 + (4 / a ^ 2) ^ m * (Nat.factorial m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ C ^ (m + 1) * (Nat.factorial m : ℝ) ^ 2 := hcombine

/-- Fixed-cutoff Gevrey constant, including the anchored norm's factor `c⁻²`. -/
@[expose] noncomputable def selfEnergyFixedCutoffGevreyConstant (a c : ℝ) : ℝ :=
  (max 1 (max (max 2 (8 / a ^ 2)) (1 / c ^ 2))) ^ 2

/-- The explicit moment bound, including `c⁻²`, has the source's uniform factorial-square form.
The constant depends on the fixed spatial exponent and cutoff parameter, not on the derivative
order (eq. (5.12) [`eq:self-energy-derivatives`]). -/
theorem selfEnergySpatialMomentConstant_div_cutoff_le_gevrey
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (m : ℕ) :
    selfEnergySpatialMomentConstant a m / c ^ 2 ≤
      selfEnergyFixedCutoffGevreyConstant a c ^ (m + 1) * (Nat.factorial m : ℝ) ^ 2 := by
  let C₀ : ℝ := max 2 (8 / a ^ 2)
  let B : ℝ := max 1 (max C₀ (1 / c ^ 2))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBC₀ : C₀ ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBinv : 1 / c ^ 2 ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  have hBnonneg : 0 ≤ B := le_trans (by norm_num) hB1
  have hBpow : C₀ ^ (m + 1) ≤ B ^ (m + 1) :=
    pow_le_pow_left₀ (by positivity) hBC₀ _
  have hbase := renormalizedSpatialWeight_factorial_square_bound a ha m
  have hfac : 0 ≤ (Nat.factorial m : ℝ) ^ 2 := sq_nonneg _
  have hratio : 0 ≤ 1 / c ^ 2 := by positivity
  calc
    selfEnergySpatialMomentConstant a m / c ^ 2 =
        selfEnergySpatialMomentConstant a m * (1 / c ^ 2) := by ring
    _ ≤ (C₀ ^ (m + 1) * (Nat.factorial m : ℝ) ^ 2) * (1 / c ^ 2) :=
      mul_le_mul_of_nonneg_right hbase hratio
    _ ≤ (B ^ (m + 1) * (Nat.factorial m : ℝ) ^ 2) * (1 / c ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hBpow hfac) hratio
    _ ≤ (B ^ (m + 1) * (Nat.factorial m : ℝ) ^ 2) * B :=
      mul_le_mul_of_nonneg_left hBinv
        (mul_nonneg (pow_nonneg hBnonneg _) hfac)
    _ = B ^ (m + 2) * (Nat.factorial m : ℝ) ^ 2 := by
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
      ring
    _ ≤ B ^ (2 * (m + 1)) * (Nat.factorial m : ℝ) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ hfac
      exact pow_le_pow_right₀ hB1 (by omega)
    _ = selfEnergyFixedCutoffGevreyConstant a c ^ (m + 1) *
        (Nat.factorial m : ℝ) ^ 2 := by
      rw [selfEnergyFixedCutoffGevreyConstant]
      rw [pow_mul]

/-- The actual first-step Fourier derivative series satisfies the source's Gevrey-2 estimate at
the fixed cutoff, conditionally only on the exact zero-source clause supplied by
`thm:bulk-first-step`. -/
theorem firstStepSelfEnergyPairedKernelFourierDerivativeSeries_gevrey_bound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ}
    {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x})
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hSources : FirstSourcesAt Q L T D ζ radius c a 0 (ENNReal.ofReal δ) (fun _ => 1))
    (sites : ℕ ≃ (ℤ × ℤ)) (s t : ℝ) (m : ℕ) :
    ‖∑' y : ℤ × ℤ,
        pairedKernelFourierSliceDerivativeTerm
          (firstStepSelfEnergyPairedKernel Q L T D ζ radius sites) s m y t‖ ≤
      selfEnergyFixedCutoffGevreyConstant a.1 c.1 ^ (m + 1) *
        (Nat.factorial m : ℝ) ^ 2 * δ := by
  have hmoment := firstStepSelfEnergyPairedKernelFourierDerivativeSeries_norm_le_moment
    Q L T D ζ radius c a (ENNReal.ofReal δ) ENNReal.ofReal_ne_top hSources sites s t m
  have hmomentReal : ‖∑' y : ℤ × ℤ,
      pairedKernelFourierSliceDerivativeTerm
        (firstStepSelfEnergyPairedKernel Q L T D ζ radius sites) s m y t‖ ≤
      selfEnergySpatialMomentConstant a.1 m / c.1 ^ 2 * δ := by
    have hconst : 0 ≤ selfEnergySpatialMomentConstant a.1 m / c.1 ^ 2 := by
      unfold selfEnergySpatialMomentConstant
      apply div_nonneg
      · apply mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
        apply add_nonneg (by norm_num)
        exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg a.2.le _)
      · exact sq_nonneg c.1
    rw [← ENNReal.ofReal_mul hconst] at hmoment
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hconst hδ)).mp hmoment
  exact hmomentReal.trans (mul_le_mul_of_nonneg_right
    (selfEnergySpatialMomentConstant_div_cutoff_le_gevrey a.1 c.1 a.2 c.2 m) hδ)

/-- Every mixed derivative of the actual paired Fourier series has the source's Gevrey-2
factorial-square bound, with total derivative order `m+n` (eq. (5.12) [`eq:self-energy-derivatives`]). -/
theorem firstStepSelfEnergyPairedKernelFourierMixedDerivativeSeries_gevrey_bound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ}
    {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x})
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hSources : FirstSourcesAt Q L T D ζ radius c a 0 (ENNReal.ofReal δ) (fun _ => 1))
    (sites : ℕ ≃ (ℤ × ℤ)) (k₁ k₂ : ℝ) (m n : ℕ) :
    ‖∑' y : ℤ × ℤ,
      pairedKernelFourierMixedDerivativeTerm
        (firstStepSelfEnergyPairedKernel Q L T D ζ radius sites) m n y (k₁, k₂)‖ ≤
      selfEnergyFixedCutoffGevreyConstant a.1 c.1 ^ (m+n+1) *
        (Nat.factorial (m+n) : ℝ)^2 * δ := by
  let w := firstStepSelfEnergyPairedKernel Q L T D ζ radius sites
  have hsum : Summable (fun y : ℤ × ℤ =>
      ‖pairedKernelFourierMixedDerivativeTerm w m n y (k₁,k₂)‖) := by
    simpa [pairedKernelFourierMixedDerivativeTerm, Complex.norm_exp_I_mul_ofReal,
      Complex.norm_real, Complex.norm_I] using
      firstStepSelfEnergyPairedKernel_mixed_moment_summable Q L T D ζ radius c a
        (ENNReal.ofReal δ) ENNReal.ofReal_ne_top hSources sites m n
  have hmoment := firstStepSelfEnergyPairedKernel_coordinate_moment_tsum_le
    Q L T D ζ radius c a (ENNReal.ofReal δ) hSources sites
    (fun y => momentumNorm ((y.1 : ℝ), (y.2 : ℝ)))
    (by intro y; rw [abs_of_nonneg (momentumNorm_nonneg _)]) (m+n)
  have hpoint : ∀ y : ℤ × ℤ,
      ‖pairedKernelFourierMixedDerivativeTerm w m n y (k₁,k₂)‖ ≤
        ‖w y‖ * momentumNorm ((y.1 : ℝ), (y.2 : ℝ))^(m+n) := by
    intro y
    have hnorm := momentumProductNorm_le ((y.1 : ℝ), (y.2 : ℝ))
    have h₁ : |(y.1 : ℝ)| ≤ momentumNorm ((y.1 : ℝ), (y.2 : ℝ)) := by
      have h := show |(y.1 : ℝ)| ≤ ‖((y.1 : ℝ), (y.2 : ℝ))‖ by
        rw [Prod.norm_def]
        exact le_max_left _ _
      exact h.trans hnorm
    have h₂ : |(y.2 : ℝ)| ≤ momentumNorm ((y.1 : ℝ), (y.2 : ℝ)) := by
      have h := show |(y.2 : ℝ)| ≤ ‖((y.1 : ℝ), (y.2 : ℝ))‖ by
        rw [Prod.norm_def]
        exact le_max_right _ _
      exact h.trans hnorm
    have hp₁ := pow_le_pow_left₀ (abs_nonneg _) h₁ m
    have hp₂ := pow_le_pow_left₀ (abs_nonneg _) h₂ n
    have hp : |(y.1 : ℝ)|^m * |(y.2 : ℝ)|^n ≤
        momentumNorm ((y.1 : ℝ), (y.2 : ℝ))^(m+n) := by
      calc
        _ ≤ momentumNorm ((y.1 : ℝ), (y.2 : ℝ))^m *
            momentumNorm ((y.1 : ℝ), (y.2 : ℝ))^n :=
          mul_le_mul hp₁ hp₂ (pow_nonneg (abs_nonneg (y.2 : ℝ)) n)
            (pow_nonneg (momentumNorm_nonneg ((y.1 : ℝ), (y.2 : ℝ))) m)
        _ = _ := by rw [pow_add]
    rw [show ‖pairedKernelFourierMixedDerivativeTerm w m n y (k₁,k₂)‖ =
      ‖w y‖ * (|(y.1 : ℝ)|^m * |(y.2 : ℝ)|^n) by
        simp [pairedKernelFourierMixedDerivativeTerm, Complex.norm_exp_I_mul_ofReal,
          Complex.norm_real, Complex.norm_I, mul_assoc]]
    exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  have hnorm : ‖∑' y : ℤ × ℤ,
      pairedKernelFourierMixedDerivativeTerm w m n y (k₁,k₂)‖ ≤
      ∑' y : ℤ × ℤ, ‖pairedKernelFourierMixedDerivativeTerm w m n y (k₁,k₂)‖ :=
    norm_tsum_le_tsum_norm hsum
  have hsumENN : ∑' y : ℤ × ℤ, ENNReal.ofReal
      (‖pairedKernelFourierMixedDerivativeTerm w m n y (k₁,k₂)‖) ≤
      ENNReal.ofReal (selfEnergySpatialMomentConstant a.1 (m+n) / c.1^2) *
        ENNReal.ofReal δ := by
    calc
      _ ≤ ∑' y : ℤ × ℤ, ENNReal.ofReal
          (‖w y‖ * momentumNorm ((y.1 : ℝ), (y.2 : ℝ))^(m+n)) :=
        ENNReal.tsum_le_tsum (fun y => ENNReal.ofReal_le_ofReal (hpoint y))
      _ = ∑' y : ℤ × ℤ, ENNReal.ofReal
          (‖w y‖ * |momentumNorm ((y.1 : ℝ), (y.2 : ℝ))|^(m+n)) := by
        apply tsum_congr
        intro y
        rw [abs_of_nonneg (momentumNorm_nonneg _)]
      _ ≤ _ := hmoment
  have hconst : 0 ≤ selfEnergySpatialMomentConstant a.1 (m+n) / c.1^2 := by
    unfold selfEnergySpatialMomentConstant
    apply div_nonneg
    · apply mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      apply add_nonneg (by norm_num)
      exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg a.2.le _)
    · exact sq_nonneg _
  have hmomentReal :
      (∑' y : ℤ × ℤ, ‖pairedKernelFourierMixedDerivativeTerm w m n y (k₁,k₂)‖) ≤
        selfEnergySpatialMomentConstant a.1 (m+n) / c.1^2 * δ := by
    have htoENN : ENNReal.ofReal
        (∑' y : ℤ × ℤ, ‖pairedKernelFourierMixedDerivativeTerm w m n y (k₁,k₂)‖) ≤
        ENNReal.ofReal (selfEnergySpatialMomentConstant a.1 (m+n) / c.1^2 * δ) := by
      calc
        _ = ∑' y : ℤ × ℤ, ENNReal.ofReal
            (‖pairedKernelFourierMixedDerivativeTerm w m n y (k₁,k₂)‖) :=
          ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum
        _ ≤ _ := by rw [ENNReal.ofReal_mul hconst]; exact hsumENN
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hconst hδ)).mp htoENN
  calc
    _ ≤ _ := hnorm.trans hmomentReal
    _ ≤ selfEnergyFixedCutoffGevreyConstant a.1 c.1 ^ (m+n+1) *
        (Nat.factorial (m+n) : ℝ)^2 * δ := by
      exact mul_le_mul_of_nonneg_right
        (selfEnergySpatialMomentConstant_div_cutoff_le_gevrey a.1 c.1 a.2 c.2 (m+n)) hδ

/-- Every mixed derivative series of the actual paired first-step Fourier symbol differentiates
term by term in its first momentum coordinate. Its two majorants are exactly the adjacent mixed
moments supplied by the source's exponential anchored norm. -/
theorem firstStepSelfEnergyPairedKernelFourierMixedDerivativeSeries_hasDerivAt_first
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ}
    {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x})
    (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hSources : FirstSourcesAt Q L T D ζ radius c a 0 δ (fun _ => 1))
    (sites : ℕ ≃ (ℤ × ℤ)) (s t : ℝ) (m n : ℕ) :
    HasDerivAt
      (fun u => ∑' y : ℤ × ℤ,
        pairedKernelFourierMixedDerivativeTerm
          (firstStepSelfEnergyPairedKernel Q L T D ζ radius sites) m n y (u, s))
      (∑' y : ℤ × ℤ,
        pairedKernelFourierMixedDerivativeTerm
          (firstStepSelfEnergyPairedKernel Q L T D ζ radius sites) (m + 1) n y (t, s)) t := by
  exact pairedKernelFourierMixedDerivativeSeries_hasDerivAt_first
    (firstStepSelfEnergyPairedKernel Q L T D ζ radius sites) s t m n
    (firstStepSelfEnergyPairedKernel_mixed_moment_summable
      Q L T D ζ radius c a δ hδ hSources sites m n)
    (firstStepSelfEnergyPairedKernel_mixed_moment_summable
      Q L T D ζ radius c a δ hδ hSources sites (m + 1) n)

/-- The actual paired source series differentiates term by term in the second momentum
coordinate after any mixed derivative order. -/
theorem firstStepSelfEnergyPairedKernelFourierMixedDerivativeSeries_hasDerivAt_second
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ}
    {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x})
    (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hSources : FirstSourcesAt Q L T D ζ radius c a 0 δ (fun _ => 1))
    (sites : ℕ ≃ (ℤ × ℤ)) (s t : ℝ) (m n : ℕ) :
    HasDerivAt
      (fun u => ∑' y : ℤ × ℤ,
        pairedKernelFourierMixedDerivativeTerm
          (firstStepSelfEnergyPairedKernel Q L T D ζ radius sites) m n y (s, u))
      (∑' y : ℤ × ℤ,
        pairedKernelFourierMixedDerivativeTerm
          (firstStepSelfEnergyPairedKernel Q L T D ζ radius sites) m (n + 1) y (s, t)) t := by
  exact pairedKernelFourierMixedDerivativeSeries_hasDerivAt_second
    (firstStepSelfEnergyPairedKernel Q L T D ζ radius sites) s t m n
    (firstStepSelfEnergyPairedKernel_mixed_moment_summable
      Q L T D ζ radius c a δ hδ hSources sites m n)
    (firstStepSelfEnergyPairedKernel_mixed_moment_summable
      Q L T D ζ radius c a δ hδ hSources sites m (n + 1))

/-- Every corrected orientation weight is real. This is the `(c,b,a)` convention used by the
actual unit-twist first-step interaction. -/
theorem rgBerezinLiquidEdgeWeight_real (w : LiquidHoneycombWeights) (r : Fin 3) :
    conj (rgBerezinLiquidEdgeWeight w r) = rgBerezinLiquidEdgeWeight w r := by
  fin_cases r <;> simp [rgBerezinLiquidEdgeWeight]

/-- The actual planar edge factor at zero twist is real in every orientation. -/
theorem rgPlanarBerezinEdgeCoefficient_unit_real (w : LiquidHoneycombWeights)
    (e : HexVertex × HexVertex) :
    conj (rgPlanarBerezinEdgeCoefficient w (fun _ => 1) e) =
      rgPlanarBerezinEdgeCoefficient w (fun _ => 1) e := by
  change conj (rgBerezinLiquidEdgeWeight w (edgeOrientation e.1 e.2) * (1 : ℂ)) =
    rgBerezinLiquidEdgeWeight w (edgeOrientation e.1 e.2) * (1 : ℂ)
  rw [map_mul, map_one, rgBerezinLiquidEdgeWeight_real]

/-- The coefficients of the actual R1 thin/fat first-step interaction are real at the unit
ntwist. The proof uses the real split parts and the real edge factors term by term. -/
theorem firstTreeCanonicalInputCoefficient_unit_real
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (p : FirstTreeCanonicalInput) :
    conj (firstTreeCanonicalInputCoefficient Q w (fun _ => 1) p) =
      firstTreeCanonicalInputCoefficient Q w (fun _ => 1) p := by
  rcases p with ⟨P, label⟩
  cases label <;>
    simp only [firstTreeCanonicalInputCoefficient, Bool.false_eq_true, if_false, if_true,
      map_mul, Complex.conj_ofReal, map_prod] <;>
    congr 1 <;>
    apply Finset.prod_congr rfl <;>
    intro e he <;> exact rgPlanarBerezinEdgeCoefficient_unit_real w e

/-- Conjugation preserves the paired two-colour vector when its coordinate functions are real. -/
theorem firstTreeTwoColourVector_real {d : ℕ} (f g : Fin d → ℂ)
    (hf : ∀ j, conj (f j) = f j) (hg : ∀ j, conj (g j) = g j) :
    ∀ j, conj (firstTreeTwoColourVector f g j) = firstTreeTwoColourVector f g j := by
  intro j
  change conj (Fin.append f g (Fin.cast (two_mul d) j)) =
    Fin.append f g (Fin.cast (two_mul d) j)
  generalize Fin.cast (two_mul d) j = k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [Fin.append_left]
    exact hf _
  · simp only [Fin.append_right]
    exact hg _

/-- The actual paired fast covariance is real whenever the chosen cutoff fast kernel is real. -/
theorem firstTreePatchOriginalCovariance_real
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (hD : ∀ x, conj (firstIntegrationFastKernel D x) = firstIntegrationFastKernel D x) :
    ∀ i j, conj (firstTreePatchOriginalCovariance S D i j) =
      firstTreePatchOriginalCovariance S D i j := by
  intro i j
  simp [firstTreePatchOriginalCovariance, hD]

/-- Each coordinate of the actual external convolution field is real when the selected external
cutoff has the reflection-conjugation symmetry proved by the even-real cutoff choice. -/
theorem firstTreePatchOriginalExternal_real
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) (site : Fin d → ℤ × ℤ)
    (hζ : ∀ q, ζ (-q) = conj (ζ q)) :
    ∀ x j, conj (firstTreePatchOriginalExternal S D ζ radius c site x j) =
      firstTreePatchOriginalExternal S D ζ radius c site x j := by
  intro x j
  obtain ⟨⟨v,i⟩,b⟩ := x
  cases b
  · change conj (firstTreeTwoColourVector (fun _ => 0)
        (fun j => ((c/Real.sqrt radius : ℝ) : ℂ) *
          firstIntegrationExternalKernel D.weights ζ (2*radius) 0
            (selectedPatchFourierCoord (-(S v).black i)-site j)) j) = _
    exact firstTreeTwoColourVector_real _ _
      (fun k => by simp)
      (fun k => by rw [map_mul, Complex.conj_ofReal,
        firstIntegrationExternalKernel_real D.weights hζ]) j
  · change conj (firstTreeTwoColourVector
        (fun j => ((c*Real.sqrt radius : ℝ) : ℂ) *
          firstIntegrationExternalKernel D.weights ζ (2*radius) 0
            (selectedPatchFourierCoord (-(S v).white i)-site j))
        (fun _ => 0) j) = _
    exact firstTreeTwoColourVector_real _ _
      (fun k => by rw [map_mul, Complex.conj_ofReal,
        firstIntegrationExternalKernel_real D.weights hζ])
      (fun k => by simp) j

/-- The proved even-real cutoff choice makes every input to the actual unit-twist
first-step cumulant real: the R1 coefficients, the fast covariance, and the
external convolution fields. This bundles the concrete inputs used in the
termwise conjugation argument for the first-step series
(the proof of Proposition 5.16 [`prop:infrared-input`]). -/
theorem firstTreeActualInputs_real_of_evenRealCutoff
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ}
    {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (D : FirstIntegrationCutoff) :
    ∃ E : FirstIntegrationCutoff, ∃ ζ : ℝ × ℝ → ℂ,
      E.weights = D.weights ∧ E.d = D.d ∧
      (∀ q, ζ (-q) = ζ q ∧ conj (ζ q) = ζ q) ∧
      (∀ p : FirstTreeCanonicalInput,
        conj (firstTreeCanonicalInputCoefficient Q E.weights (fun _ => 1) p) =
          firstTreeCanonicalInputCoefficient Q E.weights (fun _ => 1) p) ∧
      (∀ {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
        (S : ∀ v, SelectedPatchSupport (n v) (t v)),
        ∀ i j, conj (firstTreePatchOriginalCovariance S E i j) =
          firstTreePatchOriginalCovariance S E i j) ∧
      (∀ {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
        (S : ∀ v, SelectedPatchSupport (n v) (t v))
        (radius c : ℝ) (site : Fin d → ℤ × ℤ),
        ∀ x j, conj (firstTreePatchOriginalExternal S E ζ radius c site x j) =
          firstTreePatchOriginalExternal S E ζ radius c site x j) ∧
      (∀ {n t : ℕ} (S : SelectedPatchSupport n t) (a : ℝ),
        conj ((a : ℂ) / (selectedPatchMatrix S E.weights).det) =
          (a : ℂ) / (selectedPatchMatrix S E.weights).det) := by
  obtain ⟨E, ζ, hweights, hd, heven, hgevrey, hsupport, hone, hζ, hfast,
      hexternal, hmatrix⟩ := infraredEvenRealCutoffChoiceNode D
  have hζref : ∀ q, ζ (-q) = conj (ζ q) := by
    intro q
    rw [(hζ q).1, (hζ q).2]
  refine ⟨E, ζ, hweights, hd, hζ, ?_, ?_, ?_, ?_⟩
  · intro p
    exact firstTreeCanonicalInputCoefficient_unit_real Q E.weights p
  · intro V _ _ n t S i j
    exact firstTreePatchOriginalCovariance_real S E hfast i j
  · intro V _ _ n t d S radius c site x j
    exact firstTreePatchOriginalExternal_real S E ζ radius c site hζref x j
  · intro n t S a
    exact (hmatrix n t S).2.2 a

/-- The actual connected replica cumulant is real whenever every entry of its paired covariance
is real. This follows from its finite ordered-partition expansion: each replica determinant has
real entries and each Möbius coefficient is real (the proof of Proposition 5.16 [`prop:infrared-input`]). -/
theorem gaussianReplicaConnectedMoment_real_of_real {V : Type*} [Fintype V] [LinearOrder V]
    {q : ℕ} (b w : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ)
    (hC : ∀ i j, conj (C i j) = C i j) :
    conj (gaussianReplicaConnectedMoment b w C) =
      gaussianReplicaConnectedMoment b w C := by
  unfold gaussianReplicaConnectedMoment
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro P hP
  have hdet : conj (gaussianReplicaMatrix P b w C).det =
      (gaussianReplicaMatrix P b w C).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hp : P (b i) (w j)
    · simp [gaussianReplicaMatrix, hp, hC]
    · simp [gaussianReplicaMatrix, hp]
  rw [Complex.real_smul, map_mul, Complex.conj_ofReal, hdet]

/-- Conjugation commutes with a complex series term by term whenever every
summand is fixed by conjugation. Absolute summability is carried explicitly
so this helper applies to the actual convergent first-step series
(the proof of Proposition 5.16 [`prop:infrared-input`]). -/
theorem complex_tsum_conj_of_termwise_real {ι : Type*} [Countable ι]
    (f : ι → ℂ) (hsum : Summable f)
    (hreal : ∀ i, conj (f i) = f i) :
    conj (∑' i, f i) = ∑' i, f i := by
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro i
  exact hreal i

end TiltedIsing.Impl.RG
end

