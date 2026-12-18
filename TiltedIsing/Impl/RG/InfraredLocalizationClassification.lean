-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MultiscaleRecursion
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-! # Kinematics and exterior classification of local monomials

§5.4.1 [`sec:infrared-scales`]: translation acts on a momentum monomial by its actual
Fourier character. Nonzero invariant coefficients conserve momentum modulo
`2πℤ²`. Distinct flavors are excluded in sufficiently small neighborhoods;
local quartics with a repeated field vanish in the exterior algebra.
No arithmetic assumption on the Fermi points is used.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Translation invariance of the coefficient of a momentum monomial,
with total signed physical momentum `k` (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] def InfraredInvariantAmplitude (k : ℝ × ℝ) (a : ℂ) : Prop :=
  ∀ x : ℤ × ℤ,
    Complex.exp (Complex.I * (sourceMomentumDot k (rgIntegerDisplacement x) : ℂ)) * a = a

/-- Translation invariance of a nonzero momentum coefficient forces the
actual reciprocal-lattice conservation law (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredInvariantAmplitude_conserves {k : ℝ × ℝ} {a : ℂ}
    (h : InfraredInvariantAmplitude k a) (ha : a ≠ 0) :
    ∃ m n : ℤ, k = (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by
  have hx := h (1, 0)
  have hy := h (0, 1)
  have ex : Complex.exp (Complex.I * (k.1 : ℂ)) = 1 := by
    apply mul_right_cancel₀ ha
    simpa [sourceMomentumDot, rgIntegerDisplacement] using hx
  have ey : Complex.exp (Complex.I * (k.2 : ℂ)) = 1 := by
    apply mul_right_cancel₀ ha
    simpa [sourceMomentumDot, rgIntegerDisplacement] using hy
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp ex
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp ey
  have hm' := congrArg Complex.im hm
  have hn' := congrArg Complex.im hn
  norm_num [Complex.mul_im, Complex.mul_re] at hm' hn'
  refine ⟨m, n, ?_⟩
  ext <;> dsimp <;> nlinarith [hm', hn']

private theorem momentumNorm_complex (q : ℝ × ℝ) :
    momentumNorm q = ‖(q.1 : ℂ) + Complex.I * (q.2 : ℂ)‖ := by
  simp [momentumNorm, Complex.norm_def, Complex.normSq_apply, pow_two]

/-- Euclidean triangle bound in the manuscript's momentum coordinates. -/
theorem infraredMomentumNorm_sub_le (q r : ℝ × ℝ) :
    momentumNorm (q - r) ≤ momentumNorm q + momentumNorm r := by
  simp_rw [momentumNorm_complex]
  convert norm_sub_le ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))
    ((r.1 : ℂ) + Complex.I * (r.2 : ℂ)) using 1 <;>
    simp [Prod.fst_sub, Prod.snd_sub] <;> ring

/-- A nonzero invariant black-white quadratic term has equal Fermi labels
when the neighborhoods are smaller than half their torus separation.
This is valid for arbitrary Fermi points, with no nonresonance condition
(§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredQuadratic_sameFlavor
    (p : Fin 2 → ℝ × ℝ) (ρ : ℝ)
    (hsep : ∀ ω ω' : Fin 2, ω ≠ ω' → 2 * ρ < momentumTorusDistance (p ω) (p ω'))
    (ω ω' : Fin 2) (q r : ℝ × ℝ)
    (hq : momentumNorm q ≤ ρ) (hr : momentumNorm r ≤ ρ)
    (a : ℂ) (ha : a ≠ 0)
    (h : InfraredInvariantAmplitude (p ω - p ω' + q - r) a) : ω = ω' := by
  by_contra hne
  obtain ⟨m, n, hmn⟩ := infraredInvariantAmplitude_conserves h ha
  have hdist : momentumTorusDistance (p ω) (p ω') ≤ momentumNorm (r - q) := by
    unfold momentumTorusDistance
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro t ⟨i, j, rfl⟩
      exact momentumNorm_nonneg _
    · refine ⟨m, n, ?_⟩
      congr 1
      have hx := congrArg Prod.fst hmn
      have hy := congrArg Prod.snd hmn
      ext <;> dsimp at * <;> linarith
  have hnorm := infraredMomentumNorm_sub_le r q
  have hs := hsep ω ω' hne
  linarith

/-- Balance is equality of the actual black and white occurrence counts,
with the existing pair-ordered labels (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] def InfraredBalancedLabels {n : ℕ} (α : Fin n → Fin 4) : Prop :=
  (Finset.univ.filter fun i => (α i).val % 2 = 0).card =
    (Finset.univ.filter fun i => (α i).val % 2 = 1).card

/-- Balanced interactions have even field degree. Thus writing their
nonconstant terms as `2m` fields imposes no additional assumption. -/
theorem infraredBalancedLabels_even {n : ℕ} (α : Fin n → Fin 4)
    (h : InfraredBalancedLabels α) : ∃ m : ℕ, n = 2 * m := by
  classical
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i => (α i).val % 2 = 0)
  have hnot : (Finset.univ.filter fun i => ¬ (α i).val % 2 = 0) =
      (Finset.univ.filter fun i => (α i).val % 2 = 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hnot] at hpartition
  simp only [Finset.card_univ, Fintype.card_fin] at hpartition
  refine ⟨(Finset.univ.filter fun i => (α i).val % 2 = 0).card, ?_⟩
  dsimp [InfraredBalancedLabels] at h
  omega

/-- At degree two balance gives opposite colors (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredBalancedLabels_quadratic (a b : Fin 4)
    (h : InfraredBalancedLabels ![a, b]) : a.val % 2 ≠ b.val % 2 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [InfraredBalancedLabels, Fin.univ_succ, Finset.filter_insert,
      Finset.filter_singleton] at *

/-- The engineering dimension `2-m-l` for a balanced `2m`-field monomial
with `l` derivatives (§5.4.1 [`sec:infrared-scales`]). Integer subtraction
here is not truncated natural subtraction. -/
@[expose] def infraredEngineeringDimension (m l : ℕ) : ℤ := 2 - (m : ℤ) - (l : ℤ)

/-- Complete relevant/marginal degree classification apart from constants. -/
theorem infraredEngineeringDimension_classification (m l : ℕ) (hm : 1 ≤ m) :
    0 ≤ infraredEngineeringDimension m l ↔
      (m = 1 ∧ l ≤ 1) ∨ (m = 2 ∧ l = 0) := by
  simp only [infraredEngineeringDimension]
  omega

/-- Both Taylor remainders and every degree at least six are irrelevant
(§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredEngineeringDimension_remainders :
    infraredEngineeringDimension 1 2 = -1 ∧
    infraredEngineeringDimension 2 1 = -1 ∧
    ∀ m l : ℕ, 3 ≤ m → infraredEngineeringDimension m l ≤ -1 := by
  refine ⟨by norm_num [infraredEngineeringDimension],
    by norm_num [infraredEngineeringDimension], ?_⟩
  intro m l hm
  dsimp [infraredEngineeringDimension]
  omega

/-- Four color/flavor vectors in the source's pair order, on the four-generator exterior algebra (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def infraredLocalVector (a : Fin 4) : Grassmann.GeneratorSpace 2 :=
  if a = 0 then Grassmann.blackVector 0 else
  if a = 1 then Grassmann.whiteVector 0 else
  if a = 2 then Grassmann.blackVector 1 else Grassmann.whiteVector 1

/-- Local field monomial: positions are identified, but color and flavor
are retained. Repeated fields are not discarded by definition (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def infraredLocalWord {n : ℕ} (α : Fin n → Fin 4) :
    Grassmann.Algebra 2 :=
  ExteriorAlgebra.ιMulti ℂ n (infraredLocalVector ∘ α)

/-- Any repeated color/flavor makes the actual local exterior product zero,
independently of all momentum relations (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredLocalWord_repeated {n : ℕ} (α : Fin n → Fin 4)
    (h : ¬ Function.Injective α) : infraredLocalWord α = 0 := by
  apply (ExteriorAlgebra.ιMulti ℂ n).map_eq_zero_of_not_injective
  intro hinj
  exact h (Function.Injective.of_comp hinj)

/-- The unique canonical quartic is exactly the manuscript's pair-ordered
`ψb,+ ψw,+ ψb,- ψw,-`, using the existing Grassmann generators. -/
theorem infraredLocalWord_quartic :
    infraredLocalWord rgLocalQuarticLabels =
      Grassmann.pair (0 : Fin 2) 0 * Grassmann.pair (1 : Fin 2) 1 := by
  simp [infraredLocalWord, rgLocalQuarticLabels, ExteriorAlgebra.ιMulti_succ_apply,
    infraredLocalVector, Function.comp_def, Matrix.vecTail, Grassmann.pair, Grassmann.psiB,
    Grassmann.psiW, Grassmann.blackVector, Grassmann.whiteVector, mul_assoc]

/-- The retained quartic is nonzero: its normalized Berezin integral is
one in the pair convention. -/
theorem infraredLocalQuartic_ne_zero :
    Grassmann.pair (0 : Fin 2) 0 * Grassmann.pair (1 : Fin 2) 1 ≠ 0 := by
  have hQ : Grassmann.berezin 2
      (Grassmann.pair (0 : Fin 2) 0 * Grassmann.pair (1 : Fin 2) 1) = 1 := by
    simpa [List.ofFn_succ] using Grassmann.berezin_diagonal_pairs 2
  intro h
  rw [h, map_zero] at hQ
  exact zero_ne_one hQ

/-- Every ordered local quartic is a scalar multiple of the one source
quartic. Repeated flavors give zero; all other orders differ by the exterior
permutation sign. No arithmetic nonresonance is assumed (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredLocalWord_quartic_unique (α : Fin 4 → Fin 4) :
    ∃ c : ℂ, infraredLocalWord α =
      c • (Grassmann.pair (0 : Fin 2) 0 * Grassmann.pair (1 : Fin 2) 1) := by
  classical
  by_cases h : Function.Injective α
  · let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective α ⟨h, Finite.surjective_of_injective h⟩
    have hp := (ExteriorAlgebra.ιMulti ℂ 4).map_perm infraredLocalVector σ
    have heq : infraredLocalVector ∘ σ = infraredLocalVector ∘ α := rfl
    rw [heq] at hp
    refine ⟨(Equiv.Perm.sign σ : ℤ), ?_⟩
    simpa [infraredLocalWord, rgLocalQuarticLabels, Function.comp_def, Units.smul_def,
      ← infraredLocalWord_quartic, Int.cast_smul_eq_zsmul] using hp
  · exact ⟨0, by simp [infraredLocalWord_repeated α h]⟩

/-- A balanced quadratic label pair is black-white in one of its two
orders. Equal flavors leave precisely a same-flavor density, up to the
exterior sign (§5.4.1 [`sec:infrared-scales`]). The parity convention is the existing
pair order `black+, white+, black−, white−`. -/
theorem infraredLocalWord_quadratic_unique (a b : Fin 4)
    (hcolor : a.val % 2 ≠ b.val % 2) (hflavor : a.val / 2 = b.val / 2) :
    ∃ (ω : Fin 2) (c : ℂ),
      infraredLocalWord ![a, b] = c • Grassmann.pair ω ω := by
  fin_cases a <;> fin_cases b <;> norm_num at *
  all_goals
    simp only [infraredLocalWord, ExteriorAlgebra.ιMulti_succ_apply,
      Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.vecTail, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    norm_num [infraredLocalVector]
  · exact Or.inl ⟨1, by simp [Grassmann.pair, Grassmann.psiB, Grassmann.psiW,
      Grassmann.blackVector, Grassmann.whiteVector]⟩
  · refine Or.inl ⟨-1, ?_⟩
    simpa [Grassmann.pair, Grassmann.psiB, Grassmann.psiW,
      Grassmann.blackVector, Grassmann.whiteVector] using
      Grassmann.generator_anticommute 2 (Grassmann.whiteVector 0) (Grassmann.blackVector 0)
  · exact Or.inr ⟨1, by simp [Grassmann.pair, Grassmann.psiB, Grassmann.psiW,
      Grassmann.blackVector, Grassmann.whiteVector]⟩
  · refine Or.inr ⟨-1, ?_⟩
    simpa [Grassmann.pair, Grassmann.psiB, Grassmann.psiW,
      Grassmann.blackVector, Grassmann.whiteVector] using
      Grassmann.generator_anticommute 2 (Grassmann.whiteVector 1) (Grassmann.blackVector 1)

/-- A local monomial of degree at least six vanishes on the four local
fields even before its negative engineering dimension is used. -/
theorem infraredLocalWord_highDegree {n : ℕ} (α : Fin n → Fin 4) (hn : 4 < n) :
    infraredLocalWord α = 0 := by
  apply infraredLocalWord_repeated
  intro h
  have hc := Fintype.card_le_of_injective α h
  simp only [Fintype.card_fin] at hc
  omega

end TiltedIsing.Impl.RG
