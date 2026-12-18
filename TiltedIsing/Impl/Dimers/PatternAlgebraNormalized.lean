-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.PatternAlgebraIdentity
import Mathlib.Tactic

/-!
# Normalized finite pattern identity

The common-phase normalization in the proof of Lemma 4.2 [`lem:pattern-algebra`]. The phase is a
hypothesis of the normalized clause; this module does not
assert a Kasteleyn theorem for planar regions.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Grassmann
open Classical

/-!
### Statement — `eq:normalized-grassmann`

Lean statement, verbatim:

```lean
theorem normalizedGrassmannIdentity {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K : Fin n × Fin n → ℂ)
    (hK : Matrix.det (bipartiteSourceKernel G K 0) ≠ 0) :
    bipartitePatternMatchingSum c K 0 =
      bipartitePatternBerezinIntegral c K 0 ∧
    bipartitePatternBerezinIntegral c K 0 =
      Matrix.det (bipartiteSourceKernel G K 0) *
        gaussianExpectation (bipartiteSourceKernel G K 0) hK
          (bipartitePatternPotentialExp c K 0)
```

- Finite bipartite graph and pattern interaction: `{G}`, `c`, and the signed exact matching
  sum are quantified in the statement.
- Invertible quadratic kernel: `hK` is determinant nonvanishing for the zero-extended kernel.
- Interaction multiplies matching weights: `bipartitePatternPotentialExp c K 0` is the
  interaction insertion; the finite pattern identity identifies its Berezin integral with the
  signed matching sum.
- Berezin orientation: the `berezin` and `bilinearExp` conventions make the free
  integral exactly `det K`.
- Partition-to-integral conclusion: the first conjunct.
- Integral-to-normalized-expectation conclusion: the second conjunct.

The formula is proved for any finite bipartite graph and therefore specializes to the finite
planar Kasteleyn setting of eq. (5.3) [`eq:normalized-grassmann`].
-/

/-- The normalized finite Grassmann representation of eq. (5.3) [`eq:normalized-grassmann`], written as the signed
perfect-matching sum and proved for every finite bipartite graph. -/
theorem normalizedGrassmannIdentity {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K : Fin n × Fin n → ℂ)
    (hK : Matrix.det (bipartiteSourceKernel G K 0) ≠ 0) :
    bipartitePatternMatchingSum c K 0 =
      bipartitePatternBerezinIntegral c K 0 ∧
    bipartitePatternBerezinIntegral c K 0 =
      Matrix.det (bipartiteSourceKernel G K 0) *
        gaussianExpectation (bipartiteSourceKernel G K 0) hK
          (bipartitePatternPotentialExp c K 0) := by
  constructor
  · exact (bipartitePatternBerezinIdentity c K 0).symm
  · unfold bipartitePatternBerezinIntegral
    rw [bipartiteGrassmannExponential_eq_free_mul]
    exact berezin_rewriting_exp_left (bipartiteSourceKernel G K 0) hK
      (bipartitePatternPotentialExp c K 0)

/-- Any terminating complex exponential series agrees with the nilpotent exponential. -/
theorem bipartiteFiniteExp_eq_nilpotent_exp {n d : ℕ} (x : Algebra n)
    (hx : x ^ d = 0) : finiteExp d x = IsNilpotent.exp x := by
  rw [finiteExp, IsNilpotent.exp_eq_sum hx]
  apply Finset.sum_congr rfl
  intro k _
  calc
    ((Nat.factorial k : ℂ)⁻¹) • x ^ k =
        (((Nat.factorial k : ℚ)⁻¹ : ℂ) • x ^ k) := by congr 1
    _ = ((Nat.factorial k : ℚ)⁻¹) • x ^ k := by
      rw [← Rat.cast_inv]
      exact grassmann_rat_smul _ _

/-- The quadratic exponential is the exact nilpotent exponential of its bilinear
form. -/
theorem bipartiteBilinearExp_eq_nilpotent_exp {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) :
    bilinearExp n K = IsNilpotent.exp (bilinearForm n K) :=
  bipartiteFiniteExp_eq_nilpotent_exp _ (bilinearForm_pow_eq_zero K)

/-- Exponential addition for two quadratic kernels, without invertibility assumptions. -/
theorem bipartiteBilinearExp_add {n : ℕ}
    (K L : Matrix (Fin n) (Fin n) ℂ) :
    bilinearExp n (K + L) = bilinearExp n K * bilinearExp n L := by
  simp only [bipartiteBilinearExp_eq_nilpotent_exp, bilinearForm_add]
  exact IsNilpotent.exp_add_of_commute (bilinearForm_commute K _)
    ⟨_, bilinearForm_pow_eq_zero K⟩ ⟨_, bilinearForm_pow_eq_zero L⟩

/-- The interaction potential is nilpotent: its finite list of summands consists of
commuting square-zero even monomials. -/
theorem bipartitePatternPotential_nilpotent {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) :
    bipartitePatternPotential c K A ^
      ((bipartitePatternPotentialTerms c K A).length + 1) = 0 := by
  change (bipartitePatternPotentialTerms c K A).sum ^ _ = 0
  apply list_sum_sq_zero_pow
  · intro x hx y _
    obtain ⟨P, _, rfl⟩ := List.mem_map.mp hx
    exact (bipartitePatternGrassmannMonomial_commute P K A y).smul_left (c P)
  · intro x hx
    obtain ⟨P, _, rfl⟩ := List.mem_map.mp hx
    rw [smul_pow, bipartitePatternGrassmannMonomial_sq_zero, smul_zero]

/-- The interaction exponential is exactly the exponential of `V_A`. -/
theorem bipartitePatternPotentialExp_eq_nilpotent_exp {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) :
    bipartitePatternPotentialExp c K A = IsNilpotent.exp (bipartitePatternPotential c K A) :=
  bipartiteFiniteExp_eq_nilpotent_exp _ (bipartitePatternPotential_nilpotent c K A)

/-- The separately retained free source `J_A = ∑ K(e)(exp(A(e))-1) ψ_b ψ_w`
of Lemma 4.2 [`lem:pattern-algebra`]. -/
noncomputable def bipartiteFreeSource {n : ℕ} (G : FiniteBipartiteGraph n)
    (K A : Fin n × Fin n → ℂ) : Algebra n :=
  bilinearForm n (bipartiteSourceKernel G K A - bipartiteSourceKernel G K 0)

/-- The source-plus-interaction exponent is nilpotent on its entire declared carrier. -/
theorem bipartiteSourceInteraction_isNilpotent {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) :
    IsNilpotent (bipartiteFreeSource G K A + bipartitePatternPotential c K A) := by
  exact (bilinearForm_commute _ _).isNilpotent_add
    ⟨_, bilinearForm_pow_eq_zero _⟩ ⟨_, bipartitePatternPotential_nilpotent c K A⟩

/-- The exact exponential `exp(J_A + V_A)` in the normalized clause (Lemma 4.2 [`lem:pattern-algebra`]).
The sum is nilpotent on the whole carrier, as established by the factorization below. -/
noncomputable def bipartiteSourceInteractionExponential {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) : Algebra n :=
  IsNilpotent.exp (bipartiteFreeSource G K A + bipartitePatternPotential c K A)

/-- Factoring the source interaction exponential uses even pair commutation only. -/
theorem bipartiteSourceInteractionExponential_eq_prod {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) :
    bipartiteSourceInteractionExponential c K A =
      bilinearExp n (bipartiteSourceKernel G K A - bipartiteSourceKernel G K 0) *
        bipartitePatternPotentialExp c K A := by
  rw [bipartiteSourceInteractionExponential, bipartiteFreeSource,
    bipartiteBilinearExp_eq_nilpotent_exp, bipartitePatternPotentialExp_eq_nilpotent_exp]
  exact IsNilpotent.exp_add_of_commute (bilinearForm_commute _ _)
    ⟨_, bilinearForm_pow_eq_zero _⟩ ⟨_, bipartitePatternPotential_nilpotent c K A⟩

/-- Multiplying `exp(J_A + V_A)` by the free exponential recovers the sourced interacting
exponential appearing in the unnormalized identity. -/
theorem bipartiteSourceInteractionExponential_mul_free {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) :
    bipartiteSourceInteractionExponential c K A *
        bilinearExp n (bipartiteSourceKernel G K 0) =
      bipartiteGrassmannExponential c K A := by
  rw [← (bilinearExp_commute (bipartiteSourceKernel G K 0)
    (bipartiteSourceInteractionExponential c K A)).eq,
    bipartiteSourceInteractionExponential_eq_prod,
    ← mul_assoc, ← bipartiteBilinearExp_add]
  have hk : bipartiteSourceKernel G K 0 +
      (bipartiteSourceKernel G K A - bipartiteSourceKernel G K 0) =
      bipartiteSourceKernel G K A := by abel
  rw [hk, bipartiteGrassmannExponential_eq_free_mul]

/-- The nonnegative free dimer weight `∏ |K(e)|` of a matching, embedded into `ℂ`. -/
noncomputable def bipartiteMatchingMagnitude {n : ℕ} {G : FiniteBipartiteGraph n}
    (K : Fin n × Fin n → ℂ) (M : BipartitePerfectMatching G) : ℂ :=
  (∏ b, ‖K (b, M.1 b)‖ : ℝ)

/-- The common Kasteleyn phase premise of the normalized source clause, the proof of Lemma 4.2 [`lem:pattern-algebra`].
The geometric theorem providing this premise is a separate input. -/
def CommonBipartiteKasteleynPhase {n : ℕ} (G : FiniteBipartiteGraph n)
    (K : Fin n × Fin n → ℂ) (θ : ℂ) : Prop :=
  ∀ M : BipartitePerfectMatching G,
    (Equiv.Perm.sign M.1 : ℂ) * (∏ b, K (b, M.1 b)) =
      θ * bipartiteMatchingMagnitude K M

/-- The free dimer expectation, explicitly as its finite normalized weighted matching sum
(the proof of Lemma 4.2 [`lem:pattern-algebra`]). The nonvanishing required for the source use is stated in the theorem. -/
noncomputable def bipartiteFreeExpectation {n : ℕ} {G : FiniteBipartiteGraph n}
    (K : Fin n × Fin n → ℂ) (f : BipartitePerfectMatching G → ℂ) : ℂ :=
  (∑ M, bipartiteMatchingMagnitude K M * f M) /
    (∑ M : BipartitePerfectMatching G, bipartiteMatchingMagnitude K M)

/-- Common phase turns the signed matching integral into the unnormalized positive-weight
expectation times that phase. -/
theorem bipartitePatternMatchingSum_of_commonPhase {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) (θ : ℂ)
    (hphase : CommonBipartiteKasteleynPhase G K θ) :
    bipartitePatternMatchingSum c K A = θ *
      ∑ M : BipartitePerfectMatching G, bipartiteMatchingMagnitude K M *
        (bipartitePatternPolynomial c M * Complex.exp (bipartiteMatchingSourceSum M A)) := by
  unfold bipartitePatternMatchingSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M _
  rw [bipartiteMatchingTerm, hphase M]
  ring

/-- At zero sources, the determinant is the common phase times the free dimer partition
function (the proof of Lemma 4.2 [`lem:pattern-algebra`]). -/
theorem bipartiteFreeDeterminant_of_commonPhase {n : ℕ}
    {G : FiniteBipartiteGraph n} (K : Fin n × Fin n → ℂ) (θ : ℂ)
    (hphase : CommonBipartiteKasteleynPhase G K θ) :
    (bipartiteSourceKernel G K 0).det =
      θ * ∑ M : BipartitePerfectMatching G, bipartiteMatchingMagnitude K M := by
  rw [bipartite_det_eq_sum]
  have hs := bipartitePermSum_eq_matchingSum G K 0 (fun _ => 1)
  simp only [mul_one] at hs
  rw [hs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M _
  simp only [bipartiteMatchingTerm, bipartiteMatchingSourceSum, Pi.zero_apply,
    Finset.sum_const_zero, Complex.exp_zero, mul_one]
  exact hphase M

/-- The normalized finite identity of Lemma 4.2 [`lem:pattern-algebra`], under the source clause's common-phase
premise. Kernel nonvanishing is used only for normalization. -/
theorem bipartitePatternNormalizedIdentity {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) (θ : ℂ)
    (hphase : CommonBipartiteKasteleynPhase G K θ)
    (hK : (bipartiteSourceKernel G K 0).det ≠ 0) :
    bipartiteFreeExpectation K (fun M =>
      bipartitePatternPolynomial c M * Complex.exp (bipartiteMatchingSourceSum M A)) =
    gaussianExpectation (bipartiteSourceKernel G K 0) hK
      (bipartiteSourceInteractionExponential c K A) := by
  rw [gaussianExpectation, bipartiteSourceInteractionExponential_mul_free]
  change _ = bipartitePatternBerezinIntegral c K A / _
  rw [bipartitePatternBerezinIdentity, bipartitePatternMatchingSum_of_commonPhase c K A θ hphase,
    bipartiteFreeDeterminant_of_commonPhase K θ hphase]
  have hθ : θ ≠ 0 := by
    intro h
    apply hK
    rw [bipartiteFreeDeterminant_of_commonPhase K θ hphase, h, zero_mul]
  rw [mul_div_mul_left _ _ hθ]
  rfl

end TiltedIsing.Impl.Dimers

end
