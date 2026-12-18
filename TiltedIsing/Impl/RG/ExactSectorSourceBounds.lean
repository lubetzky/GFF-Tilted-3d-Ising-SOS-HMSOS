-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalCompletionBounds

/-! # Unit-torus sources for canonical interaction coefficients

The proof of Proposition 4.11 [`prop:exact-sector`], with the normalization of auxiliary weights.
Tiles are the black-triangle/orientation codes. The scalar below
is the coefficient of the paired Grassmann interaction monomial.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos Filter Topology
noncomputable section
open scoped BigOperators
local instance sourceBoundsTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The scalar multiplying a torus pattern's paired Grassmann monomial,
the proof of Proposition 4.11 [`prop:exact-sector`]. `a` is its full, thin, or fat coefficient;
sources and twists occur only in the displayed edge factors. -/
def exactSectorInteractionScalar {n Θ₁ Θ₂ : ℕ+}
    (a : ENNReal) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (ω : Fin 3 → ℝ) (y : Fin 3 → ℂ) (A : PeriodicTile n Θ₁ Θ₂ → ℂ) : ℂ :=
  (a.toReal : ℂ) * ∏ e ∈ P, (ω e.2 : ℂ) * y e.2 * Complex.exp (A e)

/-- The direct-source estimate does not require an inverse Kasteleyn
matrix and therefore includes singular twists (the proof of Proposition 4.11 [`prop:exact-sector`]). -/
theorem exactSectorInteractionScalar_norm_le {n Θ₁ Θ₂ : ℕ+}
    (a : ENNReal) (P F : Finset (PeriodicTile n Θ₁ Θ₂))
    (ω : Fin 3 → ℝ) (hω : ∀ r, 0 < ω r ∧ ω r ≤ 1)
    (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1)
    (A : PeriodicTile n Θ₁ Θ₂ → ℂ) (ρ : ℝ)
    (hA : ∀ e ∈ P ∩ F, ‖A e‖ ≤ ρ)
    (hzero : ∀ e ∈ P, e ∉ F → A e = 0) :
    ‖exactSectorInteractionScalar a P ω y A‖ ≤
      a.toReal * Real.exp (ρ * (P ∩ F).card) := by
  classical
  have hedge (e : PeriodicTile n Θ₁ Θ₂) :
      ‖(ω e.2 : ℂ) * y e.2 * Complex.exp (A e)‖ ≤ ‖Complex.exp (A e)‖ := by
    rw [norm_mul, norm_mul, hy, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hω e.2).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hω e.2).2
  have hprod : (∏ e ∈ P, ‖Complex.exp (A e)‖) =
      ∏ e ∈ P ∩ F, ‖Complex.exp (A e)‖ := by
    symm
    apply Finset.prod_subset Finset.inter_subset_left
    intro e he hnot
    have hf : e ∉ F := fun hf => hnot (Finset.mem_inter.mpr ⟨he,hf⟩)
    simp [hzero e he hf]
  have hsource : (∏ e ∈ P, ‖Complex.exp (A e)‖) ≤
      Real.exp (ρ * (P ∩ F).card) := by
    rw [hprod]
    calc
      _ ≤ ∏ _e ∈ P ∩ F, Real.exp ρ :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun e he => (Complex.norm_exp_le_exp_norm _).trans
            (Real.exp_le_exp.mpr (hA e he)))
      _ = _ := by rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
  unfold exactSectorInteractionScalar
  rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left
    ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun e _ => hedge e)).trans hsource)
    ENNReal.toReal_nonneg

/-- `prop:exact-sector#torus-source-bound`, the proof of Proposition 4.11 [`prop:exact-sector`].
The canonical thin and fat scalar bounds acquire precisely the direct
source factor. Auxiliary weights are arbitrary in `(0,1]`; phases
are arbitrary on the unit torus. The coefficients are independent of
both and are those of the actual canonical definition. -/
theorem exactSector_torusSourceBound :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
      ∀ (n Θ₁ Θ₂ : ℕ+) (P F : Finset (PeriodicTile n Θ₁ Θ₂)),
      ((honeycombTorus n Θ₁ Θ₂).induce
        (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
      ∀ (ω : Fin 3 → ℝ), (∀ r, 0 < ω r ∧ ω r ≤ 1) →
      ∀ (y : Fin 3 → ℂ), (∀ r, ‖y r‖ = 1) →
      ∀ (A : PeriodicTile n Θ₁ Θ₂ → ℂ) (ρ : ℝ),
      (∀ e ∈ P ∩ F, ‖A e‖ ≤ ρ) →
      (∀ e ∈ P, e ∉ F → A e = 0) →
      let a := canonicalCoefficients K hK β hR P
      ‖exactSectorInteractionScalar a.2.1 P ω y A‖ ≤
          Real.exp (-c * β ^ (2/5 : ℝ) * P.card) * Real.exp (ρ * (P ∩ F).card) ∧
      ‖exactSectorInteractionScalar a.2.2 P ω y A‖ ≤
          Real.exp (C * Real.exp (-β/64) * P.card) * Real.exp (ρ * (P ∩ F).card) := by
  obtain ⟨c,C,hc,hC,hbounds⟩ := canonicalCompletion_numericalBounds
  refine ⟨c,C,hc,hC,?_⟩
  intro K hK
  filter_upwards [hbounds K hK] with β hβ
  obtain ⟨hR,hbounds⟩ := hβ
  refine ⟨hR,?_⟩
  intro n Θ₁ Θ₂ P F hP ω hω y hy A ρ hA hzero
  obtain ⟨_,ht,hf,_⟩ := hbounds n Θ₁ Θ₂ P hP
  have bound (a : ENNReal) (b : ℝ) (hab : a ≤ ENNReal.ofReal b) (hb : 0 ≤ b) :
      ‖exactSectorInteractionScalar a P ω y A‖ ≤ b * Real.exp (ρ * (P ∩ F).card) := by
    apply (exactSectorInteractionScalar_norm_le a P F ω hω y hy A ρ hA hzero).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hab).trans_eq (ENNReal.toReal_ofReal hb)
  exact ⟨bound _ _ ht (Real.exp_pos _).le, bound _ _ hf (Real.exp_pos _).le⟩

/-! ## Statement — `prop:exact-sector#torus-source-bound`

```lean
theorem exactSector_torusSourceBound:
 ∃ c C: ℝ, 0 < c ∧ 0 < C ∧
 ∀ (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K),
 ∀ᶠ β : ℝ in atTop, ∃ hR: 2 ≤ historyRadius β,
 ∀ (n Θ₁ Θ₂ : ℕ+) (P F: Finset (PeriodicTile n Θ₁ Θ₂)),
 ((honeycombTorus n Θ₁ Θ₂).induce
 (periodicPatternSupport n Θ₁ Θ₂ P: Set _)).Connected →
 ∀ (ω : Fin 3 → ℝ), (∀ r, 0 < ω r ∧ ω r ≤ 1) →
 ∀ (y: Fin 3 → ℂ), (∀ r, ‖y r‖ = 1) →
 ∀ (A: PeriodicTile n Θ₁ Θ₂ → ℂ) (ρ : ℝ),
 (∀ e ∈ P ∩ F, ‖A e‖ ≤ ρ) →
 (∀ e ∈ P, e ∉ F → A e = 0) →
 let a := canonicalCoefficients K hK β hR P
 ‖exactSectorInteractionScalar a.2.1 P ω y A‖ ≤
 Real.exp (-c * β ^ (2/5 : ℝ) * P.card) * Real.exp (ρ * (P ∩ F).card) ∧
 ‖exactSectorInteractionScalar a.2.2 P ω y A‖ ≤
 Real.exp (C * Real.exp (-β/64) * P.card) * Real.exp (ρ * (P ∩ F).card)
```

- Absolute constants: `∃ c C`, before slope set, temperature, torus, pattern or source.
- Canonical temperature regime: `∀ K hK, ∀ᶠ β ... ∃ hR`; the actual `canonicalCoefficients` are used.
- Every interaction monomial: `n Θ₁ Θ₂ P` and induced-support connectedness.
- Finite source set and source radius: `F`, `ρ`, `hA`, and `hzero`.
- Positive auxiliary weights, normalized for this clause: `ω`, `0 < ω r ∧ ω r ≤ 1`.
- Unit-torus twists, including singular ones: `y` with `‖y r‖ = 1`; no matrix invertibility hypothesis.
- Thin and fat bounds: the two final inequalities, with the respective canonical parts.
- Exact direct-source factor: `Real.exp (ρ * (P ∩ F).card)` in both inequalities.
- Independence from twists: `canonicalCoefficients` has no `ω`, `y` or `A` argument.
- Scalar monomial: `exactSectorInteractionScalar` multiplies the coefficient by the edge weights, twists and exponential sources.
-/

end
end TiltedIsing.Impl.RG
