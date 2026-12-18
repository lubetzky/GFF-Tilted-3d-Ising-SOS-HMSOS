-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution
public import TiltedIsing.Impl.RG.TorusFirstTreesActualExpansion
public import TiltedIsing.Impl.RG.GrassmannGaussianAddition
import Mathlib.Tactic

/-! # Actual all-mode Gaussian convolution nodes on the torus

The reduced node integrates a fast field on every shifted quotient character with covariance
`(1-χ)/μ`, and retains a slow field only on positive-cutoff characters. At `χ=1`, including
`μ=0`, the slow quadratic term is kept in the unnormalized Berezin polynomial. At `χ=0` the
slow coordinate is absent. This is the source's Gaussian-convolution carrier, distinct from the
zero-cutoff-only mode permutation (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Lozenge.TorusPatterns

/-- The torus modes with nonzero slow cutoff. Since the cutoff takes values in `[0,1]`, these
are exactly the modes where the source retains a slow field. -/
abbrev TorusFirstTreesSlowModeIndex (T : RGTorusShape)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :=
  {i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) //
    0 < torusFirstStepActualModeCutoff C y
      ((torusFirstStepCharacterModeIndex T).symm i)}

/-- The actual first-integration fast covariance on every shifted quotient character. Its
diagonal entries are the multiplier `(1-χ)/μ`, including the zero value at `χ=1`. -/
@[expose] noncomputable def torusFirstTreesActualFastModeCovariance
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ :=
  Matrix.diagonal fun i =>
    firstIntegrationFastMultiplier C
      (torusFirstStepActualModeMomentum y
        ((torusFirstStepCharacterModeIndex T).symm i))

/-- The slow quadratic matrix on the positive-cutoff modes. Its total formula includes the
zero quadratic coefficient at a zero mode (`χ=1`, `μ=0`) without dividing by `μ`. -/
@[expose] noncomputable def torusFirstTreesActualSlowModeKernel
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    Matrix (Fin (Fintype.card (TorusFirstTreesSlowModeIndex T C y)))
      (Fin (Fintype.card (TorusFirstTreesSlowModeIndex T C y))) ℂ := by
  let S := TorusFirstTreesSlowModeIndex T C y
  exact Matrix.diagonal fun i =>
    singularTwistSlowKernel
      (rgBerezinModeSymbol C.weights y
        ((torusFirstStepCharacterModeIndex T).symm ((Fintype.equivFin S).symm i)))
      (torusFirstStepActualModeCutoff C y
        ((torusFirstStepCharacterModeIndex T).symm ((Fintype.equivFin S).symm i))) 0 0

/-- On every actual shifted quotient character, the fast covariance entry times the actual
`rgBerezinTorusKernel` eigenvalue is `1-χ`. This is the modewise covariance splitting identity
used by the all-character convolution, including the total value at a zero mode. -/
theorem torusFirstTreesActualFastCovariance_symbol
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    rgBerezinModeSymbol C.weights y η *
        firstIntegrationFastMultiplier C (torusFirstStepActualModeMomentum y η) =
      ((1 - torusFirstStepActualModeCutoff C y η : ℝ) : ℂ) := by
  let q := torusFirstStepActualModeMomentum y η
  have hq : q ∈ momentumSquare := by
    simpa [q] using torusFirstStepActualModeMomentum_mem y η
  have hsymbol := rgBerezinModeSymbol_eq_kasteleyn C.weights y hy hy₁ hy₂ η
  simpa [q, torusFirstStepActualModeMomentum, torusFirstStepActualModeCutoff,
    hsymbol] using correctFastCovariance_symbol C q hq

/-! ## Actual all-character fast covariance

Lean statement (verbatim):

```lean
theorem torusFirstTreesActualFastCovariance_symbol
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    rgBerezinModeSymbol C.weights y η *
        firstIntegrationFastMultiplier C (torusFirstStepActualModeMomentum y η) =
      ((1 - torusFirstStepActualModeCutoff C y η : ℝ) : ℂ)
```

- Cutoff and torus twist: `C`, `T`, and `η` specify the actual shifted quotient character.
- Boundary phases: `y`, `hy`, `hy₁`, and `hy₂` identify the actual `rgBerezinTorusKernel` symbol.
- Fast covariance: the multiplier is the `(1-χ)/μ` with its total value at the two zeros.
- Conclusion: its product with the actual quadratic eigenvalue is `1-χ` on every character.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`]; the symbol identity is the actual mode diagonalization of `rgBerezinTorusKernel`.
-/

/-- A zero of the actual torus quadratic symbol is retained among the slow modes of the
all-character convolution. Its fast covariance and slow quadratic coefficient both have total
value zero, so the slow Berezin polynomial is not normalized by that mode. -/
theorem torusFirstTreesActual_zeroSymbol_mode_retained
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ)
    (hμ : rgBerezinModeSymbol C.weights y η = 0) :
    torusFirstStepActualModeCutoff C y η = 1 ∧
      (let i := torusFirstStepCharacterModeIndex T η
       0 < torusFirstStepActualModeCutoff C y
         ((torusFirstStepCharacterModeIndex T).symm i)) ∧
      firstIntegrationFastMultiplier C (torusFirstStepActualModeMomentum y η) = 0 ∧
      singularTwistSlowKernel (rgBerezinModeSymbol C.weights y η)
        (torusFirstStepActualModeCutoff C y η) 0 0 = 0 := by
  let q := torusFirstStepActualModeMomentum y η
  have hq : q ∈ momentumSquare := by
    simpa [q] using torusFirstStepActualModeMomentum_mem y η
  have hsymbol := rgBerezinModeSymbol_eq_kasteleyn C.weights y hy hy₁ hy₂ η
  have hμq : kasteleynSymbol C.weights q = 0 := by
    simpa [q, torusFirstStepActualModeMomentum] using hsymbol.symm.trans hμ
  have hchi_le := (C.chi_range q).2
  have hchi_ge : 1 ≤ C.chi q := by
    by_contra hnot
    have hlt : C.chi q < 1 := lt_of_not_ge hnot
    exact (singularTwist_symbol_ne_zero_of_cutoff_lt_one C q hq hlt) hμq
  have hchi : C.chi q = 1 := le_antisymm hchi_le hchi_ge
  have hcut : torusFirstStepActualModeCutoff C y η = 1 := by
    simpa [q, torusFirstStepActualModeCutoff, torusFirstStepActualModeMomentum] using hchi
  have hfast : firstIntegrationFastMultiplier C q = 0 := by
    unfold firstIntegrationFastMultiplier
    rw [hchi]
    simp
  let i := torusFirstStepCharacterModeIndex T η
  have hslow : 0 < torusFirstStepActualModeCutoff C y
      ((torusFirstStepCharacterModeIndex T).symm i) := by
    simpa [i] using (show 0 < torusFirstStepActualModeCutoff C y η by
      rw [hcut]
      norm_num)
  refine ⟨hcut, ?_, ?_, ?_⟩
  · exact hslow
  · simpa [q, torusFirstStepActualModeMomentum] using hfast
  · rw [hμ, hcut]
    simp [singularTwistSlowKernel]

/-! ## Zero mode in the all-character convolution

Lean statement (verbatim):

```lean
theorem torusFirstTreesActual_zeroSymbol_mode_retained
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ)
    (hμ : rgBerezinModeSymbol C.weights y η = 0) :
    torusFirstStepActualModeCutoff C y η = 1 ∧
      (let i := torusFirstStepCharacterModeIndex T η
       0 < torusFirstStepActualModeCutoff C y
         ((torusFirstStepCharacterModeIndex T).symm i)) ∧
      firstIntegrationFastMultiplier C (torusFirstStepActualModeMomentum y η) = 0 ∧
      singularTwistSlowKernel (rgBerezinModeSymbol C.weights y η)
        (torusFirstStepActualModeCutoff C y η) 0 0 = 0
```

- Actual mode and zero-symbol hypothesis: `η` and `hμ` identify a vanishing eigenvalue of `rgBerezinTorusKernel`.
- Boundary twist and cutoff: `C`, `y`, and the phase hypotheses determine the actual shifted character and cutoff value.
- Slow retention: the positive cutoff clause places the actual mode in `TorusFirstTreesSlowModeIndex`.
- Fast degeneracy: the multiplier has total value zero at this mode.
- Zero quadratic coefficient: the slow kernel entry is zero without division by the vanished symbol.
- Source: Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

/-- On every nonzero actual mode, the all-character fast covariance and the retained slow
covariance add to the original covariance. At a zero symbol the separate conclusion records
the degenerate case: the mode is fully slow and both the fast covariance and slow quadratic
coefficient vanish (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTreesActualFastSlowCovariance_split
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    (rgBerezinModeSymbol C.weights y η ≠ 0 →
      firstIntegrationFastMultiplier C (torusFirstStepActualModeMomentum y η) +
        (torusFirstStepActualModeCutoff C y η : ℂ) /
          rgBerezinModeSymbol C.weights y η =
        (rgBerezinModeSymbol C.weights y η)⁻¹) ∧
    (rgBerezinModeSymbol C.weights y η = 0 →
      torusFirstStepActualModeCutoff C y η = 1 ∧
        firstIntegrationFastMultiplier C (torusFirstStepActualModeMomentum y η) = 0 ∧
        singularTwistSlowKernel (rgBerezinModeSymbol C.weights y η)
          (torusFirstStepActualModeCutoff C y η) 0 0 = 0) := by
  refine ⟨?_, ?_⟩
  · intro hμ
    let μ := rgBerezinModeSymbol C.weights y η
    let χ := torusFirstStepActualModeCutoff C y η
    have hsplit := torusFirstTreesActualFastCovariance_symbol C y hy hy₁ hy₂ η
    change firstIntegrationFastMultiplier C (torusFirstStepActualModeMomentum y η) +
        (χ : ℂ) / μ = μ⁻¹
    have hμ' : μ ≠ 0 := hμ
    field_simp [hμ']
    calc
      firstIntegrationFastMultiplier C (torusFirstStepActualModeMomentum y η) * μ +
          (χ : ℂ) = μ * firstIntegrationFastMultiplier C
            (torusFirstStepActualModeMomentum y η) + (χ : ℂ) := by
              rw [mul_comm]
      _ = (1 - (χ : ℝ) : ℂ) + (χ : ℂ) := by
            rw [hsplit]
            push_cast
            rfl
      _ = 1 := by ring
  · intro hμ
    obtain ⟨hχ, _, hfast, hslow⟩ :=
      torusFirstTreesActual_zeroSymbol_mode_retained C y hy hy₁ hy₂ η hμ
    exact ⟨hχ, hfast, hslow⟩

/-! ## All-mode covariance split

Lean statement (verbatim):

```lean
theorem torusFirstTreesActualFastSlowCovariance_split
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    (rgBerezinModeSymbol C.weights y η ≠ 0 →
      firstIntegrationFastMultiplier C (torusFirstStepActualModeMomentum y η) +
        (torusFirstStepActualModeCutoff C y η : ℂ) /
          rgBerezinModeSymbol C.weights y η =
        (rgBerezinModeSymbol C.weights y η)⁻¹) ∧
    (rgBerezinModeSymbol C.weights y η = 0 →
      torusFirstStepActualModeCutoff C y η = 1 ∧
        firstIntegrationFastMultiplier C (torusFirstStepActualModeMomentum y η) = 0 ∧
        singularTwistSlowKernel (rgBerezinModeSymbol C.weights y η)
          (torusFirstStepActualModeCutoff C y η) 0 0 = 0)
```

- Nonzero modes: the source fast covariance plus the slow covariance `χ/μ` equals the
  original covariance `1/μ`; no restriction to the zero-cutoff subset is made.
- Zero modes: the cutoff is one, the fast multiplier is zero, and the slow quadratic
  coefficient stays zero.
- Actual spectrum: `η` is any shifted quotient character of the actual `rgBerezinTorusKernel`.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

/-- Shifted quotient modes with a nonzero actual `rgBerezinTorusKernel` symbol. The singular
zero-symbol modes are deliberately excluded from normalized Gaussian addition and remain in
the unnormalized slow Berezin integral (Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
abbrev TorusFirstTreesNonzeroSymbolModeIndex (T : RGTorusShape)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :=
  {i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) //
    rgBerezinModeSymbol C.weights y
      ((torusFirstStepCharacterModeIndex T).symm i) ≠ 0}

/-- The fast covariance restricted to shifted modes where the quadratic coefficient is
nonzero. -/
@[expose] noncomputable def torusFirstTreesActualNonzeroFastCovariance
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    Matrix (Fin (Fintype.card (TorusFirstTreesNonzeroSymbolModeIndex T C y)))
      (Fin (Fintype.card (TorusFirstTreesNonzeroSymbolModeIndex T C y))) ℂ :=
  Matrix.diagonal fun i =>
    firstIntegrationFastMultiplier C
      (torusFirstStepActualModeMomentum y
        ((torusFirstStepCharacterModeIndex T).symm
          ((Fintype.equivFin (TorusFirstTreesNonzeroSymbolModeIndex T C y)).symm i).1))

/-- The slow covariance on the same nonsingular shifted modes. -/
@[expose] noncomputable def torusFirstTreesActualNonzeroSlowCovariance
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    Matrix (Fin (Fintype.card (TorusFirstTreesNonzeroSymbolModeIndex T C y)))
      (Fin (Fintype.card (TorusFirstTreesNonzeroSymbolModeIndex T C y))) ℂ :=
  Matrix.diagonal fun i =>
    (torusFirstStepActualModeCutoff C y
      ((torusFirstStepCharacterModeIndex T).symm
        ((Fintype.equivFin (TorusFirstTreesNonzeroSymbolModeIndex T C y)).symm i).1) : ℂ) /
      rgBerezinModeSymbol C.weights y
        ((torusFirstStepCharacterModeIndex T).symm
          ((Fintype.equivFin (TorusFirstTreesNonzeroSymbolModeIndex T C y)).symm i).1)

/-- The original normalized covariance on the nonsingular shifted modes. -/
@[expose] noncomputable def torusFirstTreesActualNonzeroTotalCovariance
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    Matrix (Fin (Fintype.card (TorusFirstTreesNonzeroSymbolModeIndex T C y)))
      (Fin (Fintype.card (TorusFirstTreesNonzeroSymbolModeIndex T C y))) ℂ :=
  Matrix.diagonal fun i =>
    (rgBerezinModeSymbol C.weights y
      ((torusFirstStepCharacterModeIndex T).symm
        ((Fintype.equivFin (TorusFirstTreesNonzeroSymbolModeIndex T C y)).symm i).1))⁻¹

/-- On the nonsingular shifted spectrum, the all-mode fast covariance and the slow covariance
`χ/μ` add to the original covariance `1/μ`. The excluded zero-symbol modes are retained by the
unnormalized slow integral instead (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTreesActualNonzeroCovariance_add
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1) :
    torusFirstTreesActualNonzeroFastCovariance (T := T) C y +
        torusFirstTreesActualNonzeroSlowCovariance (T := T) C y =
      torusFirstTreesActualNonzeroTotalCovariance (T := T) C y := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    let u : TorusFirstTreesNonzeroSymbolModeIndex T C y :=
      (Fintype.equivFin (TorusFirstTreesNonzeroSymbolModeIndex T C y)).symm i
    let η := (torusFirstStepCharacterModeIndex T).symm u.1
    have hsplit := torusFirstTreesActualFastSlowCovariance_split C y hy hy₁ hy₂ η
    have hμ : rgBerezinModeSymbol C.weights y η ≠ 0 := u.2
    simpa [torusFirstTreesActualNonzeroFastCovariance,
      torusFirstTreesActualNonzeroSlowCovariance,
      torusFirstTreesActualNonzeroTotalCovariance, u, η] using hsplit.1 hμ
  · simp [torusFirstTreesActualNonzeroFastCovariance,
      torusFirstTreesActualNonzeroSlowCovariance,
      torusFirstTreesActualNonzeroTotalCovariance, hij]

/-! ## Nonsingular-mode covariance addition

Lean statement (verbatim):

```lean
theorem torusFirstTreesActualNonzeroCovariance_add
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1) :
    torusFirstTreesActualNonzeroFastCovariance (T := T) C y +
        torusFirstTreesActualNonzeroSlowCovariance (T := T) C y =
      torusFirstTreesActualNonzeroTotalCovariance (T := T) C y
```

- Twist and cutoff: `C`, `y`, `hy`, `hy₁`, and `hy₂` specify the source's actual shifted
  quotient-character spectrum.
- Mode carrier: each matrix is indexed by exactly those modes with nonzero actual quadratic
  coefficient; no nonzero-symbol premise is added to an individual source mode.
- Fast covariance: the first summand is the `(1-χ)/μ` multiplier on every mode in this
  nonsingular carrier.
- Slow covariance: the second summand is `χ/μ` on that same carrier.
- Conclusion: the two covariances sum to the original `1/μ`; zero-symbol modes remain outside
  normalized Gaussian addition and in the unnormalized slow integral.
- Source: Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

/-- Gaussian addition on the actual nonzero shifted modes of `rgBerezinTorusKernel`. The
zero-symbol modes are intentionally not normalized by this identity. -/
theorem torusFirstTreesActualNonzeroGaussianAddition
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (F : Algebra (Fintype.card (TorusFirstTreesNonzeroSymbolModeIndex T C y))) :
    gaussianCovarianceFunctional
        (torusFirstTreesActualNonzeroTotalCovariance (T := T) C y) F =
      gaussianCovarianceFunctional
        (firstStepGaussianAdditionDirectSumCovariance
          (torusFirstTreesActualNonzeroFastCovariance (T := T) C y)
          (torusFirstTreesActualNonzeroSlowCovariance (T := T) C y))
        (ExteriorAlgebra.map
          (firstStepGaussianAdditionFieldMap
            (Fintype.card (TorusFirstTreesNonzeroSymbolModeIndex T C y))) F) := by
  rw [← torusFirstTreesActualNonzeroCovariance_add C y hy hy₁ hy₂]
  exact firstStepGaussianAddition
    (torusFirstTreesActualNonzeroFastCovariance C y)
    (torusFirstTreesActualNonzeroSlowCovariance C y) F

/-- The free quadratic kernel on exactly the nonsingular shifted characters. Zero-symbol modes
are external coefficients and are therefore excluded from this determinant. -/
@[expose] noncomputable def torusFirstTreesActualNonzeroKernel
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    Matrix (Fin (Fintype.card (TorusFirstTreesNonzeroSymbolModeIndex T C y)))
      (Fin (Fintype.card (TorusFirstTreesNonzeroSymbolModeIndex T C y))) ℂ :=
  Matrix.diagonal fun i =>
    rgBerezinModeSymbol C.weights y
      ((torusFirstStepCharacterModeIndex T).symm
        ((Fintype.equivFin (TorusFirstTreesNonzeroSymbolModeIndex T C y)).symm i).1)

/-- The nonsingular-mode free determinant is nonzero by construction of the index carrier. -/
theorem torusFirstTreesActualNonzeroKernel_det_ne_zero
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    (torusFirstTreesActualNonzeroKernel (T := T) C y).det ≠ 0 := by
  classical
  rw [torusFirstTreesActualNonzeroKernel, Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact (Fintype.equivFin (TorusFirstTreesNonzeroSymbolModeIndex T C y)).symm i |>.2

/-- The inverse free kernel on nonsingular shifted characters is exactly the original total
covariance, including every intermediate-cutoff mode. -/
theorem torusFirstTreesActualNonzeroKernel_inv_transpose
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    (torusFirstTreesActualNonzeroKernel (T := T) C y)⁻¹.transpose =
      torusFirstTreesActualNonzeroTotalCovariance (T := T) C y := by
  classical
  let N := TorusFirstTreesNonzeroSymbolModeIndex T C y
  let μ : Fin (Fintype.card N) → ℂ := fun i =>
    rgBerezinModeSymbol C.weights y
      ((torusFirstStepCharacterModeIndex T).symm ((Fintype.equivFin N).symm i).1)
  have hμ (i : Fin (Fintype.card N)) : μ i ≠ 0 := ((Fintype.equivFin N).symm i).2
  have hunit : IsUnit μ := (Pi.isUnit_iff).2 fun i => (isUnit_iff_ne_zero).2 (hμ i)
  change (Matrix.diagonal μ)⁻¹.transpose = Matrix.diagonal (fun i => (μ i)⁻¹)
  rw [Matrix.inv_diagonal, Matrix.diagonal_transpose]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    calc
      Ring.inverse μ i = ((hunit.unit⁻¹ : (Fin (Fintype.card N) → ℂ)ˣ) :
          Fin (Fintype.card N) → ℂ) i := congrFun (Ring.inverse_unit hunit.unit) i
      _ = ((hunit.apply i).unit⁻¹ : ℂ) := by simpa using hunit.val_inv_apply i
      _ = (μ i)⁻¹ := by simp
  · simp [hij]

/-- The actual unnormalized Gaussian integral on all nonsingular shifted characters equals
the free determinant times the all-mode Gaussian convolution, coefficientwise in an arbitrary
retained algebra. The retained algebra can carry the zero-symbol modes, so the identity never
divides by their quadratic coefficient (Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTreesActualNonzeroUnnormalizedGaussianAddition_external
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {d : ℕ} (F : GaussianExternalAlgebra
      (Fintype.card (TorusFirstTreesNonzeroSymbolModeIndex T C y)) d) :
    firstStepExternalUnnormalizedGaussian (d := d)
        (torusFirstTreesActualNonzeroKernel (T := T) C y) F =
      (torusFirstTreesActualNonzeroKernel (T := T) C y).det •
        externalCovarianceFunctional
          (firstStepGaussianAdditionDirectSumCovariance
            (torusFirstTreesActualNonzeroFastCovariance C y)
            (torusFirstTreesActualNonzeroSlowCovariance C y))
          (ExteriorAlgebra.map
            (firstStepGaussianAdditionExternalFieldMap
              (Fintype.card (TorusFirstTreesNonzeroSymbolModeIndex T C y)) d) F) := by
  have hcov := torusFirstTreesActualNonzeroCovariance_add (T := T) C y hy hy₁ hy₂
  have hkernel := torusFirstTreesActualNonzeroKernel_inv_transpose (T := T) C y
  exact firstStepGaussianAddition_external_unnormalized
    (torusFirstTreesActualNonzeroKernel (T := T) C y)
    (torusFirstTreesActualNonzeroKernel_det_ne_zero (T := T) C y)
    (torusFirstTreesActualNonzeroFastCovariance C y)
    (torusFirstTreesActualNonzeroSlowCovariance C y)
    (hcov.trans hkernel.symm) F

/-! ## Unnormalized actual-mode Gaussian addition with retained coefficients

Lean statement (verbatim):

```lean
theorem torusFirstTreesActualNonzeroUnnormalizedGaussianAddition_external
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {d : ℕ} (F : GaussianExternalAlgebra
      (Fintype.card (TorusFirstTreesNonzeroSymbolModeIndex T C y)) d) :
    firstStepExternalUnnormalizedGaussian (d := d)
        (torusFirstTreesActualNonzeroKernel (T := T) C y) F =
      (torusFirstTreesActualNonzeroKernel (T := T) C y).det •
        externalCovarianceFunctional
          (firstStepGaussianAdditionDirectSumCovariance
            (torusFirstTreesActualNonzeroFastCovariance C y)
            (torusFirstTreesActualNonzeroSlowCovariance C y))
          (ExteriorAlgebra.map
            (firstStepGaussianAdditionExternalFieldMap
              (Fintype.card (TorusFirstTreesNonzeroSymbolModeIndex T C y)) d) F)
```

- Actual modes: the integrated carrier is exactly the shifted quotient characters where the
  actual `rgBerezinModeSymbol` is nonzero.
- Fast and slow covariances: the two matrices are `(1-χ)/μ` and `χ/μ` on that same carrier.
- Free normalization: the determinant is the product of the actual nonzero mode symbols.
- Retained modes: `F` has arbitrary external coefficients, including the singular zero-symbol
  modes, which are not normalized or divided out.
- Conclusion: the unnormalized nonzero-mode Berezin integral is the free determinant times the
  fast/slow Gaussian convolution, before the retained modes are integrated.
- Source: Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

/-! ## Actual nonzero-mode Gaussian addition

Lean statement (verbatim):

```lean
theorem torusFirstTreesActualNonzeroGaussianAddition
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (F : Algebra (Fintype.card (TorusFirstTreesNonzeroSymbolModeIndex T C y))) :
    gaussianCovarianceFunctional
        (torusFirstTreesActualNonzeroTotalCovariance (T := T) C y) F =
      gaussianCovarianceFunctional
        (firstStepGaussianAdditionDirectSumCovariance
          (torusFirstTreesActualNonzeroFastCovariance (T := T) C y)
          (torusFirstTreesActualNonzeroSlowCovariance (T := T) C y))
        (ExteriorAlgebra.map
          (firstStepGaussianAdditionFieldMap
            (Fintype.card (TorusFirstTreesNonzeroSymbolModeIndex T C y))) F)
```

- Twist and cutoff: `C`, `y`, `hy`, `hy₁`, and `hy₂` are the actual torus data.
- Polynomial: `F` is arbitrary in the Grassmann algebra on the nonsingular shifted modes.
- Fast and slow integrations: the right side is the product Gaussian integral over two
  independent copies after substituting their sum for each physical mode.
- Conclusion: the original covariance integral equals that iterated Gaussian convolution.
- Singular modes: zero-symbol modes are excluded and remain available to the unnormalized slow
  integral from Theorem 5.15 [`thm:torus-first-step`].
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

/-- Append a copy of a field's restriction to selected modes after the original full field.
This is the coordinate map implementing `ψ = ψ_f + ψ_s` on the chosen slow character set. -/
noncomputable def torusFirstTreesColorConvolutionLift
    {n k : ℕ} (slow : Fin k ↪ Fin n) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin (n + k) → ℂ) where
  toFun f j := if hj : j.val < n then f ⟨j.val, hj⟩
    else f (slow ⟨j.val - n, by omega⟩)
  map_add' f g := by
    funext j
    by_cases hj : j.val < n <;> simp [hj]
  map_smul' c f := by
    funext j
    by_cases hj : j.val < n <;> simp [hj]

/-- The black/white preserving Grassmann lift from the site-mode field to its fast and slow
copies. The fast copy uses all modes, and the slow copy uses exactly positive-cutoff modes. -/
@[expose] noncomputable def torusFirstTreesActualConvolutionFieldLift
    {T : RGTorusShape} (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ]
      GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) +
        Fintype.card (TorusFirstTreesSlowModeIndex T C y)) := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let S := TorusFirstTreesSlowModeIndex T C y
  let slow : Fin (Fintype.card S) ↪ Fin n :=
    (Fintype.equivFin S).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let L := torusFirstTreesColorConvolutionLift slow
  let pairLift := L.prodMap L
  exact (torusFirstStepGeneratorColorEquiv
      (n + Fintype.card S)).symm.toLinearMap.comp
    (pairLift.comp (torusFirstStepGeneratorColorEquiv n).toLinearMap)

/-- Include a slow-only exterior polynomial in the joint fast/slow algebra. -/
@[expose] noncomputable def torusFirstTreesSlowExteriorLift
    {n k : ℕ} : GeneratorSpace k →ₗ[ℂ] GeneratorSpace (n + k) :=
  (Pi.basisFun ℂ (Fin (2 * k))).constr ℂ fun i =>
    Pi.single (firstStepSlowGeneratorEmbedding n k i) 1

/-- One actual pattern-family input after the site-mode Fourier map and the fast/slow field
lift. Its fast covariance is supplied by `firstStepGaussianConvolutionPartial`. -/
@[expose] noncomputable def torusFirstTreesActualConvolutionInput
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (cutoff : FirstIntegrationCutoff) (A : RGTorusEdgeOrbit T → ℂ)
    (patterns : Finset (RGTorusPattern T)) :
    Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) +
      Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y)) :=
  ExteriorAlgebra.map
    (torusFirstTreesActualConvolutionFieldLift cutoff y)
    (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
      (IsNilpotent.exp (torusFirstTreesSourceVariation w y A) *
        rgInsertedPatternFamilyTerm D β ξ hT w y A patterns))

/-- The actual reduced torus pattern node formed by Gaussian convolution. The fast expectation
uses the full shifted-grid covariance `(1-χ)/μ` on every character; the slow Gaussian factor
uses `μ/χ` only on positive-cutoff modes and remains in the output polynomial. -/
@[expose] noncomputable def torusFirstTreesActualConvolutionReducedNode
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (cutoff : FirstIntegrationCutoff) (A : RGTorusEdgeOrbit T → ℂ)
    (patterns : Finset (RGTorusPattern T)) :
    Algebra (Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y)) := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let k := Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y)
  let Qslow := bilinearExp k (torusFirstTreesActualSlowModeKernel cutoff y)
  let QslowJoint := ExteriorAlgebra.map
    (torusFirstTreesSlowExteriorLift (n := n) (k := k)) Qslow
  exact firstStepGaussianConvolutionPartial n k
    (torusFirstTreesActualFastModeCovariance cutoff y)
    (torusFirstTreesActualConvolutionInput D β ξ hT w y cutoff A patterns * QslowJoint)

/-- The actual source-mode Fourier insertion, followed by the all-character Gaussian
convolution, expands into the finite family of actual quotient-torus pattern nodes. The slow
quadratic polynomial is common to every family term and remains unnormalized. -/
theorem torusFirstStep_actualConvolutionReducedPolynomial_eq_patternNodes
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ)
    (cutoff : FirstIntegrationCutoff) :
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let k := Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y)
    let Qslow := bilinearExp k (torusFirstTreesActualSlowModeKernel cutoff y)
    let QslowJoint := ExteriorAlgebra.map
      (torusFirstTreesSlowExteriorLift (n := n) (k := k)) Qslow
    firstStepGaussianConvolutionPartial n k
        (torusFirstTreesActualFastModeCovariance cutoff y)
        ((∑ P : Finset (RGTorusPattern T),
            torusFirstTreesActualConvolutionInput D β ξ hT w y cutoff A P) *
          QslowJoint) =
      ∑ P : Finset (RGTorusPattern T),
        torusFirstTreesActualConvolutionReducedNode D β ξ hT w y cutoff A P := by
  dsimp
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let k := Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y)
  let Qslow := bilinearExp k (torusFirstTreesActualSlowModeKernel cutoff y)
  let QslowJoint := ExteriorAlgebra.map
    (torusFirstTreesSlowExteriorLift (n := n) (k := k)) Qslow
  have hfamily := torusFirstStep_actualPatternFamily_expansion D β ξ hT w y A
  let f := (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
  let F := torusFirstTreesActualConvolutionFieldLift (T := T) cutoff y
  have hInside :
      ExteriorAlgebra.map f (IsNilpotent.exp
        (torusFirstStepRGInsertion D β ξ T hT w y A)) =
        ExteriorAlgebra.map f (IsNilpotent.exp
          (torusFirstTreesSourceVariation w y A)) *
          ∑ P : Finset (RGTorusPattern T),
            ExteriorAlgebra.map f
              (rgInsertedPatternFamilyTerm D β ξ hT w y A P) := by
    rw [hfamily]
    simp only [map_mul, map_sum]
  have hOuter := congrArg (ExteriorAlgebra.map F) hInside
  have hMapped :
      ExteriorAlgebra.map F (ExteriorAlgebra.map f
        (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y A))) =
        ExteriorAlgebra.map F (ExteriorAlgebra.map f
          (IsNilpotent.exp (torusFirstTreesSourceVariation w y A))) *
          ∑ P : Finset (RGTorusPattern T),
            ExteriorAlgebra.map F (ExteriorAlgebra.map f
              (rgInsertedPatternFamilyTerm D β ξ hT w y A P)) := by
    simpa only [map_mul, map_sum] using hOuter
  have hsum : ∑ P : Finset (RGTorusPattern T),
      torusFirstTreesActualConvolutionInput D β ξ hT w y cutoff A P =
        ExteriorAlgebra.map (torusFirstTreesActualConvolutionFieldLift cutoff y)
          (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
            (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y A))) := by
    calc
      _ = ExteriorAlgebra.map F (ExteriorAlgebra.map f
          (IsNilpotent.exp (torusFirstTreesSourceVariation w y A))) *
          ∑ P : Finset (RGTorusPattern T),
            ExteriorAlgebra.map F (ExteriorAlgebra.map f
              (rgInsertedPatternFamilyTerm D β ξ hT w y A P)) := by
            simp only [torusFirstTreesActualConvolutionInput, map_mul]
            rw [← Finset.mul_sum]
      _ = _ := hMapped.symm
  calc
    firstStepGaussianConvolutionPartial n k
        (torusFirstTreesActualFastModeCovariance cutoff y)
        ((∑ P : Finset (RGTorusPattern T),
            torusFirstTreesActualConvolutionInput D β ξ hT w y cutoff A P) *
          QslowJoint) =
        firstStepGaussianConvolutionPartial n k
          (torusFirstTreesActualFastModeCovariance cutoff y)
          (ExteriorAlgebra.map (torusFirstTreesActualConvolutionFieldLift cutoff y)
            (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
              (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y A))) *
            QslowJoint) := by rw [hsum]
    _ = ∑ P : Finset (RGTorusPattern T),
          firstStepGaussianConvolutionPartial n k
            (torusFirstTreesActualFastModeCovariance cutoff y)
          (torusFirstTreesActualConvolutionInput D β ξ hT w y cutoff A P *
              QslowJoint) := by
          rw [← hsum, Finset.sum_mul, map_sum]
    _ = ∑ P : Finset (RGTorusPattern T),
          torusFirstTreesActualConvolutionReducedNode D β ξ hT w y cutoff A P := by
          simp [torusFirstTreesActualConvolutionReducedNode, n, k, QslowJoint,
            Qslow]

/-! ## Convolved actual pattern-family expansion

Lean statement (verbatim):

```lean
theorem torusFirstStep_actualConvolutionReducedPolynomial_eq_patternNodes
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ)
    (cutoff : FirstIntegrationCutoff) :
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let k := Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y)
    let Qslow := bilinearExp k (torusFirstTreesActualSlowModeKernel cutoff y)
    let QslowJoint := ExteriorAlgebra.map
      (torusFirstTreesSlowExteriorLift (n := n) (k := k)) Qslow
    firstStepGaussianConvolutionPartial n k
        (torusFirstTreesActualFastModeCovariance cutoff y)
        ((∑ P : Finset (RGTorusPattern T),
            torusFirstTreesActualConvolutionInput D β ξ hT w y cutoff A P) *
          QslowJoint) =
      ∑ P : Finset (RGTorusPattern T),
        torusFirstTreesActualConvolutionReducedNode D β ξ hT w y cutoff A P
```

- Admissible torus and coefficient data: `D`, `β`, `ξ`, and `hT` occur in each actual pattern activity.
- Liquid weights, twist, and source: `w`, `y`, and `A` are retained by every source-mode Fourier insertion.
- Fast integration: the partial Gaussian map uses the full shifted-character covariance `(1-χ)/μ`.
- Slow carrier: `QslowJoint` remains in the exterior polynomial, including zero modes.
- Conclusion: the actual family input after convolution is the finite sum of its reduced torus pattern nodes.
- Source: Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

/-! ## Actual convolution reduced node

Lean definition, verbatim:

```lean
noncomputable def torusFirstTreesActualConvolutionReducedNode
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (cutoff : FirstIntegrationCutoff) (A : RGTorusEdgeOrbit T → ℂ)
    (patterns : Finset (RGTorusPattern T)) :
    Algebra (Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y))
```

- Actual insertion: `D`, `β`, `ξ`, `hT`, `w`, `y`, and `A` enter the source and pattern
  polynomial from `rgBerezin` after its actual site-mode Fourier map.
- Fast integration: the normalized Gaussian convolution uses the full shifted-mode covariance
  `(1-χ)/μ`, including intermediate modes and the zero covariance at `χ=1`.
- Slow carrier: the output ranges over positive-cutoff modes; their `μ/χ` Gaussian factor is
  left in the exterior polynomial, including zero modes with zero quadratic coefficient.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`]; this definition is separate from the older
  zero-cutoff-only mode-selection helper.
-/

end TiltedIsing.Impl.RG

end

