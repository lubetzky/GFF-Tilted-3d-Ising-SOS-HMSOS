-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingReflectedReadout
public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSelectedAndDiscarded
import Mathlib.Tactic

/-! # The stopped moment at the inverse physical character -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped ComplexConjugate Classical

/-- The bare annulus, the (J) absorbed shells, and the terminal partial
moment, using the matched flow's real scalar field changes. This is
the zero-source grid moment before restoring the scalar determinant
and the bare contribution of the two selected modes (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def lastModeCausalGridMoment
    (D : AdaptedInfraredCutoffData) (Γ : AddSubgroup (ℤ × ℤ))
    (θ : AddChar (ℤ × ℤ) ℂ) {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (Z z t : ℕ → ℝ) (J : ℕ) (discarded : Finset (Fin d)) (e : Fin 2 → Fin d)
    (scale : ℝ) (X : Algebra d) : Algebra 2 :=
  let q i := finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist D.shell.p θ) (grid i)
  let ω i := (grid i).1
  let g := criticalCausalShells (criticalHalfCutoff D)
    (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
    (fun k => if k = 0 then 0 else z (k - 1)) Z false
  let T (j : ℕ) : ℂ := if j = 0 then 1 else (t (j - 1) : ℂ)
  let A (j : ℕ) := bilinearForm d (Matrix.diagonal fun i => match j with
    | 0 => 0
    | k + 1 => if adaptedInfraredCutoff D (k + 1) (q i) = 0 then 0
      else -(z k : ℂ) * linearDispersion D.shell (ω i) (q i))
  let v i := if i ∈ discarded then
      let L := linearDispersion D.shell (ω i) (q i)
      let R := localDispersion D.shell (ω i) (q i) - L
      (Z J : ℂ) * ((adaptedInfraredCutoff D (J + 1) (q i) : ℂ) / ((Z J : ℂ) * L + R))
    else 0
  finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id
    ((scale : ℂ) • lastModeGridRestriction e)
    (witnessUnnormalizedShellHistory (fun j => Matrix.diagonal fun i => T j ^ 2 * g j (ω i) (q i))
      (fun _ => LinearMap.id) (fun j => T j • LinearMap.id) A X (J + 1))

/-- The reflected signed readout of the stopped moment is the signed
dual of the coefficient conjugate of the physical stopped moment.
The same integer mode indices carry the discarded mask and the
selected field restriction across the inverse character
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastModeCausalGridMoment_reflect
    (D : AdaptedInfraredCutoffData) (Γ : AddSubgroup (ℤ × ℤ))
    (θ : AddChar (ℤ × ℤ) ℂ) {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (Z z t : ℕ → ℝ) (J : ℕ) (discarded : Finset (Fin d)) (e : Fin 2 → Fin d)
    (scale : ℝ) (X : Algebra d) :
    let c (n : ℕ) := lastModeExteriorConjugation (lastModeGeneratorConjugation n)
    let dual (n : ℕ) := ExteriorAlgebra.map (firstBulkDualGeneratorMap n)
    lastModeCausalGridMoment D Γ θ⁻¹ (grid.trans (lastModeUltravioletGridReflection Γ))
        Z z t J discarded e scale (dual d (c d X)) =
      dual 2 (c 2 (lastModeCausalGridMoment D Γ θ grid Z z t J discarded e scale X)) := by
  intro c dual
  let q i := finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist D.shell.p θ) (grid i)
  let ω i := (grid i).1
  let g := criticalCausalShells (criticalHalfCutoff D)
    (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
    (fun k => if k = 0 then 0 else z (k - 1)) Z false
  let T (j : ℕ) : ℂ := if j = 0 then 1 else (t (j - 1) : ℂ)
  let C j i := T j ^ 2 * g j (ω i) (q i)
  let A (j : ℕ) (i : Fin d) : ℂ := match j with
    | 0 => 0
    | k + 1 => if adaptedInfraredCutoff D (k + 1) (q i) = 0 then 0
      else -(z k : ℂ) * linearDispersion D.shell (ω i) (q i)
  let v i := if i ∈ discarded then
      let L := linearDispersion D.shell (ω i) (q i)
      let R := localDispersion D.shell (ω i) (q i) - L
      (Z J : ℂ) * ((adaptedInfraredCutoff D (J + 1) (q i) : ℂ) / ((Z J : ℂ) * L + R))
    else 0
  have hT (j : ℕ) : conj (T j) = T j := by
    simp only [T]
    split_ifs <;> simp
  have hconj := lastMode_selectedShellHistory_conj C A T v e (scale : ℂ) X (J + 1)
  dsimp only at hconj
  simp only [hT, Complex.conj_ofReal] at hconj
  have hr (j : ℕ) (i : Fin d) : conj (C j i) = T j ^ 2 * conj (g j (ω i) (q i)) := by
    simp only [C, map_mul, map_pow, hT]
  simp only [hr] at hconj
  have h := lastMode_reflectedGrid_selectedPrefix_dual D Γ θ grid Z z (fun j => (t j : ℂ))
    J discarded e (scale : ℂ) (c d X)
  rw [show lastModeCausalGridMoment D Γ θ⁻¹ (grid.trans (lastModeUltravioletGridReflection Γ))
      Z z t J discarded e scale (dual d (c d X)) = _ from h]
  exact congrArg (dual 2) hconj

/-- Reflection of the actual stopped grid uses the matched normalization,
the discarded indices, and the two selected indices of the same
moving coordinates (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.causalGridMoment_reflect
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (h₀ : y 0 = 1) (h₁ : ‖y 1‖ = 1) (h₂ : ‖y 2‖ = 1)
    (ω : Fin S.discarded → Fin 2) {d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)) (X : Algebra d) :
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let θ' := (torusFirstStepOrientationCharacter (fun j => conj (y j)))⁻¹
    let grid' := grid.trans (lastModeUltravioletGridReflection Γ)
    let Z := M.bulk.referenceNormalization
    let z j := Z (j + 1) / Z j - 1
    let t j := Real.sqrt (Z j / Z (j + 1))
    let discarded := Finset.univ.image (grid.symm ∘ S.discardedGridEmbedding ω)
    let e := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
      Fin.natAdd S.discarded
    let scale := Real.sqrt (T.scale : ℝ)
    let c (n : ℕ) := lastModeExteriorConjugation (lastModeGeneratorConjugation n)
    let dual (n : ℕ) := ExteriorAlgebra.map (firstBulkDualGeneratorMap n)
    lastModeCausalGridMoment M.infrared Γ θ' grid' Z z t S.J discarded e scale (dual d (c d X)) =
      dual 2 (c 2 (lastModeCausalGridMoment M.infrared Γ θ grid Z z t S.J discarded e scale X)) := by
  intro Γ θ θ' grid' Z z t discarded e scale c dual
  have hθ : θ' = θ⁻¹ := by
    dsimp only [θ, θ']
    rw [lastMode_ultravioletOrientationCharacter_conj y h₀ h₁ h₂]
  rw [hθ]
  exact lastModeCausalGridMoment_reflect M.infrared Γ θ grid Z z t S.J discarded e scale X

end TiltedIsing.Impl.Transfer
