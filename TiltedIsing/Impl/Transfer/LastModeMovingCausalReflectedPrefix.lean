-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCausalGridReflection
public import TiltedIsing.Impl.Transfer.LastModeMovingCausalDualReadout
public import TiltedIsing.Impl.RG.CriticalFlowMatchingShell
import Mathlib.Tactic

/-! # The reflected multiplier in each scale of the physical prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped ComplexConjugate

/-- Include the bare matching annulus at index zero, then reflect each
absorbed shell at its physical outer scale with the same running data
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The half-chart indexing is part of the statement. -/
theorem lastMode_reflectedGrid_causalPrefixSymbol
    (D : AdaptedInfraredCutoffData) (Γ : AddSubgroup (ℤ × ℤ))
    (θ : AddChar (ℤ × ℤ) ℂ) (w : Fin 2) (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ)
    (Z z : ℕ → ℝ) (j : ℕ) :
    let q := finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist D.shell.p θ) (w, χ)
    let w' := criticalFermiExchange w
    let q' := finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist D.shell.p θ⁻¹) (w', χ⁻¹)
    let g := criticalCausalShells (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
      (fun k => if k = 0 then 0 else z (k - 1)) Z false
    g j w' q' = conj (g j w q) := by
  intro q w' q' g
  cases j with
  | zero => exact lastMode_ultravioletReflectedGrid_bareShell D Γ θ w χ
  | succ j =>
    change criticalAbsorbedShell (criticalHalfCutoff D) j (Z j) (z j) false w' q' =
      conj (criticalAbsorbedShell (criticalHalfCutoff D) j (Z j) (z j) false w q)
    rw [criticalAbsorbedShell_halfCutoff, criticalAbsorbedShell_halfCutoff]
    exact (lastMode_reflectedGrid_causalSymbols D Γ θ w χ (j + 1) (Z j) (z j)).1

open scoped Classical in
/-- On the reflected grid, a signed dual input to the actual bare and
absorbed shells gives the signed dual of the selected moment with
entrywise conjugate symbols. The discarded mask and the two selected
indices are carried in the same index order. Scalar field rescalings are
common to both sides of this identity (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_reflectedGrid_selectedPrefix_dual
    (D : AdaptedInfraredCutoffData) (Γ : AddSubgroup (ℤ × ℤ))
    (θ : AddChar (ℤ × ℤ) ℂ)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (Z z : ℕ → ℝ) (t : ℕ → ℂ) (J : ℕ)
    (discarded : Finset (Fin d)) (e : Fin 2 → Fin d) (scale : ℂ) (X : Algebra d) :
    let grids (r : Bool) i := if r then lastModeUltravioletGridReflection Γ (grid i) else grid i
    let q r i := finiteVolumeBBFGridMomentum Γ
      (finiteVolumeBBFFlavorTwist D.shell.p (if r then θ⁻¹ else θ)) (grids r i)
    let g := criticalCausalShells (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
      (fun k => if k = 0 then 0 else z (k - 1)) Z false
    let T j := if j = 0 then 1 else t (j - 1)
    let c r j i := g j (grids r i).1 (q r i)
    let a r : ℕ → Fin d → ℂ := fun j i => match j with
      | 0 => 0
      | k + 1 => if adaptedInfraredCutoff D (k + 1) (q r i) = 0 then 0
        else -(z k : ℂ) * linearDispersion D.shell (grids r i).1 (q r i)
    let v r i := if i ∈ discarded then
      let L := linearDispersion D.shell (grids r i).1 (q r i)
      let R := localDispersion D.shell (grids r i).1 (q r i) - L
      (Z J : ℂ) * ((adaptedInfraredCutoff D (J + 1) (q r i) : ℂ) / ((Z J : ℂ) * L + R))
      else 0
    let moment (c a : ℕ → Fin d → ℂ) (v : Fin d → ℂ) (Y : Algebra d) :=
      finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id (scale • lastModeGridRestriction e)
        (witnessUnnormalizedShellHistory (fun j => Matrix.diagonal fun i => T j ^ 2 * c j i)
          (fun _ => LinearMap.id) (fun j => T j • LinearMap.id)
          (fun j => bilinearForm d (Matrix.diagonal (a j))) Y (J + 1))
    moment (c true) (a true) (v true) (ExteriorAlgebra.map (firstBulkDualGeneratorMap d) X) =
      ExteriorAlgebra.map (firstBulkDualGeneratorMap 2)
        (moment (fun j i => conj (c false j i)) (fun j i => conj (a false j i))
          (fun i => conj (v false i)) X) := by
  intro grids q g T c a v moment
  have hc : c true = fun j i => conj (c false j i) := by
    funext j i
    exact lastMode_reflectedGrid_causalPrefixSymbol D Γ θ (grid i).1 (grid i).2 Z z j
  have ha : a true = fun j i => conj (a false j i) := by
    funext j i
    cases j with
    | zero => exact (map_zero _).symm
    | succ j =>
      exact (lastMode_reflectedGrid_causalSymbols D Γ θ (grid i).1 (grid i).2 (j + 1)
        (Z j) (z j)).2.1
  have hv : v true = fun i => conj (v false i) := by
    funext i
    by_cases hi : i ∈ discarded
    · simp only [v, hi, ite_true]
      exact (lastMode_reflectedGrid_causalSymbols D Γ θ (grid i).1 (grid i).2 (J + 1)
        (Z J) (z J)).2.2
    · simp only [v, hi, ite_false, map_zero]
  rw [hc, ha, hv]
  exact lastMode_selectedShellHistory_dual _ _ T _ e scale X (J + 1)

end TiltedIsing.Impl.Transfer
