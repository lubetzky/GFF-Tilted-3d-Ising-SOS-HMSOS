-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingActiveChartHistory
public import TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection
public import TiltedIsing.Impl.RG.CriticalFlowCausalShells
import all TiltedIsing.Impl.Transfer.LastModeMovingCorrectionGate
import Mathlib.Tactic

/-! # Active-cutoff transport for the bare and causal matching shells -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

private theorem gridRestriction_comp_active {d n : ℕ}
    (e : Fin n → Fin d) (S : Finset (Fin d)) (hS : ∀ j, e j ∈ S) :
    (lastModeGridRestriction e).comp (finiteVolumeActiveModeProjection S) =
      lastModeGridRestriction e := by
  apply (Pi.basisFun ℂ (Fin (2 * d))).ext
  intro j
  obtain ⟨i, rfl⟩ := (colorSumEquiv d).surjective j
  cases i with
  | inl i =>
    rw [Pi.basisFun_apply, colorSumEquiv_inl]
    change lastModeGridRestriction e (finiteVolumeActiveModeProjection S (blackVector i)) =
      lastModeGridRestriction e (blackVector i)
    by_cases hi : i ∈ S
    · simp [hi]
    · have he (j : Fin n) : e j ≠ i := fun h => hi (h ▸ hS j)
      simp [hi, lastModeGridRestriction, firstStepGaussianLinearGeneratorMap_black, he]
  | inr i =>
    rw [Pi.basisFun_apply, colorSumEquiv_inr]
    change lastModeGridRestriction e (finiteVolumeActiveModeProjection S (whiteVector i)) =
      lastModeGridRestriction e (whiteVector i)
    by_cases hi : i ∈ S
    · simp [hi]
    · have he (j : Fin n) : e j ≠ i := fun h => hi (h ▸ hS j)
      simp [hi, lastModeGridRestriction, firstStepGaussianLinearGeneratorMap_white, he]

set_option backward.isDefEq.respectTransparency false in
/-- In the physical zero-source history, equality of the input and
correction exponents on the nonzero cutoffs suffices to identify the
unnormalized selected readout. The covariances are the actual bare
matching shell, absorbed infrared shells, and masked terminal
covariance. The selected field map only needs the terminal plateau
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_causalSelectedMoment_eq_of_activeExponents {d : ℕ}
    (P : AdaptedInfraredCutoffData)
    (ω : Fin d → Fin 2) (q : Fin d → ℝ × ℝ)
    (Z z : ℕ → ℝ) (t : ℕ → ℂ) (J : ℕ) (discarded : Finset (Fin d))
    (e : Fin 2 → Fin d) (scale : ℂ)
    (hselected : ∀ ν, adaptedInfraredCutoff P (J + 1) (q (e ν)) = 1)
    (A B : ℕ → Algebra d) (X Y : Algebra d)
    (hA : ∀ j < J + 1, IsNilpotent (A j)) (hB : ∀ j < J + 1, IsNilpotent (B j)) :
    let S (j : ℕ) := Finset.univ.filter (fun i : Fin d => adaptedInfraredCutoff P j (q i) ≠ 0)
    (∀ j < J + 1, ExteriorAlgebra.map (finiteVolumeActiveModeProjection (S j)) (A j) =
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection (S j)) (B j)) →
    ExteriorAlgebra.map (finiteVolumeActiveModeProjection (S 0)) X =
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection (S 0)) Y →
    let g := criticalCausalShells (criticalHalfCutoff P)
      (criticalMatchingShell (criticalHalfCutoff P) (adaptedInfraredCutoff P 0) false)
      (fun j => if j = 0 then 0 else z (j - 1)) Z false
    let T j := if j = 0 then 1 else t (j - 1)
    let C j := Matrix.diagonal (fun i => T j ^ 2 * g j (ω i) (q i))
    let v i := if i ∈ discarded then
      (Z J : ℂ) * ((adaptedInfraredCutoff P (J + 1) (q i) : ℂ) /
        ((Z J : ℂ) * linearDispersion P.shell (ω i) (q i) +
          (localDispersion P.shell (ω i) (q i) - linearDispersion P.shell (ω i) (q i))))
      else 0
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := T j • LinearMap.id
    let ψ := scale • lastModeGridRestriction e
    finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ
        (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X (J + 1)) =
      finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ
        (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f B Y (J + 1)) := by
  classical
  intro S hcorrection hstart g T C v f ψ
  have hS (j : ℕ) (i : Fin d) : i ∈ S j ↔ adaptedInfraredCutoff P j (q i) ≠ 0 := by simp [S]
  have hg (j : ℕ) (i : Fin d) (hi : i ∉ S j) : g j (ω i) (q i) = 0 := by
    have h := not_ne_iff.mp (mt (hS j i).mpr hi)
    have h' := adaptedCutoff_eq_zero_at_succ P j (q i) h
    have hann : adaptedInfraredShellCutoff P j (q i) = 0 := by
      simp [adaptedInfraredShellCutoff, h, h']
    cases j with
    | zero =>
      simp [g, criticalCausalShells, criticalMatchingShell_halfCutoff, hann]
    | succ j =>
      change criticalAbsorbedShell (criticalHalfCutoff P) j (Z j)
        (if j + 1 = 0 then 0 else z (j + 1 - 1)) false (ω i) (q i) = 0
      rw [criticalAbsorbedShell_halfCutoff]
      simp [criticalAbsorbedShell, jetWickAdaptedRunningMultiplier, hann]
  apply lastMode_selectedShellHistory_eq_of_activeChartReadouts S
  · intro j _ i hi
    exact (hS j i).mpr fun h => (hS (j + 1) i).mp hi (adaptedCutoff_eq_zero_at_succ P j (q i) h)
  · intro j _ i hi
    rw [hg j i hi, mul_zero]
  · intro i hi
    have h := not_ne_iff.mp (mt (hS (J + 1) i).mpr hi)
    simp [v, h]
  · change (scale • lastModeGridRestriction e).comp (finiteVolumeActiveModeProjection (S (J + 1))) =
      scale • lastModeGridRestriction e
    rw [LinearMap.smul_comp, gridRestriction_comp_active e _ (fun ν =>
      (hS (J + 1) (e ν)).mpr (by rw [hselected ν]; exact one_ne_zero))]
  · exact hA
  · exact hB
  · exact hcorrection
  · exact hstart

end TiltedIsing.Impl.Transfer
