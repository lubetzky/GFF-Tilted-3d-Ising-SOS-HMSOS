-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingReflectedCausalGrid
import Mathlib.Tactic

/-! # The bare shell and the absorbed prefix in the same grid moment -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge
open scoped Classical

private theorem witnessUnnormalizedShellHistory_tail
    {d : ℕ} (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (f : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (X : Algebra d) (J : ℕ) :
    witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X (J + 1) =
      witnessUnnormalizedShellHistory (fun j => C (j + 1)) (fun _ => LinearMap.id)
        (fun j => f (j + 1)) (fun j => A (j + 1))
        (finiteVolumeShellMoment (C 0) LinearMap.id (f 0) (X * IsNilpotent.exp (A 0))) J := by
  induction J with
  | zero => rfl
  | succ j ih =>
    conv_lhs => rw [witnessUnnormalizedShellHistory]
    conv_rhs => rw [witnessUnnormalizedShellHistory]
    rw [ih]

/-- In the physical grid moment, the bare annulus uses the identity field map
and zero correction. The tail is the exact absorbed prefix of length S.J.
The selected and discarded mode restrictions are the same ones used in the
reflection identity and the physical terminal readout (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.causalGridMoment_eq_bareThenAbsorbed
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (ω : Fin S.discarded → Fin 2) {d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)) (X : Algebra d) :
    let Γ := torusFirstStepModePeriodLattice T
    let D := M.infrared
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let Z := M.bulk.referenceNormalization
    let z j := Z (j + 1) / Z j - 1
    let t j := Real.sqrt (Z j / Z (j + 1))
    let g := criticalCausalShells (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
      (fun j => if j = 0 then 0 else Z j / Z (j - 1) - 1) Z false
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let discarded := Finset.univ.image (grid.symm ∘ S.discardedGridEmbedding ω)
    let select := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
      Fin.natAdd S.discarded
    let r := Real.sqrt (T.scale : ℝ)
    let v i := if i ∈ discarded then
      let L := linearDispersion D.shell (grid i).1 (q i)
      let R := localDispersion D.shell (grid i).1 (q i) - L
      (Z S.J : ℂ) * ((adaptedInfraredCutoff D (S.J + 1) (q i) : ℂ) /
        ((Z S.J : ℂ) * L + R))
      else 0
    let G j := finiteVolumeBBFGridCovariance Γ τ grid (fun ν p => (t j : ℂ) ^ 2 * g (j + 1) ν p)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d :=
      (t j : ℂ) • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    let kinetic j := bilinearForm d (Matrix.diagonal fun i =>
      if adaptedInfraredCutoff D (j + 1) (q i) = 0 then 0 else
        -(z j : ℂ) * linearDispersion D.shell (grid i).1 (q i))
    lastModeCausalGridMoment D Γ θ grid Z z t S.J discarded select r X =
      finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ((r : ℂ) • lastModeGridRestriction select)
        (witnessUnnormalizedShellHistory G (fun _ => LinearMap.id) f kinetic
          (finiteVolumeShellMoment (finiteVolumeBBFGridCovariance Γ τ grid (g 0))
            LinearMap.id LinearMap.id X) S.J) := by
  intro Γ D θ τ Z z t g q discarded select r v G f kinetic
  unfold lastModeCausalGridMoment
  dsimp only
  rw [witnessUnnormalizedShellHistory_tail]
  have hz (j : ℕ) : (if j = 0 then 0 else z (j - 1)) = (if j = 0 then 0 else Z j / Z (j - 1) - 1) := by
    cases j <;> simp [z]
  have hG : (fun j => Matrix.diagonal (fun i =>
      (if j + 1 = 0 then 1 else (t (j + 1 - 1) : ℂ)) ^ 2 *
        criticalCausalShells (criticalHalfCutoff D)
          (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
          (fun k => if k = 0 then 0 else z (k - 1)) Z false (j + 1) (grid i).1 (q i))) = G := by
    funext j
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [funext hz]
    rfl
  rw [hG]
  simp only [ite_true, one_smul, one_pow, one_mul,
    Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  have hzero : bilinearForm d (Matrix.diagonal (fun _ : Fin d => (0 : ℂ))) = 0 := by
    simp [bilinearForm]
  rw [hzero, IsNilpotent.exp_zero, mul_one]
  rfl

end TiltedIsing.Impl.Transfer
