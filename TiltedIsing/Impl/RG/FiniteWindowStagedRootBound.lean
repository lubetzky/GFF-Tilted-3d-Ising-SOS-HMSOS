-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedRootSeries
import all TiltedIsing.Impl.RG.FiniteWindowStagedHigherFactoring
import all TiltedIsing.Impl.RG.FiniteWindowSourceBlocks
import TiltedIsing.Impl.RG.FiniteWindowStagedHigherPolarization
import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-! # Mixed-direction scalar bounds from connected order prices -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock TiltedIsing.Impl.Grassmann

/-- A summable scalar order price on every diagonal direction gives the
mixed root estimate by polarization, for either prepared covariance. -/
theorem packet9PreparedShellRoot_bound_of_connectedOrderMass
    (w : Window) (g : ℝ) (j : ℕ) (H : ℝ) (X : PreparedCoords w)
    (hX : X ∈ PreparedTame w)
    (hv : scalarPart (integrate (packet9PreparedShellCovariance w g j)
      (packet9ShellOfCoordinates X)) ≠ 0)
    (n : ℕ) (hn : 0 < n) {K : ℝ} (hK : 0 ≤ K) :
    (hOrderMass : ∀ Y ∈ PreparedTame w, ∃ ρ > (0 : ℝ),
      let C := packet9PreparedShellCovariance w g j
      let A (z : ℂ) := substitute (packet9ShellOfCoordinates (X + z • Y))
      (∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), ∃ b : ℕ → ℝ,
        Summable b ∧ ∀ p (z : ℂ), ‖z‖ < ρ →
          ‖(basis _).coord U (stepLogCoefficient C (A z) p)‖ ≤ b p) ∧
      ∃ M : ℕ → ℝ, Summable M ∧
        (∀ p, ‖iteratedDeriv n (fun z : ℂ => scalarPart (stepLogCoefficient C (A z) p)) 0‖ ≤ M p) ∧
        (∑' p, M p) ≤ K * (stagedSeminormOf w H j Y)^n) →
    ∀ y : Fin n → PreparedCoords w, (∀ i, y i ∈ PreparedTame w) →
      ‖iteratedFDeriv ℂ n (packet9PreparedShellRoot w g j X) X y‖ ≤
        (K * (n : ℝ)^n / n.factorial) * ∏ i, stagedSeminormOf w H j (y i) := by
  intro hOrderMass y hy
  let R := packet9PreparedShellRoot w g j X
  have hSmooth : ContDiffAt ℂ ⊤ R X := (preparedRoot_analytic w g j X hv).contDiffAt
  let S : Submodule ℂ (PreparedCoords w) :=
    { carrier := PreparedTame w
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {a b} ha hb U hU => by
        change a U + b U = 0
        rw [ha U hU, hb U hU, add_zero]
      smul_mem' := fun z a ha U hU => by
        change z * a U = 0
        rw [ha U hU, mul_zero] }
  let emb : ℂ →L[ℂ] (Unit → ℂ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ
  let ν' : Seminorm ℂ (Unit → ℂ) :=
    (normSeminorm ℂ ℂ).comp (LinearMap.proj () : (Unit → ℂ) →ₗ[ℂ] ℂ)
  let D := emb.compContinuousMultilinearMap (iteratedFDeriv ℂ n R X)
  have hNorm (v : Fin n → PreparedCoords w) : ν' (D v) = ‖iteratedFDeriv ℂ n R X v‖ := rfl
  have hSym (v : Fin n → PreparedCoords w) (σ : Equiv.Perm (Fin n)) : D (v ∘ σ) = D v := by
    exact congrArg emb (hSmooth.iteratedFDeriv_comp_perm v σ)
  refine (hNorm y).symm.le.trans (stagedSeminorm_multilinear_le_of_diagonal S
    (stagedSeminormOf w H j) ν' n D hSym hK ?_ y hy)
  intro Y hY
  rw [hNorm]
  obtain ⟨ρ, hρ, hEnv, M, hM, hBound, hSum⟩ := hOrderMass Y hY
  let a (p : ℕ) := iteratedDeriv n (fun z : ℂ => scalarPart (stepLogCoefficient
    (packet9PreparedShellCovariance w g j)
    (substitute (packet9ShellOfCoordinates (X + z • Y))) p)) 0
  have hSeries : HasSum a (iteratedDeriv n (fun z : ℂ => R (X + z • Y)) 0) :=
    packet9PreparedShellRoot_iteratedDeriv_hasSum_of_connectedEnvelope w g j X Y
      (hX ∅ (Or.inl rfl)) (hY ∅ (Or.inl rfl)) n hn hρ hEnv
  have hPath : iteratedDeriv n (fun z : ℂ => R (X + z • Y)) 0 =
      iteratedFDeriv ℂ n R X (fun _ => Y) := by
    let f (v : PreparedCoords w) := R (X + v)
    let L : ℂ →L[ℂ] PreparedCoords w := (1 : ℂ →L[ℂ] ℂ).smulRight Y
    have hR : ContDiffAt ℂ n R (X + 0) := by
      simpa only [add_zero] using hSmooth.of_le (m := n) le_top
    have hf : ContDiffAt ℂ n f 0 := hR.comp 0 (by fun_prop)
    have hf' : iteratedFDeriv ℂ n f 0 = iteratedFDeriv ℂ n R X := by
      simpa only [add_zero] using iteratedFDeriv_comp_add_left (f := R) n X 0
    change iteratedDeriv n (f ∘ L) 0 = _
    unfold iteratedDeriv
    rw [iteratedFDeriv_at_zero_comp_linear L hf, hf']
    simp [L, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have ha : Summable (fun p => ‖a p‖) := hM.of_nonneg_of_le (fun _ => norm_nonneg _) hBound
  calc
    _ = ‖∑' p, a p‖ := by rw [hSeries.tsum_eq, hPath]
    _ ≤ ∑' p, ‖a p‖ := norm_tsum_le_tsum_norm ha
    _ ≤ ∑' p, M p := ha.tsum_le_tsum hBound hM
    _ ≤ K * (stagedSeminormOf w H j Y)^n := hSum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
