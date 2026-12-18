-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedFactoring
public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseStructure
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # The tame projection on higher staged derivatives -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

private theorem iteratedFDeriv_at_zero_comp_linear {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} (L : G →L[ℂ] E) {n : ℕ} (hf : ContDiffAt ℂ n f 0) :
    iteratedFDeriv ℂ n (f ∘ L) 0 =
      (iteratedFDeriv ℂ n f 0).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨U, hU, h0, hDiff'⟩ := hf.contDiffOn' le_rfl (by simp)
  have hDiff : ContDiffOn ℂ n f U := by simpa using hDiff'
  have hLU : L 0 ∈ U := by simpa using h0
  have hp := (hU.preimage L.continuous).uniqueDiffOn (𝕜 := ℂ)
  have hfu : ContDiffAt ℂ n (f ∘ L) 0 := (hDiff.comp_continuousLinearMap L).contDiffAt
    ((hU.preimage L.continuous).mem_nhds hLU)
  have h := L.iteratedFDerivWithin_comp_right hDiff hU.uniqueDiffOn hp hLU (i := n) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hp hfu hLU, map_zero,
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hf h0] at h
  exact h

/-- Every iterated derivative of a smooth staged map on tame directions
depends only on the low-mode projections of those directions. -/
theorem staged_iteratedFDeriv_factors_of_add_eq (w : Window) {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] {f : PreparedCoords w → B}
    {a : PreparedCoords w} {n : ℕ} (hf : ContDiffAt ℂ n f a)
    (hAdd : ∀ v ∈ PreparedTame w, f (a + v) = f (a + stagedLowModeProjection w v))
    (y : Fin n → PreparedCoords w) (hy : ∀ i, y i ∈ PreparedTame w) :
    iteratedFDeriv ℂ n f a y =
      iteratedFDeriv ℂ n f a (fun i => stagedLowModeProjection w (y i)) := by
  classical
  let Q : PreparedCoords w →L[ℂ] PreparedCoords w :=
    (LinearMap.pi fun S =>
      if S = ∅ ∨ ¬ Even S.card then 0 else LinearMap.proj S).toContinuousLinearMap
  let P := (stagedLowModeProjection w).toContinuousLinearMap
  have hQ (v : PreparedCoords w) (S) :
      Q v S = if S = ∅ ∨ ¬ Even S.card then 0 else v S := by
    simp only [Q, LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply]
    split <;> rfl
  have hQ_tame (v : PreparedCoords w) : Q v ∈ PreparedTame w := by
    intro S hS
    rw [hQ, ite_eq_left hS]
  have hQ_eq (i : Fin n) : Q (y i) = y i := by
    funext S
    rw [hQ]
    split
    · exact ((hy i) S ‹_›).symm
    · rfl
  have hPQ (v : PreparedCoords w) : P (Q v) = P v := by
    funext S
    simp only [P, LinearMap.coe_toContinuousLinearMap', stagedLowModeProjection_apply]
    split
    · rename_i hm
      rw [hQ, ite_eq_right (not_or.mpr ⟨Finset.nonempty_iff_ne_empty.mp hm.1, not_not_intro hm.2.2⟩)]
    · rfl
  let g (v : PreparedCoords w) := f (a + v)
  have hf' : ContDiffAt ℂ n f (a + 0) := by simpa only [add_zero] using hf
  have hg : ContDiffAt ℂ n g 0 := hf'.comp 0 (by fun_prop)
  have he : g ∘ Q = g ∘ P := by
    funext v
    exact (hAdd (Q v) (hQ_tame v)).trans (congrArg g (hPQ v))
  have hD := congrArg (fun F => iteratedFDeriv ℂ n F 0 y) he
  rw [iteratedFDeriv_at_zero_comp_linear Q hg, iteratedFDeriv_at_zero_comp_linear P hg] at hD
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hQ_eq] at hD
  have h0 : iteratedFDeriv ℂ n g 0 = iteratedFDeriv ℂ n f a := by
    simpa only [add_zero] using iteratedFDeriv_comp_add_left (f := f) n a 0
  rw [h0] at hD
  exact hD

/-- Along a fixed direction the scalar path derivative is the corresponding
coordinate of the Fréchet derivative on the diagonal tuple. -/
theorem stagedUndividedStep_iteratedDeriv_path_eq (w : Window) (g : ℝ) (j : ℕ)
    (a y : PreparedCoords w)
    (hv : scalarPart (integrate (stagedStepCov w g j) (packet9ShellOfCoordinates a)) ≠ 0)
    (n : ℕ) (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    iteratedDeriv n (fun z : ℂ => stagedUndividedStep w g j (a + z • y) U) 0 =
      iteratedFDeriv ℂ n (stagedUndividedStep w g j) a (fun _ => y) U := by
  let f := stagedUndividedStep w g j
  let g' (x : PreparedCoords w) := f (a + x)
  let E : PreparedCoords w →L[ℂ] ℂ := ContinuousLinearMap.proj U
  let L : ℂ →L[ℂ] PreparedCoords w := (1 : ℂ →L[ℂ] ℂ).smulRight y
  have hf : ContDiffAt ℂ n f a := (stagedUndividedStep_analyticAt w g j a hv).contDiffAt
  have hf' : ContDiffAt ℂ n f (a + 0) := by simpa only [add_zero] using hf
  have hg : ContDiffAt ℂ n g' 0 := hf'.comp 0 (by fun_prop)
  have hg₀ : ContDiffAt ℂ n g' (L 0) := by simpa only [map_zero] using hg
  have hComp : ContDiffAt ℂ n (g' ∘ L) 0 := hg₀.comp 0 L.contDiff.contDiffAt
  have he := E.iteratedFDeriv_comp_left hComp (i := n) le_rfl
  have hg' : iteratedFDeriv ℂ n g' 0 = iteratedFDeriv ℂ n f a := by
    simpa only [add_zero] using iteratedFDeriv_comp_add_left (f := f) n a 0
  change iteratedDeriv n (E ∘ (g' ∘ L)) 0 = _
  have ha : iteratedDeriv n (E ∘ (g' ∘ L)) 0 =
      E (iteratedDeriv n (g' ∘ L) 0) :=
    congrArg (fun A : ContinuousMultilinearMap ℂ (fun _ : Fin n => ℂ) ℂ => A (fun _ => 1)) he
  rw [ha]
  unfold iteratedDeriv
  rw [iteratedFDeriv_at_zero_comp_linear L hg, hg']
  simpa [E, L, f, ContinuousMultilinearMap.compContinuousLinearMap_apply]

/-- At positive order the prepared derivative is the fixed field division
of the corresponding undivided derivative. The kinetic counterterm has no
perturbation dependence. -/
theorem packet9PreparedStep_iteratedFDeriv_eq_division (w : Window) (g : ℝ) (j : ℕ)
    (a : PreparedCoords w)
    (hv : scalarPart (integrate (stagedStepCov w g j) (packet9ShellOfCoordinates a)) ≠ 0)
    {n : ℕ} (hn : 0 < n) (y : Fin n → PreparedCoords w) :
    iteratedFDeriv ℂ n (packet9PreparedStep w g j) a y =
      stagedStepDivision w g j (iteratedFDeriv ℂ n (stagedUndividedStep w g j) a y) := by
  let f := stagedUndividedStep w g j
  let K := stagedStepKinetic w g j
  let Div := (stagedStepDivision w g j).toContinuousLinearMap
  have hf : ContDiffAt ℂ n f a := (stagedUndividedStep_analyticAt w g j a hv).contDiffAt
  have hK : ContDiffAt ℂ n (fun _ : PreparedCoords w => K) a := contDiffAt_const
  have hEq : packet9PreparedStep w g j = Div ∘ (f - fun _ => K) :=
    funext (packet9PreparedStep_eq_division w g j)
  let fK : PreparedCoords w → PreparedCoords w := fun _ => K
  have hfSub : ContDiffAt ℂ n (f - fK) a := hf.sub hK
  have hDiv := Div.iteratedFDeriv_comp_left hfSub (i := n) le_rfl
  have hZero : iteratedFDeriv ℂ n fK a = 0 :=
    congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℂ) (E := PreparedCoords w) hn.ne' K) a
  have hSub : iteratedFDeriv ℂ n (f - fK) a = iteratedFDeriv ℂ n f a := by
    rw [iteratedFDeriv_sub_apply hf hK, hZero, sub_zero]
  rw [hSub] at hDiv
  rw [hEq]
  exact congrArg (fun M : ContinuousMultilinearMap ℂ (fun _ : Fin n => PreparedCoords w)
    (PreparedCoords w) => M y) hDiv

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
