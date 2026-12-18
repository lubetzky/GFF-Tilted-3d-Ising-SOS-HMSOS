-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticRestartDifferential
import all TiltedIsing.Impl.Reference.C3QuarticNativeStep
import all TiltedIsing.Impl.Reference.C3QuarticFirstOrder
import TiltedIsing.Impl.Reference.C3QuarticLimit
import TiltedIsing.Impl.Reference.C3WardFirstShellBudget
import Mathlib.Tactic

/-! # Propagation of the linear coefficient of the native restart -/

public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TwoBlock GMT20Parameters

private theorem wardWickSubstitute_coord_eq_zero_of_degree_lt
    {m d : ℕ} (C : Fin m → ℂ) (A : Alg m)
    (hA : ∀ S : Finset (Fin (4*m)), d < S.card → (basis m).coord S A = 0)
    (U : Finset (Fin (4*m))) (hU : d < U.card) :
    (basis m).coord U (partialWick C (substitute A)) = 0 := by
  classical
  rw [← (basis m).sum_repr A]
  simp only [map_sum, map_smul]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hS : d < S.card
  · rw [← Module.Basis.coord_apply, hA S hS, zero_smul]
  suffices h : (basis m).coord U (partialWick C (substitute (basis m S))) = 0 by
    rw [h, smul_zero]
  let Y := substitute (basis m S)
  change (basis m).coord U (partialWick C Y) = 0
  rw [← (basis m).sum_repr Y]
  simp only [map_sum, map_smul]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases hT : T.card = S.card
  · rw [partialWick, Module.Basis.constr_basis]
    split_ifs
    · rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (by
          intro he
          have hc := Finset.card_filter_le (s := T) (p := InPhiBlock)
          rw [← he, hT] at hc
          omega), smul_zero, smul_zero]
    · rw [map_zero, smul_zero]
  · have he := firstQuartic_coord_ιMulti_eq_zero
        (fun i : Fin S.card => Pi.single (S.orderEmbOfFin rfl i) (1 : ℂ)) shiftGen T hT
    rw [← basis_eq_ιMulti_self S, Module.Basis.coord_apply] at he
    rw [show (basis m).repr Y T = 0 from he, zero_smul]

/-- The centered free differential of the actual native absorbed step
preserves degree at most four. The kinetic ratio is read from the same incoming
potential. -/
theorem packet7C3NativePotential_succ_hasDerivAt_of_input
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c L : ℝ)
    (v : GMT20NativePotential) (j : ℕ)
    (A : Alg (irDim c L)) (η : ℂ)
    (hA : ∀ S : Finset (Fin (4*irDim c L)), 4 < S.card → (basis _).coord S A = 0)
    (hV : ∀ l : Alg (irDim c L) →ₗ[ℂ] ℂ, HasDerivAt (fun g =>
      l (gmt20NativePotential P χ c v g j L)) (l A) 0)
    (hz : HasDerivAt (fun g => P.scalarRatio
      (limitLocalValues c (gmt20NativePotential P χ c v g j))) η 0) :
    ∃ A' : Alg (irDim c L),
      (∀ l : Alg (irDim c L) →ₗ[ℂ] ℂ, HasDerivAt (fun g =>
        l (gmt20NativePotential P χ c v g (j+1) L)) (l A') 0) ∧
      (∀ S : Finset (Fin (4*irDim c L)), 4 < S.card → (basis _).coord S A' = 0) ∧
      quarticKernel c L A' = quarticKernel c L A := by
  classical
  let V (g : ℂ) := gmt20NativePotential P χ c v g j
  let z (g : ℂ) := P.scalarRatio (limitLocalValues c (V g))
  have hV₀ : V 0 = fun _ => 0 := gmt20NativePotential_zero P χ c v j
  have hz₀ : z 0 = 0 := by
    unfold z
    rw [hV₀, limitLocalValues_zero]
    change -(0 : ℂ) / (P.sqrtDisc : ℂ) = 0
    simp
  let K := localQuadratic c L (fun _ => 0) (fun w =>
    (Complex.I * P.sqrtDisc, -((w : ℤ) : ℂ) * P.sqrtDisc))
  let B := partialWick (P.shellCovariance c L j 0) (substitute (A - η • K))
  let A' := B - scalarPart B • (1 : Alg (irDim c L))
  have hDeriv (l : Alg (irDim c L) →ₗ[ℂ] ℂ) :
      HasDerivAt (fun g => l (gmt20NativePotential P χ c v g (j+1) L)) (l A') 0 :=
    packet7C3Shell_log_hasDerivAt_of_input P c L j hV (congrFun hV₀ L) hz hz₀ l
  have hdegree (S : Finset (Fin (4*irDim c L))) (hS : 4 < S.card) :
      (basis _).coord S (A - η • K) = 0 := by
    rw [map_sub, map_smul, hA S hS, shellQuartic_localQuadratic_coord_zero c L _ _ S (by omega),
      smul_zero, sub_zero]
  refine ⟨A', hDeriv, ?_, ?_⟩
  · intro S hS
    have hne : S ≠ ∅ := fun he => by simp [he] at hS
    dsimp only [A']
    rw [map_sub, map_smul, wardWickSubstitute_coord_eq_zero_of_degree_lt _ _ hdegree _ hS,
      ← basis_empty, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hne, smul_zero, sub_zero]
  · let φ : Alg (irDim c L) →ₗ[ℂ] ℂ :=
      if h : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L then
        ((L : ℂ)^6) • (basis _).coord (packet7C3QuarticSupport c L (0,0) h)
      else 0
    have hφ (U : Alg (irDim c L)) : φ U = quarticKernel c L U := by
      unfold φ quarticKernel
      split_ifs <;> rfl
    have h := (hDeriv φ).congr_of_eventuallyEq
      (Eventually.of_forall fun g => (hφ (gmt20NativePotential P χ c v g (j+1) L)).symm)
    rw [hφ] at h
    exact h.unique (packet7C3NativePotential_quartic_succ_hasDerivAt_of_input
      P χ c L v j A η hA hV hz)

/-- At any fixed depth, existence of the incoming plane kinetic derivatives
propagates the entire finite-period linear coefficient, with unit raw quartic.
The only kinetic derivatives used are those strictly before the chosen stop. -/
theorem packet7C3WardNativeDepth_hasDerivAt_on_large_periods_of_kinetic
    (G : AdaptedInfraredCutoffData) (j : ℕ)
    (hKinetic : ∀ k < j, DifferentiableAt ℂ (fun g => (packet7C3Parameters G).scalarRatio
      (limitLocalValues (packet7InitialRadius G)
        (gmt20NativePotential (packet7C3Parameters G) packet7C3UVProfile
          (packet7InitialRadius G) packet7Gaussian g k))) 0) :
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    ∀ᶠ L : ℝ in atTop, ∃ A : Alg (irDim c L),
      (∀ l : Alg (irDim c L) →ₗ[ℂ] ℂ, HasDerivAt (fun g =>
        l (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L)) (l A) 0) ∧
      (∀ u : Finset (Fin (4*irDim c L)), 4 < u.card → (basis _).coord u A = 0) ∧
      quarticKernel c L A = 1 := by
  induction j with
  | zero => exact packet7C3WardUVRestart_hasDerivAt_on_large_periods G
  | succ j ih =>
    intro c P
    filter_upwards [ih (fun k hk => hKinetic k (hk.trans (Nat.lt_succ_self j)))] with L hL
    obtain ⟨A, hA, hDegree, hQuartic⟩ := hL
    obtain ⟨A', hA', hDegree', hQuartic'⟩ :=
      packet7C3NativePotential_succ_hasDerivAt_of_input P packet7C3UVProfile c L packet7Gaussian j
        A _ hDegree hA (hKinetic j (Nat.lt_succ_self j)).hasDerivAt
    exact ⟨A', hA', hDegree', hQuartic'.trans hQuartic⟩

/-- The first absorbed successor has a degree-four linear coefficient
with unit raw quartic at all sufficiently large periods. Its incoming
kinetic derivative comes from the actual plane UV restart. -/
theorem packet7C3WardNativeDepthOne_hasDerivAt_on_large_periods
    (G : AdaptedInfraredCutoffData) :
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    ∀ᶠ L : ℝ in atTop, ∃ A : Alg (irDim c L),
      (∀ l : Alg (irDim c L) →ₗ[ℂ] ℂ, HasDerivAt (fun g =>
        l (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g 1 L)) (l A) 0) ∧
      (∀ u : Finset (Fin (4*irDim c L)), 4 < u.card → (basis _).coord u A = 0) ∧
      quarticKernel c L A = 1 := by
  apply packet7C3WardNativeDepth_hasDerivAt_on_large_periods_of_kinetic G 1
  intro k hk
  have hk₀ : k = 0 := Nat.lt_one_iff.mp hk
  subst k
  obtain ⟨r, hr, _, hAnalytic, _⟩ := packet7C3WardUVRestart_ratio_analytic_small_on_disc G
  exact (hAnalytic 0 (mem_ball_self hr)).differentiableAt

end TiltedIsing.Impl.Reference
