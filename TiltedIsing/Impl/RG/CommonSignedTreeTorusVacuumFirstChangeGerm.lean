-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeRows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedReadout
import Mathlib.Tactic

/-! # Positive source monomials of the named vacuum changes -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer
open scoped Classical

/-- Evaluate a named Taylor row at a source amplitude by restoring
its labelled source monomial. The coefficient includes the order
factorial. The constant term of the based logarithm is absent. -/
@[expose] noncomputable def physicalVacuumFirstChangeTerm
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (word : Fin (m+1) → E)
    (z : PhysicalVacuumFirstChangeIndex D hT word k)
    (X : CoefficientRgFiniteSource E) : ℂ :=
  physicalVacuumFirstChangeRow D β ξ hT G cut S O r word z * ∏ j, X (word j)

/-- Each named Taylor row defines an entire source monomial. -/
theorem physicalVacuumFirstChangeTerm_analyticOnNhd
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (word : Fin (m+1) → E)
    (z : PhysicalVacuumFirstChangeIndex D hT word k) :
    AnalyticOnNhd ℂ (physicalVacuumFirstChangeTerm D β ξ hT G cut S O r word z) Set.univ := by
  intro X _
  apply analyticAt_const.mul
  exact Finset.univ.analyticAt_fun_prod fun j _ =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : E => ℂ) (word j)).analyticAt X

/-- A repeated-source readout of a named source monomial selects exactly
the rows of that source order whose labelled word repeats the queried
edge. In particular at order two the readout of the matching monomial
is its signed contraction coefficient. -/
theorem physicalVacuumFirstChangeTerm_repeatedReadout
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (word : Fin (m+1) → E)
    (z : PhysicalVacuumFirstChangeIndex D hT word k) (n : ℕ) (e : E) :
    coefficientRgSourceTaylorReadout (physicalVacuumFirstChangeTerm D β ξ hT G cut S O r word z)
        (fun _ : Fin n => e) =
      if n = m+1 ∧ word = (fun _ => e)
        then physicalVacuumFirstChangeRow D β ξ hT G cut S O r word z else 0 := by
  let c := physicalVacuumFirstChangeRow D β ξ hT G cut S O r word z
  let f := physicalVacuumFirstChangeTerm D β ξ hT G cut S O r word z
  have hf : ContDiff ℂ n f := by
    apply contDiff_const.mul
    exact contDiff_prod fun j _ =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : E => ℂ) (word j)).contDiff
  change coefficientRgSourceTaylorReadout f (fun _ : Fin n => e) =
    if n = m+1 ∧ word = (fun _ => e) then c else 0
  rw [repeatedReadout_eq_line f n e hf]
  by_cases hw : word = fun _ => e
  · have hline : (fun t : ℂ => f (t • Pi.single e 1)) = fun t => t^(m+1) * c := by
      funext t
      unfold f physicalVacuumFirstChangeTerm
      rw [mul_comm]
      congr 1
      simp [hw]
    rw [hline, iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
    by_cases hn : n = m+1
    · subst n
      simp only [ite_true, hw, and_self]
      exact inv_mul_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero (m+1)) c
    · simp [hn]
  · have hline : (fun t : ℂ => f (t • Pi.single e 1)) = fun _ => 0 := by
      obtain ⟨j, hj⟩ : ∃ j, word j ≠ e := by
        by_contra! h
        exact hw (funext h)
      funext t
      unfold f physicalVacuumFirstChangeTerm
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Pi.single_eq_of_ne hj]), mul_zero]
    rw [hline]
    simp [hw]

end TiltedIsing.Impl.RG.Packet3

