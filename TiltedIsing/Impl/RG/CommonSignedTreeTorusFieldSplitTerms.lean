-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitIndex
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedReadout

/-! # Source monomials on the original retained-field split histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer
open scoped Classical

/-- The labelled positive source order, word and connected order index
the named split rows on the output carrier of the physical grid. -/
abbrev PhysicalFieldSplitSeriesIndex
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (E : Finset CoefficientRgEdge) (n : ℕ) :=
  Σ m : ℕ, Σ word : Fin (m+1) → E, Σ k : ℕ, PhysicalFieldSplitIndex D hT word k n

/-- A cutoff-one split contraction with its labelled source monomial.
The coefficient already contains both the source and connected factorials. -/
@[expose] noncomputable def physicalFieldSplitTerm
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} (U : Finset (Fin (2*G.modes)))
    (i : PhysicalFieldSplitSeriesIndex D hT E G.modes)
    (X : CoefficientRgFiniteSource E) : ℂ :=
  physicalFieldSplitRow D β ξ hT G cut S O r i.2.1 1 U i.2.2.2 * ∏ l, X (i.2.1 l)

/-- All retained coordinates of degree two or four have a summable
envelope on the same source ball and a joint absolute repeated-readout
bound. This predicate concerns the contraction rows alone. The
constants (R,C_E,c,s_0) are supplied before size, twist and coordinate
by the common member selection. -/
@[expose] def PhysicalFieldSplitRowsAt
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ) (E : Finset CoefficientRgEdge)
    (R CE rate s₀ : ℝ) : Prop :=
  ∀ (U : Finset (Fin (2*G.modes))), U.card = 2 ∨ U.card = 4 →
    let row := physicalFieldSplitTerm D β ξ hT G cut S O r (E := E) U
    (∃ M : PhysicalFieldSplitSeriesIndex D hT E G.modes → ℝ,
      Summable M ∧ ∀ X ∈ Metric.ball 0 R, ∀ h, ‖row h X‖ ≤ M h) ∧
    ∀ (e : E),
      let read h := coefficientRgSourceTaylorReadout (row h) (fun _ : Fin 2 => e)
      Summable (fun h => ‖read h‖) ∧ (∑' h, ‖read h‖) ≤
        CE^(2+U.card) / (Real.sqrt s₀)^U.card * Real.exp (-rate * Real.sqrt ((T.scale : ℝ)*s₀))

/-- The named field row is entire on the source space. -/
theorem physicalFieldSplitTerm_analyticOnNhd
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} (U : Finset (Fin (2*G.modes)))
    (i : PhysicalFieldSplitSeriesIndex D hT E G.modes) :
    AnalyticOnNhd ℂ (physicalFieldSplitTerm D β ξ hT G cut S O r U i) Set.univ := by
  intro X _
  apply analyticAt_const.mul
  exact Finset.univ.analyticAt_fun_prod fun j _ =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : E => ℂ) (i.2.1 j)).analyticAt X

/-- The repeated readout keeps precisely the repeated degree-two source
slice of the original split index, with its existing signed coefficient. -/
theorem physicalFieldSplitTerm_repeatedReadout
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} (U : Finset (Fin (2*G.modes)))
    (i : PhysicalFieldSplitSeriesIndex D hT E G.modes) (e : E) :
    coefficientRgSourceTaylorReadout (physicalFieldSplitTerm D β ξ hT G cut S O r U i)
        (fun _ : Fin 2 => e) =
      if 2 = i.1+1 ∧ i.2.1 = (fun _ => e)
        then physicalFieldSplitRow D β ξ hT G cut S O r i.2.1 1 U i.2.2.2 else 0 := by
  classical
  rcases i with ⟨m, word, k, row⟩
  let c := physicalFieldSplitRow D β ξ hT G cut S O r word 1 U row
  let f := physicalFieldSplitTerm D β ξ hT G cut S O r U ⟨m, word, k, row⟩
  have hf : ContDiff ℂ 2 f := by
    apply contDiff_const.mul
    exact contDiff_prod fun j _ =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : E => ℂ) (word j)).contDiff
  change coefficientRgSourceTaylorReadout f (fun _ : Fin 2 => e) =
    if 2 = m+1 ∧ word = (fun _ => e) then c else 0
  rw [repeatedReadout_eq_line f 2 e hf]
  by_cases hw : word = fun _ => e
  · have hline : (fun t : ℂ => f (t • Pi.single e 1)) = fun t => t^(m+1) * c := by
      funext t
      unfold f physicalFieldSplitTerm
      rw [mul_comm]
      congr 1
      simp [hw]
    rw [hline, iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
    by_cases hm : 2 = m+1
    · have hDegree : m + 1 = 2 := hm.symm
      rw [if_pos hm, if_pos (And.intro hm hw), hDegree]
      exact inv_mul_cancel_left₀ (by norm_num) c
    · simp [hm]
  · have hline : (fun t : ℂ => f (t • Pi.single e 1)) = fun _ => 0 := by
      obtain ⟨j, hj⟩ : ∃ j, word j ≠ e := by
        by_contra! h
        exact hw (funext h)
      funext t
      unfold f physicalFieldSplitTerm
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Pi.single_eq_of_ne hj]), mul_zero]
    rw [hline]
    simp [hw]

end TiltedIsing.Impl.RG.Packet3

