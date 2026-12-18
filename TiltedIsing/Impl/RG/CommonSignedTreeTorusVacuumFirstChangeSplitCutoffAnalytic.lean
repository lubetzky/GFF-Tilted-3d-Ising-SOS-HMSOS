-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitCutoffIndex
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeAnalytic
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedReadout
import Mathlib.Tactic

/-! # Analytic summation with distinct exceptional cutoff rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer
open scoped Classical

/-- Evaluate a named Taylor row at a source amplitude by restoring
its labelled source monomial. The coefficient includes the order
factorial. The constant term of the based logarithm is absent. -/
@[expose] noncomputable def physicalVacuumTreeSplitCutoffTerm
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (word : Fin (m+1) → E)
    (z : PhysicalVacuumTreeSplitCutoffIndex D hT word k)
    (X : CoefficientRgFiniteSource E) : ℂ :=
  physicalVacuumTreeSplitCutoffRow D β ξ hT G cut S O r word z * ∏ j, X (word j)

/-- Each named Taylor row defines an entire source monomial. -/
theorem physicalVacuumTreeSplitCutoffTerm_analyticOnNhd
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (word : Fin (m+1) → E)
    (z : PhysicalVacuumTreeSplitCutoffIndex D hT word k) :
    AnalyticOnNhd ℂ (physicalVacuumTreeSplitCutoffTerm D β ξ hT G cut S O r word z) Set.univ := by
  intro X _
  apply analyticAt_const.mul
  exact Finset.univ.analyticAt_fun_prod fun j _ =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : E => ℂ) (word j)).analyticAt X

/-- A repeated-source readout of a named source monomial selects exactly
the rows of that source order whose labelled word repeats the queried
edge. In particular at order two the readout of the matching monomial
is its signed contraction coefficient. -/
theorem physicalVacuumTreeSplitCutoffTerm_repeatedReadout
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (word : Fin (m+1) → E)
    (z : PhysicalVacuumTreeSplitCutoffIndex D hT word k) (n : ℕ) (e : E) :
    coefficientRgSourceTaylorReadout (physicalVacuumTreeSplitCutoffTerm D β ξ hT G cut S O r word z)
        (fun _ : Fin n => e) =
      if n = m+1 ∧ word = (fun _ => e)
        then physicalVacuumTreeSplitCutoffRow D β ξ hT G cut S O r word z else 0 := by
  let c := physicalVacuumTreeSplitCutoffRow D β ξ hT G cut S O r word z
  let f := physicalVacuumTreeSplitCutoffTerm D β ξ hT G cut S O r word z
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
      unfold f physicalVacuumTreeSplitCutoffTerm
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
      unfold f physicalVacuumTreeSplitCutoffTerm
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Pi.single_eq_of_ne hj]), mul_zero]
    rw [hline]
    simp [hw]

/-- The analytic row retains the source order, the labelled source word
and the named first change at the original connected order. -/
abbrev PhysicalVacuumTreeSplitCutoffSeriesIndex
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (E : Finset CoefficientRgEdge) :=
  Σ m : ℕ, Σ word : Fin (m+1) → E, Σ k : ℕ, PhysicalVacuumTreeSplitCutoffIndex D hT word k

private def repeatedVacuumTreeSplitCutoffMonomialIndex
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {hT : T ∈ D.tori} {E : Finset CoefficientRgEdge} (e : E) :
    (Σ k, PhysicalVacuumTreeSplitCutoffIndex D hT (fun _ : Fin 2 => e) k) ↪
      PhysicalVacuumTreeSplitCutoffSeriesIndex D hT E where
  toFun i := ⟨1, fun _ => e, i⟩
  inj' := by intro x y h; cases h; rfl

/-- The common source-order majorant gives absolute summability on the
source ball and identifies the repeated Taylor readout through the sum.
The proof uses analyticity of the individual rows internally. The mass
of the repeated readout comes from the repeated-word slice.
Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumTreeSplitCutoff_analytic_of_jointMajorant
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ) {E : Finset CoefficientRgEdge}
    {B L R : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hR : 0 < R)
    (hPacking : (L * E.card) * E.card * R ≤ 1/2) :
    let c (m : ℕ) (word : Fin (m+1) → E) (i : Σ k, PhysicalVacuumTreeSplitCutoffIndex D hT word k) :=
      physicalVacuumTreeSplitCutoffRow D β ξ hT G cut S O r word i.2
    let row (i : PhysicalVacuumTreeSplitCutoffSeriesIndex D hT E) :=
      physicalVacuumTreeSplitCutoffTerm D β ξ hT G cut S O r i.2.1 i.2.2.2
    (∀ m word, Summable (fun i => ‖c m word i‖) ∧ (∑' i, ‖c m word i‖) ≤ B * L^(m+1)) →
    (∀ X ∈ Metric.ball 0 R, Summable (fun i => ‖row i X‖) ∧ (∑' i, ‖row i X‖) ≤ 2*B) ∧
    ∀ (e : E) (d : ℂ), HasSum (c 1 (fun _ => e)) d →
      let read (i : PhysicalVacuumTreeSplitCutoffSeriesIndex D hT E) :=
        coefficientRgSourceTaylorReadout (row i) (fun _ : Fin 2 => e)
      Summable (fun i => ‖read i‖) ∧ (∑' i, ‖read i‖) ≤ B * L^2 ∧
      HasSum read d ∧
      coefficientRgSourceTaylorReadout (fun X => ∑' i, row i X) (fun _ : Fin 2 => e) = d := by
  intro c row h
  have hCoeff := vacuumMonomialSeries_basisEnvelope c hB hL h
  have hAnalytic i : AnalyticOnNhd ℂ (row i) (Metric.ball 0 R) :=
    (physicalVacuumTreeSplitCutoffTerm_analyticOnNhd D β ξ hT G cut S O r i.2.1 i.2.2.2).mono
      (Set.subset_univ _)
  obtain ⟨hDisc, hRead⟩ := sourceWindingReadout_of_basisEnvelope row (fun X => ∑' i, row i X)
    hB (mul_nonneg hL (Nat.cast_nonneg _)) hR hPacking hAnalytic hCoeff Filter.EventuallyEq.rfl
  refine ⟨hDisc, ?_⟩
  intro e d hd read
  let emb := repeatedVacuumTreeSplitCutoffMonomialIndex (D := D) (hT := hT) e
  have hext (i : PhysicalVacuumTreeSplitCutoffSeriesIndex D hT E) :
      read i = Function.extend emb (c 1 (fun _ => e)) (fun _ => 0) i := by
    rcases i with ⟨m,word,k,z⟩
    change coefficientRgSourceTaylorReadout
      (physicalVacuumTreeSplitCutoffTerm D β ξ hT G cut S O r word z) (fun _ : Fin 2 => e) = _
    rw [physicalVacuumTreeSplitCutoffTerm_repeatedReadout]
    by_cases hm : m = 1
    · subst m
      by_cases hw : word = fun _ => e
      · subst word
        simp only [ite_true, and_self]
        change c 1 (fun _ => e) ⟨k,z⟩ =
          Function.extend emb (c 1 (fun _ => e)) (fun _ => 0) (emb ⟨k,z⟩)
        exact (emb.injective.extend_apply _ _ ⟨k,z⟩).symm
      · rw [ite_eq_right (fun h' => hw h'.2), Function.extend_apply']
        rintro ⟨i, hi⟩
        exact hw (congrArg Sigma.fst (Sigma.mk.inj_iff.mp hi).2.eq).symm
    · rw [ite_eq_right (fun h' => hm (by omega)), Function.extend_apply']
      rintro ⟨i, hi⟩
      exact hm (congrArg Sigma.fst hi).symm
  have hreadRange (i : PhysicalVacuumTreeSplitCutoffSeriesIndex D hT E) (hi : i ∉ Set.range emb) :
      read i = 0 := by rw [hext, Function.extend_apply' _ _ _ hi]
  have hreadEmb (i) : read (emb i) = c 1 (fun _ => e) i := by
    rw [hext, emb.injective.extend_apply]
  have hSigned : HasSum read d := by
    apply (emb.injective.hasSum_iff (fun i hi => hreadRange i hi)).mp
    rwa [show read ∘ emb = c 1 (fun _ => e) from funext hreadEmb]
  have hNorm := (hCoeff 2 (fun _ => e)).1
  refine ⟨hNorm, ?_, hSigned, (hRead 2 (fun _ => e)).1.unique hSigned⟩
  have hMass : HasSum (fun i => ‖read (emb i)‖) (∑' i, ‖c 1 (fun _ => e) i‖) := by
    simp_rw [hreadEmb]
    exact (h 1 (fun _ => e)).1.hasSum
  have hMass' : HasSum (fun i => ‖read i‖) (∑' i, ‖c 1 (fun _ => e) i‖) := by
    apply (emb.injective.hasSum_iff
      (fun i hi => by show ‖read i‖ = 0; rw [hreadRange i hi, norm_zero])).mp
    exact hMass
  rw [hMass'.tsum_eq]
  exact (h 1 (fun _ => e)).2

end TiltedIsing.Impl.RG.Packet3

