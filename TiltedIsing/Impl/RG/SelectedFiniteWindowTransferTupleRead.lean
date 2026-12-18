-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferSubset
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
public import TiltedIsing.Impl.RG.SelectedFiniteWindowProfileSubsets
public import TiltedIsing.Impl.RG.SelectedFiniteWindowProfileCumulant
public import TiltedIsing.Impl.Reference.PositionTorusConnectedMaskedRead
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Tactic

/-! # Signed positive-field transfer reads of finite-window tuples -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem transferTuple_discardedSubset_coord_zero
    (w : Window) (g : ℝ) (j : ℕ)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    {r : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (S : ∀ i, Finset (Fin (f i)))
    (hS : ¬ (0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S))
    (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let d (i : Fin (r+1)) (l : Fin (f i)) := (dirs i l).map ![(1,0),(0,1)]
    let P (i : Fin (r+1)) := ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
      if l ∈ S i then (0, phiGen (nativeOrdinaryOccurrenceJet c w.L T a (β i l) (d i l) (y i (.inl l))))
      else (nativeOrdinaryFastJet c w.L T a (β i l) (d i l) (y i (.inl l)), 0))
    (basis _).coord u (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C) P)) = 0 := by
  classical
  intro c T a C d P
  let k := Classical.choice (centeredProjected_placement_exists S)
  let y' (i : Fin (r+1)) : (Fin (f i) ⊕ Fin 0) → ℝ × ℝ :=
    Sum.elim (fun l => y i (.inl l)) Fin.elim0
  by_cases hb : NativePositionSlotsBalanced β S
  · have hn : firstTreeRoleCount (referenceUV_torusPlacedRole β k.val) .external =
        ∑ i, (S i).card := by
      simpa only [Fintype.card_fin] using
        Fintype.card_congr (nativeCenteredExternalLabels β k.val k.property.1)
    have hz : firstTreeRoleCount (referenceUV_torusPlacedRole β k.val) .external = 0 :=
      hn.trans (Nat.eq_zero_of_not_pos fun hp => hS ⟨hp,hb⟩)
    have h := packet8_finiteWindowRetainedSubset_eq_wickDensities
      w g j hf β dirs S k.val k.property.1 k.property.2 hb y'
    dsimp only at h
    rw [show gaussianCovarianceJointCumulant (Matrix.diagonal C) P = _ from h, map_smul, map_smul]
    have hdegree {n : ℕ} (hn : n = 0) (v : Fin n → GeneratorSpace (irDim c w.L)) :
        (basis _).coord u (phiEmbed (ExteriorAlgebra.ιMulti ℂ n v)) = 0 := by
      subst n
      rw [ExteriorAlgebra.ιMulti_zero_apply, map_one]
      rw [← basis_empty, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hu.ne_empty]
    rw [hdegree hz, smul_zero]
  · let X (l : Fin (∑ i, (S i).card)) : GeneratorSpace (irDim c w.L) :=
      let z := referenceUV_placedSlotEquiv k.val k.property.1 l
      phiGen (nativeOrdinaryOccurrenceJet c w.L T a (β z.1 z.2.val) (d z.1 z.2.val)
        (y' z.1 (.inl z.2.val)))
    have hP : (fun i => nativeOrdinaryPlacedJetWord c w.L T a β d k.val X i (y' i)) = P :=
      funext (labelledRetainedPlaced_word_eq_subset c w.L T a β d S k.val k.property.1 k.property.2 y')
    rw [← hP, nativeOrdinaryPlacedJetCumulant_eq_zero_of_unbalanced c w.L T a
      (Matrix.diagonal C) β k.val d X y' hb, map_zero, map_zero]

/-- The actual finite-window cumulant of a tuple of transfer-tested
words is the sum of its positive balanced placed histories. The same
ordered source allocation tests both the incoming and outgoing words. -/
theorem packet8_finiteWindowTransferTuple_coord_eq_positiveHistories
    (w : Window) (g : ℝ) (j : ℕ)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keep : Fin m ≃ Σ i, Fin (src i)) (p : Fin m → ℤ × ℤ)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let X i := finiteWindowTransferWord w (β i) (dirs i) (fun l => p (keep.symm ⟨i,l⟩)) (U i)
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (p l)) →
    (basis _).coord u (phiEmbed (gaussianCovarianceJointCumulant
      (Matrix.diagonal C) (fun i => splitAlg (substitute (X i))))) =
    (T : ℂ)^2 * ∑ S : {S : ∀ i, Finset (Fin (f i)) //
        0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S},
      let K := nativePositionRetainedSubsetOfSlots hf β S
      let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
      let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
      ∑ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
        ∫ᵛ x, (nativeOrdinaryLabelledRetainedRead c w.L T a ((basis _).coord u)
          K.colors (fun l => (K.directions dirs l).map ![(1,0),(0,1)]) (x ∘ Sum.inl)) *
          ∏ l, (finiteWindowTransferCharacter T (x (.inr l)) (p l))⁻¹
        ∂[ContinuousLinearMap.mul ℝ ℂ; nativePositionPlacedHistoryRow G K.occurrences K.pick
          H 0 χ ψ dirs keep (.inl ⟨0,K.degree_pos⟩) U 1] := by
  classical
  intro c T a C G X hNeutral
  let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let read := (basis (irDim c w.L)).coord u
  let e : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
  let d (i : Fin (r+1)) (l : Fin (f i)) := (dirs i l).map e
  let profile (i : Fin (r+1)) (x : (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :=
    ∏ l, (finiteWindowTransferCharacter T (x (.inr l)) (p (keep.symm ⟨i,l⟩)))⁻¹
  have hm (i : Fin (r+1)) : Measurable (profile i) := by
    apply Finset.measurable_prod
    intro l _
    simp_rw [finiteWindowTransferCharacter_inv_eq_fourier]
    unfold dot
    fun_prop
  have hB (i : Fin (r+1)) (x : (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :
      ‖profile i x‖ ≤ 1 := by
    simp only [profile, norm_prod, finiteWindowTransferCharacter_inv_eq_fourier,
      Complex.norm_exp_I_mul_ofReal, Finset.prod_const_one, le_refl]
  let phase (y : Y) := ∏ l, (finiteWindowTransferCharacter T
    (y (keep l).1 (.inr (keep l).2)) (p l))⁻¹
  have hPhase (y : Y) : (∏ i, profile i (y i)) = phase y := by
    let v (s : Σ i, Fin (src i)) :=
      (finiteWindowTransferCharacter T (y s.1 (.inr s.2)) (p (keep.symm s)))⁻¹
    simpa only [profile, phase, v, Equiv.symm_apply_apply] using
      ((keep.prod_comp v).trans (Fintype.prod_sigma' fun i l => v ⟨i,l⟩)).symm
  let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
  let P (S : ∀ i, Finset (Fin (f i))) (y : Y) (i : Fin (r+1)) :=
    ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
      let v := nativeOrdinaryOccurrenceJet c w.L T a (β i l) (d i l) (y i (.inl l))
      if l ∈ S i then (0, phiGen v)
      else (nativeOrdinaryFastJet c w.L T a (β i l) (d i l) (y i (.inl l)), 0))
  let term (S : ∀ i, Finset (Fin (f i))) := ∫ᵛ y, phase y *
    read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C) (P S y)))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
  let W (i : Fin (r+1)) (y : (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :=
    ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
      nativeOrdinaryOccurrenceJet c w.L T a (β i l) (d i l) (y (.inl l)))
  let V (i : Fin (r+1)) :=
    ∑ v : Finset (Fin (4*irDim c w.L)),
      (∫ᵛ y, profile i y * (basis _).coord v (W i y)
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U i)]) • basis _ v
  have hX (i : Fin (r+1)) : V i = X i := by
    unfold V X finiteWindowTransferWord
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    apply VectorMeasure.integral_congr_ae
    exact Filter.Eventually.of_forall fun y => mul_comm _ _
  have hProd := packet8_finiteWindow_profileCumulant_eq_integral w g j β d U
    profile hm (fun _ => 1) hB read
  change read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
    (fun i => splitAlg (substitute (V i))))) = _ at hProd
  simp_rw [hX] at hProd
  have he := packet8_finiteWindow_profileCumulant_integral_eq_retainedSubsets c w.L T a
    (Matrix.diagonal C) β d U profile hm (fun _ => 1) hB read
  dsimp only at he
  simp_rw [hPhase] at hProd he
  have hRaw : read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (X i))))) = ∑ S, term S := hProd.trans he
  let Good (S : ∀ i, Finset (Fin (f i))) :=
    0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S
  have hZero (S : {S // ¬ Good S}) : term S.val = 0 := by
    have hz (y : Y) : read (phiEmbed (gaussianCovarianceJointCumulant
        (Matrix.diagonal C) (P S.val y))) = 0 :=
      transferTuple_discardedSubset_coord_zero w g j hf β dirs S.val S.property y u hu
    simp only [term, hz, mul_zero, VectorMeasure.integral_zero]
  change read _ = _
  rw [hRaw, ← Fintype.sum_subtype_add_sum_subtype Good term,
    Finset.sum_eq_zero (fun S _ => hZero S), add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  let K := nativePositionRetainedSubsetOfSlots hf β S
  let k := Classical.choice (centeredProjected_placement_exists S.val)
  exact packet8_finiteWindowRetainedSubset_transferCoord_eq_historySum w g j hf β dirs
    S.val k.val k.property.1 k.property.2 S.property.2 keep U u p hNeutral (.inl ⟨0,K.degree_pos⟩)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
