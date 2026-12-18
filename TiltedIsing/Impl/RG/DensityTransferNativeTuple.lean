-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeSubset
public import TiltedIsing.Impl.Reference.PositionTorusConnectedMaskedRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowProfileSubsets
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferReanchor

/-! # Ordered moving tuples on the complex native shell -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem nativeTransfer_discardedSubset_coord
    (w : Window) (g : ℂ) (j : ℕ) {r : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (S : ∀ i, Finset (Fin (f i)))
    (hS : ¬ (0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S))
    (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let C := Matrix.diagonal (nativeReceivingCovariance w.D g w.L j)
    let d (i : Fin (r+1)) (l : Fin (f i)) : List (ℝ × ℝ) := (dirs i l).map ![(1,0),(0,1)]
    let V (i : Fin (r+1)) := ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
      if l ∈ S i then (0, phiGen (nativeOrdinaryOccurrenceJet c w.L T a (β i l) (d i l) (y i (.inl l))))
      else (nativeOrdinaryFastJet c w.L T a (β i l) (d i l) (y i (.inl l)), 0))
    (basis _).coord u (phiEmbed (gaussianCovarianceJointCumulant C V)) = 0 := by
  classical
  intro c T a C d V
  let k := Classical.choice (centeredProjected_placement_exists S)
  let y₀ (i : Fin (r+1)) : (Fin (f i) ⊕ Fin 0) → ℝ × ℝ :=
    Sum.elim (fun l => y i (.inl l)) Fin.elim0
  by_cases hb : NativePositionSlotsBalanced β S
  · have hn : firstTreeRoleCount (referenceUV_torusPlacedRole β k.val) .external =
        ∑ i, (S i).card := by
      simpa only [Fintype.card_fin] using
        Fintype.card_congr (nativeCenteredExternalLabels β k.val k.property.1)
    have hz : firstTreeRoleCount (referenceUV_torusPlacedRole β k.val) .external = 0 :=
      hn.trans (Nat.eq_zero_of_not_pos fun hp => hS ⟨hp,hb⟩)
    have h := nativeOrdinaryLabelledRetainedSubset_eq_wickDensities
      w.D g j w.L hf β dirs S k.val k.property.1 k.property.2 hb y₀
    dsimp only at h
    rw [show gaussianCovarianceJointCumulant C V = _ from h, map_smul, map_smul]
    have hDegree {n : ℕ} (hn : n = 0) (v : Fin n → GeneratorSpace (irDim c w.L)) :
        (basis _).coord u (phiEmbed (ExteriorAlgebra.ιMulti ℂ n v)) = 0 := by
      subst n
      rw [ExteriorAlgebra.ιMulti_zero_apply, map_one, ← basis_empty, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_eq_of_ne hu.ne_empty]
    rw [hDegree hz, smul_zero]
  · let X (l : Fin (∑ i, (S i).card)) : GeneratorSpace (irDim c w.L) :=
      let z := referenceUV_placedSlotEquiv k.val k.property.1 l
      phiGen (nativeOrdinaryOccurrenceJet c w.L T a (β z.1 z.2.val) (d z.1 z.2.val)
        (y₀ z.1 (.inl z.2.val)))
    have hV : (fun i => nativeOrdinaryPlacedJetWord c w.L T a β d k.val X i (y₀ i)) = V :=
      funext (labelledRetainedPlaced_word_eq_subset c w.L T a β d S k.val k.property.1 k.property.2 y₀)
    rw [← hV, nativeOrdinaryPlacedJetCumulant_eq_zero_of_unbalanced c w.L T a C
      β k.val d X y₀ hb, map_zero, map_zero]

/-- The conserving tuple read of a native shell is the rooted Wick sum
at its complex coupling. Every source keeps its own transfer through
the finite retained-subset expansion. -/
theorem selectedNativeTransferTuple_coord_eq_cumulant
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ k, Even (f k))
    (β : ∀ k, Fin (f k) → Bool × Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (hDirs : ∀ k l, (dirs k l).length ≤ 2)
    (keep : Fin m ≃ Σ k, Fin (src k)) (q : Fin m → ℤ × ℤ)
    (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
    [∀ k, IsFiniteMeasure (U k).variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L)))
    (hu : u.Nonempty) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let window : Window := ⟨D, L, hL, 0⟩
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let read := (basis _).coord u
    let Valid := {S : ∀ k, Finset (Fin (f k)) //
      0 < ∑ k, (S k).card ∧ NativePositionSlotsBalanced β S}
    let K (S : Valid) := nativePositionRetainedSubsetOfSlots hf β S
    let ν (S : Valid) := (K S).coefficient (nativePositionShellGeometryT D g j L)
      0 dirs keep U (fun _ => 1) 1
    let input k := finiteWindowTransferWord window (β k) (dirs k)
      (fun l => q (keep.symm ⟨k,l⟩)) (U k)
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    (∑ S : Valid, read (finiteWindowTransferWord window (K S).colors ((K S).directions dirs) q (ν S))) =
      (r.factorial : ℂ)⁻¹ * read (phiEmbed (gaussianCovarianceJointCumulant C
        (fun k => splitAlg (substitute (input k))))) := by
  classical
  intro D c T window C read Valid K ν input hConserve
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let Y := ∀ k, (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ
  let d (k : Fin (r+1)) (l : Fin (f k)) : List (ℝ × ℝ) := (dirs k l).map ![(1,0),(0,1)]
  let profile (k : Fin (r+1)) (y : (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) :=
    ∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q (keep.symm ⟨k,l⟩)))⁻¹
  have hm (k : Fin (r+1)) : Measurable (profile k) := by
    apply Finset.measurable_prod
    intro l _
    simp_rw [finiteWindowTransferCharacter_inv_eq_fourier]
    unfold dot
    fun_prop
  have hB (k : Fin (r+1)) (y) : ‖profile k y‖ ≤ 1 := by
    simp only [profile, norm_prod, finiteWindowTransferCharacter_inv_eq_fourier,
      Complex.norm_exp_I_mul_ofReal, Finset.prod_const_one, le_refl]
  let phase (y : Y) := ∏ l, (finiteWindowTransferCharacter T
    (y (keep l).1 (.inr (keep l).2)) (q l))⁻¹
  have hPhase (y : Y) : (∏ k, profile k (y k)) = phase y := by
    let v (z : Σ k, Fin (src k)) :=
      (finiteWindowTransferCharacter T (y z.1 (.inr z.2)) (q (keep.symm z)))⁻¹
    simpa only [profile, phase, v, Equiv.symm_apply_apply] using
      ((keep.prod_comp v).trans (Fintype.prod_sigma' fun k l => v ⟨k,l⟩)).symm
  let μ := referenceUV_coefficientProduct (fun k => referenceUV_restoreCoefficient T (U k))
  let retained (S : ∀ k, Finset (Fin (f k))) (y : Y) (k : Fin (r+1)) :=
    ExteriorAlgebra.ιMulti ℂ (f k) (fun l => if l ∈ S k then
      (0, phiGen (nativeOrdinaryOccurrenceJet c L T a (β k l) (d k l) (y k (.inl l))))
      else (nativeOrdinaryFastJet c L T a (β k l) (d k l) (y k (.inl l)), 0))
  let term (S : ∀ k, Finset (Fin (f k))) := ∫ᵛ y, phase y * read
    (phiEmbed (gaussianCovarianceJointCumulant C (retained S y)))
    ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
  have hRaw : read (phiEmbed (gaussianCovarianceJointCumulant C
      (fun k => splitAlg (substitute (input k))))) = ∑ S, term S := by
    have hIntegral := nativeTransferWord_cumulant_eq_integral window g j β dirs
      (fun k l => q (keep.symm ⟨k,l⟩)) U u
    have hSubsets := packet8_finiteWindow_profileCumulant_integral_eq_retainedSubsets
      c L T a C β d U profile hm (fun _ => 1) hB read
    let vertex (y : Y) (k : Fin (r+1)) := ExteriorAlgebra.ιMulti ℂ (f k) (fun l =>
      nativeOrdinaryOccurrenceJet c L T a (β k l) (d k l) (y k (.inl l)))
    change read (phiEmbed (gaussianCovarianceJointCumulant C
      (fun k => splitAlg (substitute (input k))))) =
        ∫ᵛ y, (∏ k, profile k (y k)) * read (phiEmbed
          (gaussianCovarianceJointCumulant C (fun k => splitAlg (substitute (vertex y k)))))
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ] at hIntegral
    dsimp only at hSubsets
    simp_rw [hPhase] at hIntegral hSubsets
    exact hIntegral.trans hSubsets
  have hGood (S : Valid) :
      read (finiteWindowTransferWord window (K S).colors ((K S).directions dirs) q (ν S)) =
        (r.factorial : ℂ)⁻¹ * term S.val :=
    selectedNativeTransferSubset_coord_eq_integral P i g j hz hL hf (K S) dirs hDirs keep q U u hConserve
  have hBad (S : {S : ∀ k, Finset (Fin (f k)) //
      ¬ (0 < ∑ k, (S k).card ∧ NativePositionSlotsBalanced β S)}) : term S.val = 0 := by
    have hZero (y : Y) : read (phiEmbed (gaussianCovarianceJointCumulant C (retained S.val y))) = 0 :=
      nativeTransfer_discardedSubset_coord window g j hf β dirs S.val S.property y u hu
    simp only [term, hZero, mul_zero, VectorMeasure.integral_zero]
  rw [hRaw, ← Fintype.sum_subtype_add_sum_subtype
    (fun S : ∀ k, Finset (Fin (f k)) => 0 < ∑ k, (S k).card ∧ NativePositionSlotsBalanced β S)
    term, Finset.sum_eq_zero (fun S _ => hBad S), add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => hGood S

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
