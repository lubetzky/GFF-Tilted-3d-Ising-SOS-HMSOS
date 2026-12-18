-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingStoppedPolynomial
import TiltedIsing.Impl.Transfer.LastModeStoppedQuadratic

/-! # Ordering the retained pairs on the matched moving grid -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge

/-- Order the slow carrier with the discarded modes first and the two selected
characters last, in flavour order. The same order is used in both colours. -/
theorem exists_lastModeMovingOrder {α : Type} [Fintype α]
    (selected : Fin 2 → α) (hinj : Function.Injective selected) :
    ∃ (m : ℕ) (order : Fin (m + 2) ≃ α), ∀ ω, order (Fin.natAdd m ω) = selected ω := by
  classical
  let rest := {i : α // i ∉ Set.range selected}
  let m := Fintype.card rest
  let split : Fin m ⊕ Fin 2 ≃ α :=
    ((Fintype.equivFin rest).symm.sumCongr (Equiv.ofInjective selected hinj)).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ Set.range selected)))
  refine ⟨m, finSumFinEquiv.symm.trans split, fun ω => ?_⟩
  change split (finSumFinEquiv.symm (Fin.natAdd m ω)) = _
  rw [show finSumFinEquiv.symm (Fin.natAdd m ω) = Sum.inr ω by
    apply finSumFinEquiv.injective
    simp [finSumFinEquiv_apply_right]]
  rfl

/-- The field transformation in the ordered carrier. The colour-dependent
factors convert the Fourier normalization, and the common factor rescales
both fields, as in the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
noncomputable def lastModeMovingFieldChange {m : ℕ} (T : RGTorusShape)
    (perm : Equiv.Perm (Fin (m + 2))) (t : ℂ) (ht : t ≠ 0) :
    GeneratorSpace (m + 2) ≃ₗ[ℂ] GeneratorSpace (m + 2) :=
  have hnorm : lastModeFourierNormalization T ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  lastMode_generatorChange perm (lastModeFourierNormalization T * t)
    (t / lastModeFourierNormalization T) (mul_ne_zero hnorm ht) (div_ne_zero ht hnorm)

/-- The exact field change sends each basis pair to the ordered pair with
one common factor of `t` per field and the Fourier conversion per colour. -/
theorem lastModeMovingFieldChange_spec {m : ℕ} (T : RGTorusShape)
    (perm : Equiv.Perm (Fin (m + 2))) (t : ℂ) (ht : t ≠ 0) (i : Fin (m + 2)) :
    lastModeMovingFieldChange T perm t ht (blackVector i) =
      (lastModeFourierNormalization T * t) • blackVector (perm i) ∧
    lastModeMovingFieldChange T perm t ht (whiteVector i) =
      (t / lastModeFourierNormalization T) • whiteVector (perm i) := by
  unfold lastModeMovingFieldChange
  exact lastMode_generatorChange_spec _ _ _ _ _ _

/-- The powers of the field change from integrating the discarded pairs
cancel the corresponding powers of the inverse Jacobian. The remaining
two powers give the source factor `(Z / N)^2` (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastModeMovingFieldChange_inv_mul_discardedProduct {m : ℕ} (T : RGTorusShape)
    (perm : Equiv.Perm (Fin (m + 2))) (t Z : ℂ) (ht : t ≠ 0)
    (htZ : t ^ 2 = (T.scale : ℂ) / Z) (d : Fin m → ℂ) :
    let b := Pi.basisFun ℂ (Fin (2 * (m + 2)))
    (LinearMap.toMatrix b b (lastModeMovingFieldChange T perm t ht).toLinearMap).det⁻¹ *
      (∏ i, t ^ 2 * d i) = (Z / (T.scale : ℂ)) ^ 2 * ∏ i, d i := by
  intro b
  have hnorm : lastModeFourierNormalization T ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  have hprod : (lastModeFourierNormalization T * t) *
      (t / lastModeFourierNormalization T) = t ^ 2 := by
    field_simp
  have hne : (lastModeFourierNormalization T * t) * (t / lastModeFourierNormalization T) ≠ 0 := by
    rw [hprod]
    exact pow_ne_zero _ ht
  have h := lastMode_coordinateDeterminant_inv_mul_discardedProduct rfl
    (lastModeMovingFieldChange T perm t ht) perm _ _ hne
    (lastModeMovingFieldChange_spec T perm t ht) d
  rw [hprod, ← inv_pow, htZ, inv_div] at h
  rw [htZ]
  exact h

/-- Construct the zero-source stopped integral on the same moving slow carrier
as the first integration. The projection of each selected character is its
nearest momentum and the displacements stay on the plateau through `J`.
The two selected pairs are placed in the last slots before integration,
with the field scale fixed by the matched normalization (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.exists_movingStoppedReadout_of_setup
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ D.betaRange) {ξ : Ξ} (hξ : ξ ∈ D.parameterRange)
    {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (T : RGTorusShape) (hTmem : T ∈ D.tori) (y : Fin 3 → ℂ) (hy : IsUnitTwist y)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hP : sourceFastSetup F z = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    {H B : ℝ} (hB : 0 < B) (hT : rgTorusShapeNorm T ≤ H)
    (hchart : Real.sqrt 2 * ‖M.infrared.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ B)
    (hstart : B ≤ (T.scale : ℝ) * infraredScale M.infrared.shell 0)
    (hsmall : (2 * Real.pi) * (H / (T.scale : ℝ)) < Real.pi)
    (hsep : 2 * ((2 * Real.pi) * (H / (T.scale : ℝ))) <
      dist (rgFourierProjection (M.infrared.shell.p 0))
        (rgFourierProjection (M.infrared.shell.p 1))) :
    let Slow := FirstStepConvolutionSlow (witnessMovingModeCutoff T y (sourceFastSetup F z))
    ∃ (m J : ℕ) (q : Fin 2 → ℝ × ℝ) (order : Fin (m + 2) ≃ Slow)
      (t : ℂ) (ht : t ≠ 0),
      let hcard := Fintype.card_congr order.symm |>.trans (Fintype.card_fin (m + 2))
      let perm := (finCongr hcard.symm).trans ((Fintype.equivFin Slow).symm.trans order.symm)
      let k ω := rgFourierProjection (torusFirstStepActualModeMomentum y
        ((torusFirstStepCharacterModeIndex T).symm (order (Fin.natAdd m ω)).val))
      (∀ ω, witnessMovingModeCutoff T y (sourceFastSetup F z) (order (Fin.natAdd m ω)).val = 1) ∧
      (∀ ω, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        (rgFourierProjection (M.infrared.shell.p ω)) (k ω)) ∧
      (∀ ω, rgFourierProjection (M.infrared.shell.p ω + q ω) = k ω) ∧
      (∀ ω, ‖q ω‖ = dist (k ω) (rgFourierProjection (M.infrared.shell.p ω))) ∧
      B ≤ (T.scale : ℝ) * infraredScale M.infrared.shell J ∧
      (T.scale : ℝ) * infraredScale M.infrared.shell J < 2 * B ∧
      (∀ j ≤ J, ∀ ω, adaptedInfraredCutoff M.infrared j (q ω) = 1) ∧
      t ^ 2 = (T.scale : ℂ) / M.torusHistory.Z J ∧
      berezin 2 (lastModeMovingStoppedPolynomial T y F z hcard
        (lastModeMovingFieldChange T perm t ht)
        (witnessMovingIntegration T y F z
          (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hTmem w y (fun _ => 0))))) =
        rgBerezin D β hβ ξ hξ T hTmem w y hy.1 (fun _ => 0) := by
  have hselect := M.exists_movingModeSelection T y hχ hB hT hchart hstart hsmall hsep
  rw [← hP] at hselect
  obtain ⟨selected, J, q, hinj, hp, hnear, hq, hnorm, hlo, hhi, hplateau⟩ := hselect
  obtain ⟨m, order, horder⟩ := exists_lastModeMovingOrder selected hinj
  let t : ℂ := (T.scale / M.bulk.referenceNormalization J : ℝ).sqrt
  have hsq : t ^ 2 = (T.scale : ℂ) / M.torusHistory.Z J := by
    simpa only [t, LastModeMatchedDispersion.torusHistory, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_natCast] using
      congrArg (fun r : ℝ => (r : ℂ)) (Real.sq_sqrt
        (div_nonneg (Nat.cast_nonneg _) (M.bulk.referenceNormalization_pos J).le :
          0 ≤ (T.scale : ℝ) / M.bulk.referenceNormalization J))
  have ht : t ≠ 0 := by
    intro ht
    rw [ht, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsq
    exact (div_ne_zero (by exact_mod_cast T.scale.pos.ne') (M.torusHistory.Z_ne_zero J)) hsq.symm
  refine ⟨m, J, q, order, t, ht, ?_, ?_, ?_, ?_, hlo, hhi, hplateau, hsq, ?_⟩
  · intro ω
    rw [horder]
    exact le_antisymm (witnessMovingCutoff_mem_Icc F z _).2 (hp ω)
  · simpa only [horder] using hnear
  · simpa only [horder] using hq
  · simpa only [horder] using hnorm
  · exact lastModeMovingStoppedPolynomial_berezin_eq_rgBerezin_of_bareSymbol
      D β hβ ξ hξ T hTmem y hy w F z (hP ▸ M.bare_eq) _ _

end TiltedIsing.Impl.Transfer
