-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSelectedMoment
public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSupport
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import all TiltedIsing.Impl.Transfer.WitnessEndpointConnectedShell
import all TiltedIsing.Impl.Transfer.LastModeMovingCausalQuadraticBulkError
import TiltedIsing.Impl.Transfer.LastModeMovingTerminalLog
import TiltedIsing.Impl.Transfer.LastModeMovingTerminalConnected
import TiltedIsing.Impl.RG.GaussianPartialProjection
import TiltedIsing.Impl.RG.ReferenceLatticeUVNaturality
import TiltedIsing.Impl.RG.ReferenceUVNormalizedLog
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses

/-! # Scalar logarithm of the sampled terminal chart -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG Dimers Lozenge
open scoped Classical
open scoped FirstSourceGaussianBanach

private theorem shellScalar_eq_gaussian {n m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (ξ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (X : Algebra n) :
    grassmannScalarPart d (finiteVolumeShellMoment C ξ ψ X) =
      gaussianCovarianceFunctional C (ExteriorAlgebra.map ξ X) := by
  let F := ExteriorAlgebra.map (ξ.prod ψ) X
  let discard : GeneratorSpace d →ₗ[ℂ] GeneratorSpace 0 := 0
  have hmap := referenceLatticeUV_externalCovarianceFunctional_map_prodMap C discard F
  have he : ExteriorAlgebra.map (LinearMap.id.prodMap discard) F =
      referenceUV_externalSubstitution (0 : GeneratorSpace m →ₗ[ℂ] GeneratorSpace 0)
        (ExteriorAlgebra.map ξ X) := by
    simp only [F, referenceUV_externalSubstitution, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    congr 2
    ext x <;> simp [discard]
  rw [he, externalCovarianceFunctional_substitution_zero] at hmap
  have hs := congrArg (grassmannScalarPart 0) hmap
  rw [map_smul, referenceUV_scalarPart_one, smul_eq_mul, mul_one, grassmannScalarPart_exteriorMap] at hs
  exact hs.symm

set_option backward.isDefEq.respectTransparency false in
/-- The scalar coefficient of the selected terminal moment is the
vacuum on its bounded rescaled discarded modes. Its logarithm gives the
last scalar increment of the same stopped polynomial used for the
marked inequality (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem lastMode_sampledTerminalScalar_log_of_rescaledChart
    (b : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ {d m : ℕ}, m ≤ b → ∀ (e : Fin (m + 2) ↪ Fin d)
        (v : Fin d → ℂ) (c : ℂ) (g : Fin m → ℂ) (Y : Algebra d),
        (∀ i, i ∉ Set.range (e ∘ Fin.castAdd 2) → v i = 0) →
        (∀ i, ‖g i‖ ≤ B) →
        (∀ i, c ^ 2 * g i = v (e (Fin.castAdd 2 i))) →
        IsNilpotent Y →
        let read := ExteriorAlgebra.map ((diracScalarGeneratorMap c id id).comp
          (lastModeGridRestriction e))
        ‖read Y‖ < η →
        let z := grassmannScalarPart 2 (finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id
          (c • lastModeGridRestriction (e ∘ Fin.natAdd m)) (IsNilpotent.exp Y))
        ‖z - 1‖ < 1 / 2 ∧ Complex.exp (Complex.log z) = z ∧
          ‖Complex.log z‖ ≤ C * ‖read Y‖ := by
  obtain ⟨η, C, hη, hC, hlog⟩ := lastMode_terminalGaussian_log_of_boundedModes b B hB
  let P (m : ℕ) : Algebra (m + 2) →ₐ[ℂ] Algebra m :=
    ExteriorAlgebra.map (lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2)))
  let L (m : ℕ) := (P m).toLinearMap.toContinuousLinearMap
  let K := 1 + ∑ j ∈ Finset.range (b + 1), ‖L j‖
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨η / K, C * K, div_pos hη hK, mul_pos hC hK, ?_⟩
  intro d m hm e v c g Y hv hg hscale hY read hsmall z
  have hL : ‖L m‖ ≤ K := by
    have hsum := Finset.single_le_sum (f := fun j => ‖L j‖) (fun i _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    dsimp only [K]
    linarith only [hsum]
  have hread : ‖P m (read Y)‖ ≤ K * ‖read Y‖ :=
    ((L m).le_opNorm (read Y)).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hsmall' : ‖P m (read Y)‖ < η := hread.trans_lt (by
    rw [mul_comm]
    exact (lt_div_iff₀ hK).mp hsmall)
  have heq := lastMode_terminalSelectedMoment_rescale e v hv c g hscale (IsNilpotent.exp Y)
  have hz : z = gaussianCovarianceFunctional (Matrix.diagonal g) (NormedSpace.exp (P m (read Y))) := by
    change grassmannScalarPart 2 _ = _
    rw [heq, shellScalar_eq_gaussian]
    congr 1
    change P m (read (IsNilpotent.exp Y)) = _
    rw [IsNilpotent.map_exp hY, IsNilpotent.map_exp (hY.map read)]
    exact (endpoint_exp_eq_nilpotent_exp _ ((hY.map read).map (P m))).symm
  obtain ⟨hclose, hexp, hbound⟩ := hlog m hm g hg (P m (read Y)) hsmall'
  rw [hz]
  refine ⟨hclose, hexp, hbound.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hread hC.le

set_option backward.isDefEq.respectTransparency false in
/-- The scalar and normalized connected part of the terminal output
are controlled in its rescaled field units. The covariance and mode count use the same stop
S.J + 1, with normalization Z at S.J, as the canonical stopped moment
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_f54TerminalScalar_and_action_of_boundedReadout
    (F : DressedDispersionSourceExactZeroFamily) {H hi : ℝ}
    (hH : 0 < H) (hhi : 0 ≤ hi) :
    ∃ ε η C : ℝ, 0 < ε ∧ 0 < η ∧ 0 < C ∧
    ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
    ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
      rgTorusShapeNorm T ≤ H →
      (T.scale : ℝ) * infraredScale M.infrared.shell (S.J + 1) ≤ hi →
      (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
        (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν)) →
      let Z := M.bulk.referenceNormalization
      (∀ j < S.J, |Z (j + 1) / Z j - 1| ≤ ε) →
      ∀ (ω : Fin S.discarded → Fin 2),
      let D := M.infrared
      let q i := physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))
      let g i :=
        let L := linearDispersion D.shell (ω i) (q i)
        let R := localDispersion D.shell (ω i) (q i) - L
        (Z S.J : ℂ) * ((adaptedInfraredCutoff D (S.J + 1) (q i) : ℂ) / ((Z S.J : ℂ) * L + R))
      let active := Finset.univ.filter (fun i => g i ≠ 0)
      let e : Fin active.card ↪ Fin S.discarded :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe active)).symm.toEmbedding.trans
          ⟨Subtype.val, Subtype.val_injective⟩
      ∀ Y : Algebra (active.card + 2), IsNilpotent Y → ‖Y‖ < η →
      let terminal := finiteVolumeShellMoment
        (Matrix.diagonal fun i => g (e i) / (T.scale : ℂ))
        (lastModeGridRestriction (Fin.castAdd 2 : Fin active.card → Fin (active.card + 2)))
        (lastModeGridRestriction (Fin.natAdd active.card : Fin 2 → Fin (active.card + 2)))
        (IsNilpotent.exp Y)
      let z := grassmannScalarPart 2 terminal
      ‖z - 1‖ < 1 / 2 ∧ Complex.exp (Complex.log z) = z ∧ ‖Complex.log z‖ ≤ C * ‖Y‖ ∧
        z ≠ 0 ∧ ‖finiteVolumeConnectedInteraction (z⁻¹ • terminal)‖ ≤ C * ‖Y‖ := by
  obtain ⟨Bcard, _, hcard⟩ := lastMode_terminalSupport_card_le_of_matchedFamily F hH hhi
  obtain ⟨ε, B, hε, hB, hcov⟩ := lastMode_terminalCovariance_le_of_matchedFamily F hH
  let b := ⌈Bcard⌉₊
  obtain ⟨η, C, hη, hC, hlog⟩ := lastMode_terminalGaussian_log_of_boundedModes b B hB
  obtain ⟨ηconn, Cconn, hηconn, hCconn, hconn⟩ := lastMode_terminalSelectedConnected_le b B hB
  let P (m : ℕ) : Algebra (m + 2) →ₐ[ℂ] Algebra m :=
    ExteriorAlgebra.map (lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2)))
  let L (m : ℕ) := (P m).toLinearMap.toContinuousLinearMap
  let K := 1 + ∑ j ∈ Finset.range (b + 1), ‖L j‖
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨ε, min (η / K) ηconn, max (C * K) Cconn, hε,
    lt_min (div_pos hη hK) hηconn, (mul_pos hC hK).trans_le (le_max_left _ _), ?_⟩
  intro a β δ w Dk M hM T y S hshape hstop hnear Z hr ω D q g active e Y hn hY terminal z
  have hYvac := hY.trans_le (min_le_left _ _)
  have hYconn := hY.trans_le (min_le_right _ _)
  let M' := lastMode_delayNormalization M
  let S' := { S with J := S.J + 1 }
  have hr' (j : ℕ) (hj : j < S'.J) :
      |M'.bulk.referenceNormalization (j + 1) / M'.bulk.referenceNormalization j - 1| ≤ ε := by
    cases j with
    | zero => rw [lastMode_delayNormalization_ratio_zero M, abs_zero]; exact hε.le
    | succ j =>
      change |Z (j + 1) / Z j - 1| ≤ ε
      exact hr j (by change j + 1 < S.J + 1 at hj; omega)
  have hm : active.card ≤ b :=
    Nat.cast_le.mp ((hcard a M' hM S' hshape hstop ω).trans (Nat.le_ceil Bcard))
  let g' (i : Fin active.card) := g (e i) / (T.scale : ℂ)
  have hN : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hg (i : Fin active.card) : ‖g' i‖ ≤ B := by
    dsimp only [g']
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hN]
    exact hcov a M' hM S' hshape hnear hr' (e i) (ω (e i))
  have hL : ‖L active.card‖ ≤ K := by
    have hsum := Finset.single_le_sum (f := fun j => ‖L j‖) (fun i _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    dsimp only [K]
    linarith only [hsum]
  have hread : ‖P active.card Y‖ ≤ K * ‖Y‖ :=
    ((L active.card).le_opNorm Y).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hread' : ‖P active.card Y‖ < η :=
    hread.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hK).mp hYvac)
  have hz : z = gaussianCovarianceFunctional (Matrix.diagonal g')
      (NormedSpace.exp (P active.card Y)) := by
    dsimp only [z, terminal]
    rw [shellScalar_eq_gaussian]
    change gaussianCovarianceFunctional _ (P active.card (IsNilpotent.exp Y)) = _
    rw [IsNilpotent.map_exp hn, endpoint_exp_eq_nilpotent_exp _ (hn.map (P active.card))]
  obtain ⟨hclose, hexp, hbound⟩ := hlog active.card hm g' hg (P active.card Y) hread'
  have hExpY : NormedSpace.exp Y = IsNilpotent.exp Y := endpoint_exp_eq_nilpotent_exp _ hn
  obtain ⟨hne, hBconn⟩ := hconn active.card hm g' hg Y hYconn
  rw [hExpY] at hne hBconn
  refine ⟨by simpa only [hz] using hclose, by simpa only [hz] using hexp, ?_, hne, ?_⟩
  · rw [hz]
    calc
      _ ≤ C * ‖P active.card Y‖ := hbound
      _ ≤ (C * K) * ‖Y‖ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hread hC.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · exact hBconn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end TiltedIsing.Impl.Transfer
