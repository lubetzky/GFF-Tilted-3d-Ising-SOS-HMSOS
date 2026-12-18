-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedWordCoord
public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialProfileMass
import TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing

/-! # Staged presentations of source-tested UV words -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Packet7R1
open TiltedIsing.Impl.Grassmann

/-- A restored UV word tested at its actual marked positions has a
stage-zero presentation with the signed tested field measure as kernel.
The Haar factor is paid by the first profile's integral. -/
theorem stagedInitialWord_presentation_of_profileBounds
    (w : Window) (H : ℝ) {f m : ℕ} (hf : 2 ≤ f) (he : Even f)
    (β : Fin f → Bool × Bool) (U : VM f (m+1)) [IsFiniteMeasure U.variation]
    (J : Fin (m+1) → ReferenceUVSquareTorus (stagedTorus w) → ℂ) (hJ : ∀ i, Measurable (J i))
    (C : Fin (m+1) → ℝ) (hC : ∀ i x, ‖J i x‖ ≤ C i) :
    let T := stagedTorus w
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let A : PreparedCoords w := fun S =>
      ∫ᵛ x, (basis _).coord S (stagedWedge w β (fun _ => []) (x ∘ Sum.inl)) *
        ∏ i, J i (referenceUV_toSquareTorus T (x (.inr i)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]
    ∃ t : StagedTerm w, t.f = f ∧ t.value = A ∧ t.mass H 0 ≤ ENNReal.ofReal (H^f) *
      ((∫⁻ x, ‖J 0 x‖ₑ) * (∏ i : Fin m, ENNReal.ofReal (C i.succ)) * U.variation Set.univ) := by
  classical
  intro T A
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let V := referenceUV_restoreCoefficient T U
  letI : IsFiniteMeasure V.variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T U)
  let D (x : Pos f (m+1)) := ∏ i, J i (referenceUV_toSquareTorus T (x (.inr i)))
  have hD : Measurable D := Finset.measurable_prod _ fun i _ =>
    (hJ i).comp ((referenceUV_toSquareTorus_measurable T).comp (measurable_pi_apply _))
  have hC₀ (i : Fin (m+1)) : 0 ≤ C i := (norm_nonneg (J i 0)).trans (hC i 0)
  have hNorm (x : Pos f (m+1)) : ‖D x‖ ≤ ∏ i, C i := by
    dsimp only [D]
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hC i _
  have hDi : V.Integrable D :=
    Integrable.of_bound hD.aestronglyMeasurable _ (Filter.Eventually.of_forall hNorm)
  let B := ContinuousLinearMap.mul ℝ ℂ
  let η := V.withDensity D B
  letI : IsFiniteMeasure η.variation := referenceUV_withComplexDensity_finiteVariation V D hDi
  let keep (x : Pos f (m+1)) : Pos f 0 := Sum.elim (x ∘ Sum.inl) Fin.elim0
  have hKeep : Measurable keep := Measurable.of_eval fun i => by
    cases i with
    | inl i => exact measurable_pi_apply (Sum.inl i : Fin f ⊕ Fin (m+1))
    | inr i => exact Fin.elim0 i
  let K := η.map keep
  let t : StagedTerm w :=
    { f := f
      two_le := hf
      even_f := he
      β := β
      dirs := fun _ => []
      kernel := K
      coeff := 1
      dirs_len := by simp
      finite_variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le }
  have hValue : t.value = A := by
    funext S
    let G (x : Pos f 0) := (basis _).coord S (stagedWedge w β (fun _ => []) (x ∘ Sum.inl))
    obtain ⟨hG, K₀, hK₀⟩ := stagedWedge_coord_measurable_bounded w β (fun _ => []) S
    have hGm : Measurable G := hG
    have hGn (x : Pos f 0) : ‖G x‖ ≤ K₀ := hK₀ _
    have hPair := referenceUV_pair_weightedPushforward V D hDi keep hKeep G hGm K₀ hGn
    simpa only [t, StagedTerm.value, List.map_nil, one_mul, G, K, η, B, keep,
      Function.comp_def, Sum.elim_inl, A, V, D, stagedWedge]
      using hPair
  have hK : K.variation Set.univ ≤
      (∫⁻ x, ‖J 0 x‖ₑ) * (∏ i : Fin m, ENNReal.ofReal (C i.succ)) * U.variation Set.univ := by
    have hMul (a b : ℂ) : ‖B a b‖₊ = ‖a‖₊ * ‖b‖₊ := by simp [B, nnnorm_mul]
    have hPrice := stagedInitialProfile_lintegral_le T U J hJ
      (fun i => ENNReal.ofReal (C i.succ)) (fun i x => by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hC _ _))
    calc
      _ ≤ (η.variation.map keep) Set.univ := VectorMeasure.variation_map_le _
      _ = ∫⁻ x, ‖D x‖ₑ ∂V.variation := by
        rw [Measure.map_apply hKeep MeasurableSet.univ, Set.preimage_univ]
        unfold η
        rw [VectorMeasure.variation_withDensity hDi hMul, VectorMeasure.variation_transpose_eq _ _ hMul,
          withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ ≤ _ := by
        simpa only [V, D, Fin.prod_univ_succ, ← ofReal_norm, norm_mul, norm_prod,
          ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
          using hPrice
  refine ⟨t, rfl, hValue, ?_⟩
  simpa only [StagedTerm.mass, t, enorm_one, one_mul, stagedScale, pow_zero,
    inv_one, Real.sqrt_one, mul_one, one_pow]
    using mul_le_mul' (le_refl (ENNReal.ofReal (H^f))) hK

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
