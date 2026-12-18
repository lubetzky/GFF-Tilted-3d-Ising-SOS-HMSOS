-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardSpatialDecay
public import TiltedIsing.Impl.Reference.NativeSuccessorMixedOrder
import TiltedIsing.Impl.Reference.LabelledRetainedRead
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann GMT20Parameters Packet7R1 TwoBlock

/-- Read a coefficient at its supplied absolute positions. Its root has
already been fixed, so this word has no common Haar translation. -/
noncomputable def rootedJetWord (D : AdaptedInfraredCutoffData) (L : ℝ)
    {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure (Slots f m) ℂ) : Field D L :=
  let c := packet7InitialRadius D
  let s := c/2
  let amp : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  ∑ u, (∫ᵛ y, nativeOrdinaryLabelledRetainedRead c L (s*L) amp ((basis _).coord u)
      β (fun i => (dirs i).map (![(1,0), (0,1)] : Fin 2 → ℝ × ℝ)) (y ∘ Sum.inl)
      ∂[ContinuousLinearMap.mul ℝ ℂ; U]) • basis _ u

/-- The point-word seed is precisely the undifferentiated unit atom of
the rooted coefficient readout. -/
theorem pointWord_rootedJetWord (D : AdaptedInfraredCutoffData) (L : ℝ)
    {f m : ℕ} (β : Fin f → Bool × Bool) (y : Slots f m) :
    rootedJetWord D L β (fun _ => []) (VectorMeasure.dirac y (1 : ℂ)) = pointWord D L β y := by
  simp only [rootedJetWord, VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply', mul_one,
    nativeOrdinaryLabelledRetainedRead, List.map_nil, nativeOrdinaryOccurrenceJet_nil,
    Function.comp_apply, Module.Basis.coord_apply]
  exact (basis _).sum_repr (pointWord D L β y)

/-- The infrared fermion activity determines an ultraviolet reserve that
also meets the smallness condition of the uniform top mass estimate. -/
theorem exists_ward_field_reserve (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ Real.sqrt 1000 * ε ≤ 1/64 ∧ ρ ≤ ε⁻¹ := by
  have hs : 0 < Real.sqrt 1000 := by positivity
  let ε := min ρ⁻¹ ((1/64) / Real.sqrt 1000)
  have hε : 0 < ε := lt_min (inv_pos.mpr hρ) (div_pos (by norm_num) hs)
  refine ⟨ε, hε, ?_, (le_inv_comm₀ hρ hε).mpr (min_le_left _ _)⟩
  calc
    _ ≤ Real.sqrt 1000 * ((1/64) / Real.sqrt 1000) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hs.le
    _ = _ := by field_simp

/-- At scale zero the field activity of the rooted seed, including its
Steiner cost, fits the degree reserve in the point-shell input. -/
theorem rootedPointWord_initial_mass (T κ ρ ε : ℝ) [Fact (0 < T)]
    (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε⁻¹) {f m : ℕ} (hf : 0 < f) (y : Slots f m) :
    ENNReal.ofReal (ρ^f) *
      (∫⁻ x, referenceUV_torusSteinerWeight T κ x
        ∂(VectorMeasure.dirac y (1 : ℂ)).variation) ≤
      ENNReal.ofReal (ε⁻¹^f) * referenceUV_torusSteinerWeight T κ y := by
  letI : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, hf⟩⟩
  rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac' _
    (referenceUV_torusSteinerWeight_measurable T κ)]
  simp only [enorm_one, one_smul]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hρ hρε f)) le_rfl

/-- Restoring the ordinary input measure supplies its common Haar
translation and gives the existing ordinary paired word. -/
theorem rootedJetWord_restoreCoefficient (D : AdaptedInfraredCutoffData) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure (Slots f m) ℂ) :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let amp : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    rootedJetWord D L β dirs (referenceUV_restoreCoefficient T U) =
      nativeSuccessorPairedJetWord c L T amp β dirs U := by
  rfl

/-- The rooted inputs pair with a signed shell cumulant before or after
integration. Individual input measures may already contain Haar
restoration, so the same identity allows both fixed and free roots. -/
theorem rootedJetWord_cumulant_eq_integral
    {b : ℕ} {f m : Fin b → ℕ} (D : AdaptedInfraredCutoffData) (L : ℝ)
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure (Slots (f i) (m i)) ℂ) [∀ i, IsFiniteMeasure (U i).variation]
    (C : Matrix (Fin (irDim (packet7InitialRadius D) L))
      (Fin (irDim (packet7InitialRadius D) L)) ℂ)
    (read : Field D L →ₗ[ℂ] ℂ) :
    let c := packet7InitialRadius D
    let s := c/2
    let amp : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let X (y : ∀ i, Slots (f i) (m i)) (i : Fin b) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
        nativeOrdinaryOccurrenceJet c L (s*L) amp (β i l)
          ((dirs i l).map ![(1,0),(0,1)]) (y i (.inl l)))
    read (phiEmbed (gaussianCovarianceJointCumulant C (fun i =>
      splitAlg (substitute (rootedJetWord D L (β i) (dirs i) (U i)))))) =
      ∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (X y i)))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct U] := by
  classical
  intro c s amp X
  let F : MultilinearMap ℂ (fun _ : Fin b => Field D L) ℂ := centeredCumulantTest C read
  let v (i : Fin b) (y : Slots (f i) (m i)) :=
    ExteriorAlgebra.ιMulti ℂ (f i) (fun l => nativeOrdinaryOccurrenceJet c L (s*L) amp (β i l)
      ((dirs i l).map ![(1,0),(0,1)]) (y (.inl l)))
  have hI (i : Fin b) (u : Finset (Fin (4*irDim c L))) :
      (U i).Integrable (fun y => (basis _).coord u (v i y)) := by
    obtain ⟨hm, B, hB⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L (s*L) amp
      ((basis _).coord u) (β i) (fun l => (dirs i l).map ![(1,0),(0,1)])
    exact Integrable.of_bound (hm.comp
      (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin (f i) ⊕ Fin (m i)))).aestronglyMeasurable
      B (Filter.Eventually.of_forall fun y => hB (y ∘ Sum.inl))
  have h := referenceUV_coefficientProduct_pair_multilinear U (basis _) F v hI
  change (∫ᵛ y, F (X y) ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct U]) =
    F (fun i => rootedJetWord D L (β i) (dirs i) (U i)) at h
  simpa only [F, centeredCumulantTest_apply] using h.symm

end TiltedIsing.Impl.RG.Weak51.WardMerger
