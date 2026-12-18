-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBOrdinaryJoinedFixedRate
public import TiltedIsing.Impl.RG.RouteBReferenceCompactSamplingGeometry

/-! # The restored reference seed at the selected Item 5 prices -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

/-- On the compact member, the restored ordinary endpoint meets a linear
joined bound at the specified price as soon as the common UV family has
the corresponding zero-source variation bound. -/
theorem routeBSelected_restoredOrdinaryJoined_of_orderMass_and_fixedRate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) {lo hi η κ τ : ℝ} (hlo : 0 < lo)
    (hκ : 0 < κ) (hτ : 0 ≤ τ)
    (hcap : κ ≤ (@packet7C3PhaseFree_endpointMark_normAt_le_of_variation
      coefficientRgReferenceSampler).choose_spec.choose)
    (hlocal : κ * Real.sqrt (s.val / 2) ≤
      (@packet7C3PhaseFree_endpointMark_normAt_le_of_variation coefficientRgReferenceSampler).choose_spec.choose_spec.choose_spec.choose * Real.sqrt (s.val / 2) / 4)
    (hweight : Real.sqrt (max 1 (max 1 (4*support) / (s.val / 2))) * (κ * Real.sqrt (s.val / 2)) ≤ η)
    (hjoin : τ ≤ (@routeB_ordinaryTrim_joinedNormAt_le_variation coefficientRgReferenceSampler).choose_spec.choose * Real.sqrt (s.val / 2) / 4)
    (hrate : κ * Real.sqrt (s.val / 2) ≤ 2*τ)
    (heta : Real.sqrt (max 1 (8*support/s.val)) * τ ≤ η) :
    ∀ d : ℝ, 0 < d →
      ∃ a > 0, ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
        ∀ i : W.weights × DressedSourceParameter s.val b,
          let D := packet7C3SelectedChart P i
          let A := movingNativeChart (P.O i.1 i.2)
          let σ := infraredScale D.shell 0
          let width := packet7InitialRadius D / 2
          ∀ (_ : width ∈ Icc lo hi) (V : RouteBReferenceOrders) (bWide g : ℝ)
            (c : Fin 3 → Fin 2 → ℂ)
            (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) / (packet7C3Parameters D).discriminant)^r •
              V f m hf χ α r).variation univ) ≠ ⊤),
          let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A bWide g c V hfin)
          let u := (g : ℂ) / (packet7C3Parameters D).discriminant
          ‖nativeStepRatio D g 0‖ ≤ 1/2 →
          ‖(1 + nativeStepRatio D g 0)⁻¹‖ ≤ 2 →
          (∀ f hf α r, ∀ᵐ x ∂(V f 0 hf Fin.elim0 α r).variation, x (.inl ⟨0, by omega⟩) = 0) →
          ∀ Q : ℝ≥0∞, (∑' f : ℕ, ENNReal.ofReal (a^f) * ∑' r : ℕ, ENNReal.ofReal (‖u‖^r) *
            if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight η)
              (fun χ α => V f 0 hf χ α r) else 0) ≤ Q →
          wickJoinedNormAt X.ordinary κ d σ ≤
            ENNReal.ofReal (d^4 * ‖packet7C3Quartic D g 0‖) + M * Q := by
  classical
  let σ₀ := s.val / 2
  have hs₀ : 0 < σ₀ := half_pos s.property
  let T := max 1 (4*support)
  let L := max 1 (8*support/s.val)
  intro d hd
  obtain ⟨a₀, ha₀, M₀, hM₀, hAt⟩ :=
    routeB_sampledOrdinarySeed_joinedNorm_fixedRate_of_caps σ₀ T L η κ τ hs₀
      (le_max_left ..) (le_max_left ..) hκ hτ hcap hlocal hweight hjoin hrate heta d hd
  let a := a₀ * (Real.sqrt σ₀/lo)
  let M := M₀ * ENNReal.ofReal (hi^2)
  refine ⟨a, by positivity, M, ENNReal.mul_ne_top hM₀ ENNReal.ofReal_ne_top, ?_⟩
  intro i D A σ width hw V bWide g c hfin X u hz hInv hPin Q hQ
  have hσ : σ = σ₀ := packet7W4_selectedChart_infraredScale_zero P i
  obtain ⟨_, hMap⟩ := routeB_selectedChart_samplingGeometry_zero P i
  let ν (f : ℕ) (α : Fin f → Bool × Bool) := if hf : 2 ≤ f then
    (packet7C3SeedPhysicalFactor D f : ℂ) • routeBReferenceUVMeasure D g V f 0 hf Fin.elim0 α
      (hfin f 0 hf Fin.elim0 α) else 0
  have hνZero : ∀ α, ν 0 α = 0 := fun α => by simp [ν]
  have hνFin (f : ℕ) (α : Fin f → Bool × Bool) : IsFiniteMeasure (ν f α).variation := by
    by_cases hf : 2 ≤ f
    · haveI := (routeBReferenceUVMeasure_finite_and_pinned D g V f 0 hf Fin.elim0 α
        (hfin f 0 hf Fin.elim0 α) (hPin f hf α)).1
      simp only [ν, dif_pos hf, VectorMeasure.variation_smul]
      infer_instance
    · simp only [ν, dif_neg hf, VectorMeasure.variation_zero]
      infer_instance
  have hνPin (f : ℕ) (hf : 2 ≤ f) (α : Fin f → Bool × Bool) :
      ∀ᵐ x ∂(ν f α).variation, x (.inl ⟨0, by omega⟩) = 0 := by
    simp only [ν, dif_pos hf, VectorMeasure.variation_smul]
    exact Measure.ae_smul_measure ((routeBReferenceUVMeasure_finite_and_pinned D g V f 0 hf
      Fin.elim0 α (hfin f 0 hf Fin.elim0 α) (hPin f hf α)).2) _
  have hBud := routeBReference_ordinaryVariation_le_of_orderMass (η := η) D g V
    (fun f hf α => hfin f 0 hf Fin.elim0 α) ha₀.le hlo hw
  dsimp only at hBud
  change infraredScale D.shell 0 = σ₀ at hσ
  rw [hσ] at hBud
  have hOrd := hAt D hσ ((packet7W4_selectedChart_position_norm_le P i).trans (le_max_right ..)) hMap
    ν (1 + nativeStepRatio D g 0) (by rwa [add_sub_cancel_left]) hInv hνZero hνFin hνPin
  have hVariation := hBud.trans (mul_le_mul' le_rfl hQ)
  have hOrd' := hOrd.trans (mul_le_mul' le_rfl hVariation)
  have hRestore := routeBRestoredInitialOrdinaryQuartic_joinedNorm_le A g
    (routeBOrientedTaylorRun A bWide g c V hfin) κ d
  exact hRestore.trans (add_le_add le_rfl (by
    change wickJoinedNormAt (packet7C3SampledOrdinarySeed D ν (1 + nativeStepRatio D g 0))
      κ d σ ≤ M * Q
    change wickJoinedNormAt (packet7C3SampledOrdinarySeed D ν (1 + nativeStepRatio D g 0))
      κ d (infraredScale D.shell 0) ≤ M * Q
    rw [hσ, mul_assoc]
    exact hOrd'))

end TiltedIsing.Impl.RG.Packet3
