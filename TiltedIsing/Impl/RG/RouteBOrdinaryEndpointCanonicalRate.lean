-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBOrdinaryCanonicalGuards

public section
open MeasureTheory Set
open scoped ENNReal
namespace TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

/-- On the compact member, the restored ordinary endpoint meets a linear
joined bound at the specified price as soon as the common UV family has
the corresponding zero-source variation bound. -/
theorem routeBSelected_restoredOrdinaryJoined_of_canonicalRate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) {lo hi η : ℝ} (hlo : 0 < lo)
    (hsupport : 0 < support) (hs1 : s.val / 2 ≤ 1) (hη : 0 < η)
    (hηrate : 24 * (packet8RouteBEndpointRate ⟨support, hsupport⟩).val ≤
      η / Real.sqrt (max 1 (4*support))) :
    let κ := (packet8RouteBEndpointRate ⟨support, hsupport⟩).val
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
  intro κ
  let τ := 6 * κ * Real.sqrt (s.val / 2)
  obtain ⟨hc, hl, hw, hj, hr, he⟩ :=
    packet8RouteBEndpointRate_ordinaryGuards ⟨support, hsupport⟩ s.val η
      s.property hs1 hη hηrate
  have hκ : 0 < κ := (packet8RouteBEndpointRate ⟨support, hsupport⟩).property
  have hτ : 0 ≤ τ := by positivity
  exact routeBSelected_restoredOrdinaryJoined_of_orderMass_and_fixedRate P hlo hκ hτ hc hl hw hj hr he

end TiltedIsing.Impl.RG.Packet3
