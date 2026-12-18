-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPreselectionEndpointRate

public section
open MeasureTheory Set
open scoped ENNReal
namespace TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

/-- On the compact member, the restored ordinary endpoint meets a linear
joined bound at the specified price as soon as the common UV family has
the corresponding zero-source variation bound. -/
theorem routeBSelected_restoredOrdinaryJoined_of_preselectionRate
    {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
    (sp q iPrice gPrice : P188.Pos) (P : VacuumPacketOneMember W sp.val s b) {lo hi η : ℝ} (hlo : 0 < lo)
    (hs1 : s.val / 2 ≤ 1) (hη : 0 < η)
    (hηrate : 24 * (packet8RouteBEndpointRate sp).val ≤
      η / Real.sqrt (max 1 (4*sp.val))) :
    ∀ κ : ℝ, κ ≤ (packet8RouteBItem5PricesAt sp (packet8RouteBEndpointRate sp) q iPrice gPrice).2.2.val →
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
  intro κ hκ d hd
  obtain ⟨a, ha, M, hM, hBound⟩ :=
    routeBSelected_restoredOrdinaryJoined_of_canonicalRate P hlo sp.property hs1 hη hηrate d hd
  refine ⟨a, ha, M, hM, ?_⟩
  intro i D A σ width hw V bWide g c hfin X u hz hi hp Q hQ
  exact (packet8RouteB_ordinaryEndpoint_le_at_preselectionRate sp q iPrice gPrice
    X.ordinary κ d σ (by change 0 ≤ infraredScale (packet7C3SelectedChart P i).shell 0; rw [packet7W4_selectedChart_infraredScale_zero P i]; exact (half_pos s.property).le) hκ).trans
      (hBound i hw V bWide g c hfin hz hi hp Q hQ)

end TiltedIsing.Impl.RG.Packet3
