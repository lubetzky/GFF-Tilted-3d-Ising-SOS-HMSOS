-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBCalibrationPeriodAtPrices
public import TiltedIsing.Impl.RG.RouteBCalibrationRecurrenceAtPrices

/-! # Period and recurrence estimates at the same receiving prices -/

public section

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51

open Item5PrescribedExpansion

/-- The recurrence activity cap serves both consumers of the calibration.
For each annular class, both estimates use the shell limits of the same
reference run above the calibration's dilation floor. -/
theorem packet9RouteB_periodAndRecurrence_of_calibrationAtPrices_and_shellLimits
    {c₁ cΓ b δ₀ B₀ : ℝ}
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hδ₀ : 0 < δ₀) (hb : 1 ≤ b) (hB₀ : 1 ≤ B₀)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ δRec : ℝ, 0 < δRec ∧ δRec ≤ δ₀ ∧
    ∀ {ν : StationaryErgodicLozengeLaw} {B : CoefficientRgBulkSourceResponseData ν}
      (AD : AdaptedInfraredCutoffData) {u : ℝ} {c : Fin 3 → Bool → ℂ}
      {κ₀ rate τ CU : ℝ},
      0 < rate →
      rate ≤ physical_tendsto_centeredPrefix_of_admissible_and_commonPredecessors.choose →
      0 ≤ τ → rate + 12 * τ ≤ κ₀ →
      (rate + τ) * Real.sqrt (Real.sqrt 2) ≤ κ₀ →
      Item5FiniteUnitBound (physicalKernelChart AD false)
        κ₀ 1 1 1 1 c₁ cΓ 1 rate τ b (2 * b) δ₀ CU →
      (∀ m, ∃ E ET S ST : ℝ, 0 ≤ S ∧ 0 ≤ ST ∧
        Item5CommonPredecessorBounds (physicalKernelChart AD false)
          κ₀ 1 1 1 1 c₁ cΓ 1 rate τ b δ₀ B₀ m E ET S ST) →
      (∀ (m : ℕ), 3 ≤ m → ∀ ε R S,
        ∃ (k₀ : ℕ+) (lam Q δ : ℝ)
          (Y P : Item5PrescribedExpansion (physicalKernelChart AD false)),
          0 < lam ∧ 0 ≤ Q ∧
          Packet9RouteBLowShellCalibration B (physicalNativeShellChart AD) u c
            (physicalKernelChart AD false) Y P m ε R S k₀
            lam Q κ₀ (2 * b) δRec c₁ cΓ 1 1 1 1 δ ∧
          ∀ (a : Fin m → EdgeSourceProfiles), Packet10UniformAnnularEdgeProfiles ε R S a →
            ∀ (k : ℕ+), k₀ ≤ k →
              Packet9PlaneShellLimits (physicalNativeShellChart AD) u
                (fun i ω => packet9TransportedSourceR c (a i) k ω)) →
      Packet9RouteBLowShellBound B (physicalNativeShellChart AD) u c ∧
      Packet9RouteBUniformSubwordRecurrence B (physicalNativeShellChart AD) u c := by
  obtain ⟨δRec, hδRec, hδε, hRecurrence⟩ :=
    packet9RouteBUniformSubwordRecurrence_of_calibrationAtPrices_and_shellLimits
      (b := b) h₁ hΓ hδ₀ hB₀
  refine ⟨δRec, hδRec, hδε, ?_⟩
  intro ν B AD u c κ₀ rate τ CU hrate hrateMax hτ hspace hGram hUnit hPred hCal
  have hLimits (m : ℕ) (hm : 3 ≤ m) (ε R : ℝ) (S : ℕ × ℕ → ℝ) :
      ∃ k₀ : ℕ+, ∀ (a : Fin m → EdgeSourceProfiles),
        Packet10UniformAnnularEdgeProfiles ε R S a → ∀ (k : ℕ+), k₀ ≤ k →
          Packet9PlaneShellLimits (physicalNativeShellChart AD) u
            (fun i ω => packet9TransportedSourceR c (a i) k ω) := by
    obtain ⟨k₀, lam, Q, δ, Y, P, _, _, _, hShell⟩ := hCal m hm ε R S
    exact ⟨k₀, hShell⟩
  constructor
  · apply packet9RouteBLowShellBound_of_calibrationAtPrices_and_shellLimits AD hLimits
      h₁ hΓ hrate hrateMax hτ hspace hGram hb hB₀ hdegree hUnit hPred
    intro m hm ε R S
    obtain ⟨k₀, lam, Q, δ, Y, P, hlam, hQ, hcal, _⟩ := hCal m hm ε R S
    obtain ⟨hδ, hδle, hY, hP, hdiff, hread⟩ := hcal
    exact ⟨k₀, lam, Q, δ, Y, P, hlam, hQ, hδ, hδle.trans hδε, hY, hP, hdiff, hread⟩
  · apply hRecurrence AD hLimits hrate hrateMax hτ hspace hGram hb hdegree hUnit hPred
    intro m hm ε R S
    obtain ⟨k₀, lam, Q, δ, Y, P, hlam, hQ, hcal, _⟩ := hCal m hm ε R S
    exact ⟨k₀, lam, Q, δ, Y, P, hlam, hQ, hcal⟩

end TiltedIsing.Impl.RG.Weak51
