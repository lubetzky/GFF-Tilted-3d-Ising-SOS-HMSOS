-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBCalibrationBothAtPrices

/-! # Period and recurrence estimates from successor-arity calibrations -/

public section

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51

open Item5PrescribedExpansion

/-- The pair of calibration consumers accepts the arity convention of the
signed reads. Both estimates use the same recurrence activity threshold,
chosen before the reference chart and every annular class. -/
theorem packet9RouteB_periodAndRecurrence_of_successorCalibrationAtPrices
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
      (∀ (m : ℕ), 3 ≤ m + 1 → ∀ ε R S,
        ∃ (k₀ : ℕ+) (lam Q δ : ℝ)
          (Y P : Item5PrescribedExpansion (physicalKernelChart AD false)),
          0 < lam ∧ 0 ≤ Q ∧
          Packet9RouteBLowShellCalibration B (physicalNativeShellChart AD) u c
            (physicalKernelChart AD false) Y P (m + 1) ε R S k₀
            lam Q κ₀ (2 * b) δRec c₁ cΓ 1 1 1 1 δ ∧
          ∀ (a : Fin (m + 1) → EdgeSourceProfiles), Packet10UniformAnnularEdgeProfiles ε R S a →
            ∀ (k : ℕ+), k₀ ≤ k →
              Packet9PlaneShellLimits (physicalNativeShellChart AD) u
                (fun i ω => packet9TransportedSourceR c (a i) k ω)) →
      Packet9RouteBLowShellBound B (physicalNativeShellChart AD) u c ∧
      Packet9RouteBUniformSubwordRecurrence B (physicalNativeShellChart AD) u c := by
  obtain ⟨δRec, hδRec, hδle, hBoth⟩ :=
    packet9RouteB_periodAndRecurrence_of_calibrationAtPrices_and_shellLimits
      h₁ hΓ hδ₀ hb hB₀ hdegree
  refine ⟨δRec, hδRec, hδle, ?_⟩
  intro ν B AD u c κ₀ rate τ CU hRate hRateMax hτ hSpace hGram hUnit hPred hCal
  apply hBoth AD hRate hRateMax hτ hSpace hGram hUnit hPred
  intro m hm ε R S
  cases m with
  | zero => exact (by omega : False).elim
  | succ m => exact hCal m hm ε R S

end TiltedIsing.Impl.RG.Weak51
