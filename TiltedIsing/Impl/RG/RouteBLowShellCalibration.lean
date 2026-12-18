-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBLowShell

/-! # Calibration input for the low-shell estimate -/

public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51

/-- At a selected trace, the common runs read the two scalar outputs
against ordered source tests at the specified order (the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]).
The source rescaling, activity amplitude, and runs are independent of the
annular tests and observation scale. The admissibility prices and upper
activity threshold are those selected by the receiving Item 5 budget. -/
@[expose] def Packet9RouteBLowShellCalibration
    {ν : StationaryErgodicLozengeLaw} (B : CoefficientRgBulkSourceResponseData ν)
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (G : KernelChart) (Y P : Item5PrescribedExpansion G)
    (m : ℕ) (ε R : ℝ) (S : ℕ × ℕ → ℝ) (k₀ : ℕ+)
    (lam Q κWide bWide δ₀ c₁ cΓ ρ Cend Cz Cs δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ ≤ δ₀ ∧
    (∀ j, Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ 1 δ 0 j) ∧
    (∀ j, P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ 1 δ 0 j) ∧
    (∀ j, P.DifferenceBudget Y κWide bWide ρ c₁ cΓ 1 0 Q
      (fun t => Q * decay (1 / 32) ^ t) j) ∧
    ∀ (a : Fin m → EdgeSourceProfiles), Packet10UniformAnnularEdgeProfiles ε R S a →
      ∀ k : ℕ+, k₀ ≤ k →
      let A := packet9LatticeProfiles a k
      let Jp := fun i ω => packet9TransportedSourceR c (a i) k ω
      let X := fun j => packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j) A
      let F := fun (Z : Item5PrescribedExpansion G) j (e : Fin m → CoefficientRgEdge) =>
        (m.factorial : ℂ) * (((lam ^ m)⁻¹ : ℝ) : ℂ) *
          Z.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 * ∏ i, A i (e i)
      ∀ j, HasSum (F Y j) (X j) ∧ HasSum (F P j) (packet9PlaneShell D u Jp j)

/-- At the specific Item 5 prices chosen by the estimate, the calibrated
runs and the reference shell limits give the low-shell period bound. -/
theorem packet9LowShellPeriodBound_of_calibration
    {ν : StationaryErgodicLozengeLaw} {B : CoefficientRgBulkSourceResponseData ν}
    {D : AdaptedInfraredCutoffData} {u : ℝ} {c : Fin 3 → Bool → ℂ}
    (G : KernelChart) (hS : G.sampler = jetF54SamplingKernel D) (hD : G.shell = D.shell)
    {c₁ cΓ κ₀ ρ Cend Cz Cs : ℝ} (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hκ : 0 < κ₀) (hρ : 0 < ρ) (hEnd : 0 < Cend) (hz : 0 ≤ Cz) (hs : 0 < Cs) :
    ∃ κWide bWide δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (m : ℕ), 3 ≤ m → ∀ (ε R : ℝ) (S : ℕ × ℕ → ℝ) (lam Q : ℝ),
      0 < lam → 0 ≤ Q →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ {Y P : Item5PrescribedExpansion G} {δ : ℝ} {k₀ : ℕ+},
          Packet9RouteBLowShellCalibration B D u c G Y P m ε R S k₀
            lam Q κWide bWide δ₀ c₁ cΓ ρ Cend Cz Cs δ →
          ∀ (a : Fin m → EdgeSourceProfiles), Packet10UniformAnnularEdgeProfiles ε R S a →
          ∀ k : ℕ+, k₀ ≤ k →
          let K := ((k : ℕ) : ℝ)
          let A := packet9LatticeProfiles a k
          let Jp := fun i ω => packet9TransportedSourceR c (a i) k ω
          let X := fun j => packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j) A
          Packet9PlaneShellLimits D u Jp →
          ∀ J j : ℕ, j < J → ∀ η : ℝ, 0 < η → ∀ᶠ L in atTop,
            ‖X j - packet9ShellScalarAt D u Jp j L‖ ≤
              C * (K * infraredScale D.shell j) ^ (2 - (m : ℝ)) *
                (2 : ℝ) ^ (-(1/128 : ℝ) * j) + η := by
  obtain ⟨κWide, bWide, δ₀, hδ₀, hbound⟩ :=
    packet9LowShellPeriodBound_of_f54Runs_uniformPrices (B := B) (u := u) (c := c) G hS hD
      h₁ hΓ hκ hρ hEnd hz hs
  refine ⟨κWide, bWide, δ₀, hδ₀, ?_⟩
  intro m hm ε R S lam Q hlam hQ
  obtain ⟨C, hC, htest⟩ := hbound m hm ε R S lam Q hlam hQ
  refine ⟨C, hC, ?_⟩
  intro Y P δ k₀ hcal a ha k hk K A Jp X hlimits
  obtain ⟨hδ, hδle, hY, hP, hdiff, hread⟩ := hcal
  exact htest Y P δ hδ hδle hY hP hdiff a ha k (hread a ha k hk) hlimits

end TiltedIsing.Impl.RG.Weak51
end
