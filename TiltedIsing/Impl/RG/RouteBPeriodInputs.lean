-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBTestedMajorant
public import TiltedIsing.Impl.RG.RouteBLowShellCalibration

/-! # Independent period estimates required by the Route B majorant -/

public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

/-- Separate physical UV estimate in the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]. -/
@[expose] def Packet9RouteBLatticeUVBound {ν : StationaryErgodicLozengeLaw}
    (B : CoefficientRgBulkSourceResponseData ν) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ ε R S, ∃ (k₀ : ℕ+) (C : ℝ), 0 ≤ C ∧
    ∀ a : Fin n → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
    ∀ k : ℕ+, k₀ ≤ k →
      ‖packet9TaylorPairing (fun e => (B.sourceFunctional e).ultraviolet)
        (packet9LatticeProfiles a k)‖ ≤ C * (((k : ℕ) : ℝ)) ^ (2 - (n : ℝ))

/-- Separate reference UV estimate in the proof of Proposition 5.56 [`prop:smooth-source-cumulants`] for the mixed derivative
of the cutoff-limit scalar at each large period. -/
@[expose] def Packet9RouteBReferenceUVBound (D : AdaptedInfraredCutoffData)
    (u : ℝ) (c : Fin 3 → Bool → ℂ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ ε R S, ∃ (k₀ : ℕ+) (C : ℝ), 0 ≤ C ∧
    ∀ a : Fin n → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
    ∀ k : ℕ+, k₀ ≤ k →
    let Jp := fun i ω => packet9TransportedSourceR c (a i) k ω
    ∀ η : ℝ, 0 < η → ∀ᶠ L in atTop,
      ‖packet9UVScalarAt D u Jp L‖ ≤ C * (((k : ℕ) : ℝ)) ^ (2 - (n : ℝ)) + η

/-- The difference estimate below the observation shell in the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]. -/
@[expose] def Packet9RouteBLowShellBound {ν : StationaryErgodicLozengeLaw}
    (B : CoefficientRgBulkSourceResponseData ν) (D : AdaptedInfraredCutoffData)
    (u : ℝ) (c : Fin 3 → Bool → ℂ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ ε R S, ∃ (k₀ : ℕ+) (C : ℝ), 0 ≤ C ∧
    ∀ a : Fin n → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
    ∀ k : ℕ+, k₀ ≤ k →
    let K := ((k : ℕ) : ℝ)
    let A := packet9LatticeProfiles a k
    let Jp := fun i ω => packet9TransportedSourceR c (a i) k ω
    let X j := packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j) A
    ∀ J : ℕ, 1 ≤ K * infraredScale D.shell J → K * infraredScale D.shell J < 2 →
      ∀ j < J, ∀ η : ℝ, 0 < η → ∀ᶠ L in atTop,
        ‖X j - packet9ShellScalarAt D u Jp j L‖ ≤
          C * (K * infraredScale D.shell j) ^ (2 - (n : ℝ)) *
            (2 : ℝ) ^ (-(1/128 : ℝ) * j) + η

/-- The recurrence producer on a fixed selected response and matched reference.
Its spatial and degree reserves precede the tests, dilation and observation shell. -/
@[expose] def Packet9RouteBUniformSubwordRecurrence
    {ν : StationaryErgodicLozengeLaw} (B : CoefficientRgBulkSourceResponseData ν)
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ) : Prop :=
  ∀ m : ℕ, 3 ≤ m + 1 → ∀ ε R S,
  ∃ (k₀ : ℕ+) (C b θ α : ℝ) (κ τ cap : ℕ → ℝ),
    0 ≤ C ∧ 0 ≤ α ∧ α < decay (1 / 4) ∧ (∀ q, 0 ≤ cap q) ∧
    ∀ a : Fin (m + 1) → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
    ∀ k : ℕ+, k₀ ≤ k →
    let K := ((k : ℕ) : ℝ)
    let A := packet9LatticeProfiles a k
    let Jp := fun i chirality => packet9TransportedSourceR c (a i) k chirality
    let X := fun j => packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j) A
    ∀ J : ℕ, 1 ≤ K * infraredScale D.shell J → K * infraredScale D.shell J < 2 →
    ∃ run : Packet9RouteBTailReadout D u A Jp X,
      Packet9RouteBSubwordRecurrence run.physical run.reference A J b θ α run.lam C κ τ cap

/-- Choose a common test threshold and constant for the three independent
period estimates, in the exact form consumed by the tested majorant. -/
theorem packet9RouteB_periodInputs_of_bounds
    {ν : StationaryErgodicLozengeLaw} {B : CoefficientRgBulkSourceResponseData ν}
    {D : AdaptedInfraredCutoffData} {u : ℝ} {c : Fin 3 → Bool → ℂ}
    (hLatticeUV : Packet9RouteBLatticeUVBound B)
    (hReferenceUV : Packet9RouteBReferenceUVBound D u c)
    (hLowShell : Packet9RouteBLowShellBound B D u c) :
    ∀ n : ℕ, 3 ≤ n → ∀ ε R S, ∃ (k₀ : ℕ+) (C : ℝ), 0 ≤ C ∧
      ∀ a : Fin n → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
      ∀ k : ℕ+, k₀ ≤ k →
      let K := ((k : ℕ) : ℝ)
      let A := packet9LatticeProfiles a k
      let Jp := fun i ω => packet9TransportedSourceR c (a i) k ω
      let E := fun j L => packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j) A -
        packet9ShellScalarAt D u Jp j L
      ∀ J : ℕ, 1 ≤ K * infraredScale D.shell J → K * infraredScale D.shell J < 2 →
        ‖packet9TaylorPairing (fun e => (B.sourceFunctional e).ultraviolet) A‖ ≤ C * K ^ (2 - (n : ℝ)) ∧
        (∀ η : ℝ, 0 < η → ∀ᶠ L in atTop, ‖packet9UVScalarAt D u Jp L‖ ≤ C * K ^ (2 - (n : ℝ)) + η) ∧
        (∀ j < J, ∀ η : ℝ, 0 < η → ∀ᶠ L in atTop, ‖E j L‖ ≤
          C * (K * infraredScale D.shell j) ^ (2 - (n : ℝ)) *
            (2 : ℝ) ^ (-(1/128 : ℝ) * j) + η) := by
  intro n hn ε R S
  obtain ⟨kL, CL, hCL, hL⟩ := hLatticeUV n hn ε R S
  obtain ⟨kR, CR, _, hR⟩ := hReferenceUV n hn ε R S
  obtain ⟨kS, CS, _, hS⟩ := hLowShell n hn ε R S
  let C := max CL (max CR CS)
  have hLC : CL ≤ C := le_max_left _ _
  have hRC : CR ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hSC : CS ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨max kL (max kR kS), C, hCL.trans hLC, ?_⟩
  intro a ha k hk K A Jp E J hJ hJ'
  obtain ⟨hkL, hk'⟩ := max_le_iff.mp hk
  obtain ⟨hkR, hkS⟩ := max_le_iff.mp hk'
  have hK : 0 ≤ K := Nat.cast_nonneg _
  refine ⟨(hL a ha k hkL).trans (mul_le_mul_of_nonneg_right hLC (Real.rpow_nonneg hK _)), ?_, ?_⟩
  · intro η hη
    filter_upwards [hR a ha k hkR η hη] with L hL
    exact hL.trans (add_le_add (mul_le_mul_of_nonneg_right hRC (Real.rpow_nonneg hK _)) le_rfl)
  · intro j hj η hη
    filter_upwards [hS a ha k hkS J hJ hJ' j hj η hη] with L hL
    have hs : 0 ≤ K * infraredScale D.shell j :=
      mul_nonneg hK (div_nonneg D.shell.dStar.property.le (by positivity))
    exact hL.trans (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hSC (Real.rpow_nonneg hs _)) (by positivity)) le_rfl)

/-- The reference telescope supplies the period limit for the calibrated
low-shell readout. Calibrate at the receiving prices, which are fixed
before the source order, and choose the common profile threshold. -/
theorem packet9RouteBLowShellBound_of_calibration_and_referenceTelescope
    {ν : StationaryErgodicLozengeLaw} {B : CoefficientRgBulkSourceResponseData ν}
    {D : AdaptedInfraredCutoffData} {u : ℝ} {c : Fin 3 → Bool → ℂ}
    {W : GMT20WardTorusParameters} {χ : ReferenceLatticeProfile}
    {T : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {hT : ∀ i, (T i).det ≠ 0} {g : ℂ}
    (hRef : Packet9ReferenceTestedTelescope D u W χ T hT c g)
    (G : KernelChart) (hS : G.sampler = jetF54SamplingKernel D) (hD : G.shell = D.shell)
    {c₁ cΓ κ₀ ρ Cend Cz Cs : ℝ} (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hκ : 0 < κ₀) (hρ : 0 < ρ) (hEnd : 0 < Cend) (hz : 0 ≤ Cz) (hs : 0 < Cs) :
    ∃ κWide bWide δ₀ : ℝ, 0 < δ₀ ∧
      ((∀ m : ℕ, 3 ≤ m → ∀ ε R S,
        ∃ (k₀ : ℕ+) (lam Q δ : ℝ) (Y P : Item5PrescribedExpansion G),
          0 < lam ∧ 0 ≤ Q ∧
          Packet9RouteBLowShellCalibration B D u c G Y P m ε R S k₀
            lam Q κWide bWide δ₀ c₁ cΓ ρ Cend Cz Cs δ) →
        Packet9RouteBLowShellBound B D u c) := by
  obtain ⟨κWide, bWide, δ₀, hδ₀, H⟩ :=
    packet9LowShellPeriodBound_of_calibration (B := B) (u := u) (c := c)
      G hS hD h₁ hΓ hκ hρ hEnd hz hs
  refine ⟨κWide, bWide, δ₀, hδ₀, ?_⟩
  intro hCal m hm ε R S
  obtain ⟨k₀, lam, Q, δ, Y, P, hlam, hQ, hcal⟩ := hCal m hm ε R S
  obtain ⟨k₁, href⟩ := hRef m hm ε R S
  obtain ⟨C, hC, hbound⟩ := H m hm ε R S lam Q hlam hQ
  refine ⟨max k₀ k₁, C, hC, ?_⟩
  intro a ha k hk K A Jp X J _ _ j hj
  obtain ⟨hk₀, hk₁⟩ := max_le_iff.mp hk
  exact hbound hcal a ha k hk₀ (href a ha k hk₁).2.2.2.2.1 J j hj

end TiltedIsing.Impl.RG.Weak51
end
