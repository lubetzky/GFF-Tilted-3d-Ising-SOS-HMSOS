-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBCalibrationCommonScale
public import TiltedIsing.Impl.RG.ReferenceTerminalTail

/-! # A common dilation floor for the two calibration reads -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Dimers Packet3 TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Transfer

/-- Calibrate the admitted runs at a common dilation floor, retaining the
reference shell limits at that floor for the period and recurrence estimates. -/
theorem packet9RouteBLowShellCalibration_of_signedReads_and_shellLimits
    (ν : StationaryErgodicLozengeLaw) (B : CoefficientRgBulkSourceResponseData ν)
    (F : Family) (β x y d : ℝ) (hβ : β ∈ (F.D.slice β).betaRange)
    (hx : (x, y) ∈ F.K) (w : LiquidHoneycombWeights)
    (T : Packet8NativeTrajectoryAt hβ hx w d)
    (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders)
    (hfin : ∀ f n hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart (movingNativeChart T.outer))).discriminant)^r •
      V f n hf χ α r).variation Set.univ) ≠ ⊤)
    (m : ℕ) (ε R : ℝ) (S : ℕ × ℕ → ℝ) (kLattice kReference : ℕ+)
    (κ b δ₀ c₁ cΓ δ yScale pScale : ℝ)
    (hy : 0 < yScale) (hp : 0 < pScale) (hb₀ : 0 ≤ b) (hδ : 0 ≤ δ) (hδ₀ : δ ≤ δ₀)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ)
    (hY : ∀ ell : ℝ, 0 < ell → ell ≤ yScale → ∀ j,
      ((packet8NativeRunYPhysical T).withoutLocalMass.routeBAllOrderScale ell).Admissible
        κ b 1 1 1 1 c₁ cΓ 1 δ 0 j)
    (hP : ∀ ell : ℝ, 0 < ell → ell ≤ pScale → ∀ j,
      ((packet9RouteBReferenceAllOrderRun (movingNativeChart T.outer) band g c V hfin).routeBAllOrderScale
        ell).Admissible κ b 1 1 1 1 c₁ cΓ 1 δ 0 j)
    (hCompare : ∀ ell : ℝ, 0 < ell →
      ((routeBRestoreInitialOrdinaryQuartic (movingNativeChart T.outer) g
        (routeBOrientedTaylorRun (movingNativeChart T.outer) band g c V hfin)).routeBScale
          ell).Admissible κ b 1 1 1 1 c₁ cΓ 1 δ 0 0 →
      ((packet8NativeRunYPhysical T).withoutLocalMass.routeBScale ell).Admissible
        κ b 1 1 1 1 c₁ cΓ 1 δ 0 0 →
      ∃ Q, Packet8RouteBDifferenceAt
        ((routeBRestoreInitialOrdinaryQuartic (movingNativeChart T.outer) g
          (routeBOrientedTaylorRun (movingNativeChart T.outer) band g c V hfin)).routeBScale ell)
        ((packet8NativeRunYPhysical T).withoutLocalMass.routeBScale ell) c₁ cΓ 1 κ b Q)
    (hLattice : ∀ (a : Fin (m+1) → EdgeSourceProfiles),
      Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k : ℕ+, kLattice ≤ k →
      ∀ (ell : ℝ), 0 < ell → ∀ j : ℕ,
        HasSum (testedContribution (packet8NativeRunYPhysical T).withoutLocalMass
          (packet9LatticeProfiles a k) ell j)
          (packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j)
            (packet9LatticeProfiles a k)))
    (hReference : ∀ (a : Fin (m+1) → EdgeSourceProfiles),
      Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k : ℕ+, kReference ≤ k →
      Packet9PlaneShellLimits (physicalNativeShellChart (movingNativeChart T.outer)) g
        (fun i ω => packet9TransportedSourceR
          (packet9ChiralityTransport (physicalNativeShellChart (movingNativeChart T.outer)) c)
          (a i) k ω) ∧
      ∀ (ell : ℝ), 0 < ell → ∀ j : ℕ,
        HasSum (testedContribution
          (packet9RouteBReferenceAllOrderRun (movingNativeChart T.outer) band g c V hfin)
          (packet9LatticeProfiles a k) ell j)
          (packet9PlaneShell (physicalNativeShellChart (movingNativeChart T.outer)) g
            (fun i ω => packet9TransportedSourceR
              (packet9ChiralityTransport (physicalNativeShellChart (movingNativeChart T.outer)) c)
              (a i) k ω) j)) :
    (∃ (ell Q : ℝ)
      (Y P : Item5PrescribedExpansion (physicalKernelChart (movingNativeChart T.outer) false)),
      0 < ell ∧ 0 ≤ Q ∧
      Packet9RouteBLowShellCalibration B (physicalNativeShellChart (movingNativeChart T.outer))
        g (packet9ChiralityTransport (physicalNativeShellChart (movingNativeChart T.outer)) c)
        (physicalKernelChart (movingNativeChart T.outer) false) Y P
        (m+1) ε R S (max kLattice kReference) ell Q κ b δ₀ c₁ cΓ 1 1 1 1 δ) ∧
    ∀ (a : Fin (m+1) → EdgeSourceProfiles),
      Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k : ℕ+, max kLattice kReference ≤ k →
      Packet9PlaneShellLimits (physicalNativeShellChart (movingNativeChart T.outer)) g
        (fun i ω => packet9TransportedSourceR
          (packet9ChiralityTransport (physicalNativeShellChart (movingNativeChart T.outer)) c)
          (a i) k ω) := by
  refine ⟨?_, fun a ha k hk => (hReference a ha k ((le_max_right kLattice kReference).trans hk)).1⟩
  apply packet9RouteBLowShellCalibration_of_commonSourceScale_atActivity
    B T band g c V hfin m ε R S (max kLattice kReference)
    hy hp hb₀ hδ hδ₀ zero_le_one h₁ hΓ hY hP hCompare
  intro a ha k hk ell hell j
  obtain ⟨hkLattice, hkReference⟩ := max_le_iff.mp hk
  exact ⟨hLattice a ha k hkLattice ell hell j, (hReference a ha k hkReference).2 ell hell j⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
