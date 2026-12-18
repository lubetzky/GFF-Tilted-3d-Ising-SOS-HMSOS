-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBCalibrationAnnularReferenceOnTrace
public import TiltedIsing.Impl.RG.RouteBCalibrationCommonDilation
public import TiltedIsing.Impl.RG.RouteBCalibrationSuccessorArity

/-! # The two calibration rows on one admitted member -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Packet3 FiniteWindow FiniteWindow.TwoRun FiniteWindow.TwoRun.PlaneContract
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Transfer

private theorem referenceHasSum_of_chart_eq
    {A A' : AdaptedInfraredCutoffData} (hA : A = A')
    (g : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders)
    (hfin : ∀ f n hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^r •
      V f n hf χ α r).variation Set.univ) ≠ ⊤)
    (hfin' : ∀ f n hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart A')).discriminant)^r •
      V f n hf χ α r).variation Set.univ) ≠ ⊤)
    {m : ℕ} (a : Fin m → EdgeSourceProfiles) (k : ℕ+) (ell : ℝ) (j : ℕ)
    (h : HasSum (testedContribution (packet9RouteBReferenceAllOrderRun A' 1 g c V hfin')
      (packet9LatticeProfiles a k) ell j)
      (packet9PlaneShell (physicalNativeShellChart A') g
        (fun l ω => packet9TransportedSourceR
          (packet9ChiralityTransport (physicalNativeShellChart A') c) (a l) k ω) j)) :
    HasSum (testedContribution (packet9RouteBReferenceAllOrderRun A 1 g c V hfin)
      (packet9LatticeProfiles a k) ell j)
      (packet9PlaneShell (physicalNativeShellChart A) g
        (fun l ω => packet9TransportedSourceR
          (packet9ChiralityTransport (physicalNativeShellChart A) c) (a l) k ω) j) := by
  subst A'
  exact h

/-- The common-price consumer receives the shell limits and calibration
from the same annular class. The order-total comparison uses the actual
prepared state selected by the compact reference read. -/
theorem packet9RouteB_periodAndRecurrence_of_admittedAnnularReference
    (ν : StationaryErgodicLozengeLaw) (B : CoefficientRgBulkSourceResponseData ν)
    (F : Family) (β x y d : ℝ) (hβ : β ∈ (F.D.slice β).betaRange)
    (hx : (x, y) ∈ F.K) (w : LiquidHoneycombWeights)
    (A : Packet8NativeTrajectoryAt hβ hx w d)
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (dPhysical : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hPhysical : RouteBPhysicalLogOrdersWithPredecessorsOn P dPhysical Z)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (hg : |g| < dPhysical)
    (hRead : Packet9RouteBCalibrationAnnularReferenceAt P hPhysical i g hg)
    (hA : movingNativeChart A.outer = movingNativeChart (P.O i.1 i.2))
    (V : RouteBReferenceOrders) (c : Fin 3 → Fin 2 → ℂ)
    (hPinned : V.PinnedViaUV (packet7C3SelectedChart P i))
    (hfinCompact : ∀ f n hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (packet7C3SelectedChart P i)).discriminant)^r •
      V f n hf χ α r).variation Set.univ) ≠ ⊤)
    (hfin : ∀ f n hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart (movingNativeChart A.outer))).discriminant)^r •
      V f n hf χ α r).variation Set.univ) ≠ ⊤)
    (kLattice : ℝ → ℕ+)
    (κ b δ₀ c₁ cΓ δ yScale pScale : ℝ)
    (hy : 0 < yScale) (hp : 0 < pScale) (hb₀ : 0 ≤ b) (hδ : 0 ≤ δ) (hδ₀ : δ ≤ δ₀)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ)
    (hY : ∀ ell : ℝ, 0 < ell → ell ≤ yScale → ∀ j,
      ((packet8NativeRunYPhysical A).withoutLocalMass.routeBAllOrderScale ell).Admissible
        κ b 1 1 1 1 c₁ cΓ 1 δ 0 j)
    (hP : ∀ ell : ℝ, 0 < ell → ell ≤ pScale → ∀ j,
      ((packet9RouteBReferenceAllOrderRun (movingNativeChart A.outer) 1 g c V hfin).routeBAllOrderScale
        ell).Admissible κ b 1 1 1 1 c₁ cΓ 1 δ 0 j)
    (hCompare : ∀ ell : ℝ, 0 < ell →
      ((routeBRestoreInitialOrdinaryQuartic (movingNativeChart A.outer) g
        (routeBOrientedTaylorRun (movingNativeChart A.outer) 1 g c V hfin)).routeBScale
          ell).Admissible κ b 1 1 1 1 c₁ cΓ 1 δ 0 0 →
      ((packet8NativeRunYPhysical A).withoutLocalMass.routeBScale ell).Admissible
        κ b 1 1 1 1 c₁ cΓ 1 δ 0 0 →
      ∃ Q, Packet8RouteBDifferenceAt
        ((routeBRestoreInitialOrdinaryQuartic (movingNativeChart A.outer) g
          (routeBOrientedTaylorRun (movingNativeChart A.outer) 1 g c V hfin)).routeBScale ell)
        ((packet8NativeRunYPhysical A).withoutLocalMass.routeBScale ell) c₁ cΓ 1 κ b Q)
    (hLattice : ∀ (m : ℕ), 3 ≤ m + 1 → ∀ (ε R : ℝ) (S : ℕ × ℕ → ℝ)
      (a : Fin (m+1) → EdgeSourceProfiles),
      Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k : ℕ+, kLattice R ≤ k →
      ∀ (ell : ℝ), 0 < ell → ∀ j : ℕ,
        HasSum (testedContribution (packet8NativeRunYPhysical A).withoutLocalMass
          (packet9LatticeProfiles a k) ell j)
          (packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j)
            (packet9LatticeProfiles a k)))
    (hOrderComparison : ∀ (m : ℕ) (hm : 3 ≤ m + 1) (j : ℕ),
      ∀ (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+),
        RouteBCalibrationOrderComparisonAt (packet7C3SelectedChart P i) g j
          (hPhysical i g hg j (m+1) (Nat.succ_pos m)).choose_spec.choose
          (hRead V hfinCompact c hPinned m hm).choose c a k 1)
    (hConsume : (∀ (m : ℕ), 3 ≤ m + 1 → ∀ ε R S,
        ∃ (k₀ : ℕ+) (lam Q activity : ℝ)
          (Y P : Item5PrescribedExpansion (physicalKernelChart (movingNativeChart A.outer) false)),
          0 < lam ∧ 0 ≤ Q ∧
          Packet9RouteBLowShellCalibration B A.native g (packet9ChiralityTransport A.native c)
            (physicalKernelChart (movingNativeChart A.outer) false) Y P (m + 1) ε R S k₀
            lam Q κ b δ₀ c₁ cΓ 1 1 1 1 activity ∧
          ∀ (a : Fin (m + 1) → EdgeSourceProfiles), Packet10UniformAnnularEdgeProfiles ε R S a →
            ∀ (k : ℕ+), k₀ ≤ k →
              Packet9PlaneShellLimits A.native g
                (fun i ω => packet9TransportedSourceR (packet9ChiralityTransport A.native c) (a i) k ω)) →
      Packet9RouteBLowShellBound B A.native g (packet9ChiralityTransport A.native c) ∧
        Packet9RouteBUniformSubwordRecurrence B A.native g (packet9ChiralityTransport A.native c)) :
    Packet9RouteBLowShellBound B A.native g (packet9ChiralityTransport A.native c) ∧
      Packet9RouteBUniformSubwordRecurrence B A.native g (packet9ChiralityTransport A.native c) := by
  apply hConsume
  intro m hOrder ε R S
  have hCompact := (hRead V hfinCompact c hPinned m hOrder).choose_spec.2 ε R S
  have hCompactRead := hCompact.choose_spec
  have hReference (a : Fin (m+1) → EdgeSourceProfiles)
      (ha : Packet10UniformAnnularEdgeProfiles ε R S a)
      (k : ℕ+) (hk : hCompact.choose ≤ k) :
      Packet9PlaneShellLimits A.native g
        (fun l ω => packet9TransportedSourceR (packet9ChiralityTransport A.native c) (a l) k ω) ∧
      ∀ (ell : ℝ), 0 < ell → ∀ j : ℕ,
        HasSum (testedContribution (packet9RouteBReferenceAllOrderRun (movingNativeChart A.outer)
          1 g c V hfin) (packet9LatticeProfiles a k) ell j)
          (packet9PlaneShell A.native g
            (fun l ω => packet9TransportedSourceR (packet9ChiralityTransport A.native c)
              (a l) k ω) j) := by
    have hShell (j : ℕ) := (hCompactRead a ha k hk j).2
      (hOrderComparison m hOrder j a k)
    have hLimits : Packet9PlaneShellLimits (packet7C3SelectedChart P i) g
        (fun l ω => packet9TransportedSourceR
          (packet9ChiralityTransport (packet7C3SelectedChart P i) c) (a l) k ω) :=
      fun j => (hShell j).1
    refine ⟨?_, ?_⟩
    · simpa only [Packet8NativeTrajectoryAt.native, hA, packet7C3SelectedChart] using hLimits
    · intro ell hell j
      exact referenceHasSum_of_chart_eq hA g c V hfin hfinCompact a k ell j
        ((hShell j).2 ell hell)
  obtain ⟨⟨ell, Q, Y, X, hell, hQ, hCal⟩, hLimits⟩ :=
    packet9RouteBLowShellCalibration_of_signedReads_and_shellLimits ν B F β x y d hβ hx w A
      1 g c V hfin m ε R S (kLattice R) hCompact.choose κ b δ₀ c₁ cΓ δ yScale pScale
      hy hp hb₀ hδ hδ₀ h₁ hΓ hY hP hCompare (hLattice m hOrder ε R S) hReference
  exact ⟨max (kLattice R) hCompact.choose, ell, Q, δ, Y, X, hell, hQ, hCal, hLimits⟩

end TiltedIsing.Impl.RG.Weak51
