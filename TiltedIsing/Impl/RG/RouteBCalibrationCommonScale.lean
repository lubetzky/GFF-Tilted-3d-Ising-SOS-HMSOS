-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBCalibrationProjectedBudget
public import TiltedIsing.Impl.RG.RouteBCalibrationProjectedLattice
public import TiltedIsing.Impl.RG.RouteBCalibrationProjectedReference
public import TiltedIsing.Impl.RG.RouteBLowShellCalibration
import TiltedIsing.Impl.RG.RouteBJoinedReserves
import all TiltedIsing.Impl.RG.RouteBSourceEndpoints
import all TiltedIsing.Impl.RG.RouteBCalibrationProjectedBudget

/-! # One source scale for the witness pair and its H₅ projection -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Dimers Packet3 TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Transfer

private theorem twoSource_after_allOrderScale {G : KernelChart}
    (X : Item5PrescribedExpansion G) (ell : ℂ) :
    (X.routeBAllOrderScale ell).routeBScale 1 = X.routeBScale ell := by
  let update (I : PosWord → Raw) (S : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) :=
    { X with initial := I, source := S }
  apply congrArg₂ update
  · funext w n a x
    by_cases hw : w.2.length ≤ 1
    · simp only [Item5PrescribedExpansion.routeBAllOrderScale, routeBSourceEndpoint, hw,
        ite_true, one_pow, one_mul]
    · simp only [routeBSourceEndpoint, hw, ite_false]
  · funext j e v w
    exact one_mul _

/-- Intersect the projected admissions at their supplied activity. The
calibration keeps that activity, so any upper bound on it also serves as
the calibration cutoff. -/
theorem packet9RouteBLowShellCalibration_of_commonSourceScale_atActivity
    {ν : StationaryErgodicLozengeLaw} (B : CoefficientRgBulkSourceResponseData ν)
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin)
    (m : ℕ) (ε R : ℝ) (S : ℕ × ℕ → ℝ) (k₀ : ℕ+)
    {κ b δ₀ c₁ cΓ ρ Cend Cz Cs δ yScale pScale : ℝ}
    (hy : 0 < yScale) (hp : 0 < pScale)
    (hb₀ : 0 ≤ b) (hδ : 0 ≤ δ) (hδ₀ : δ ≤ δ₀)
    (hEnd : 0 ≤ Cend) (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ)
    (hY : ∀ ell : ℝ, 0 < ell → ell ≤ yScale → ∀ j,
      ((packet8NativeRunYPhysical T).withoutLocalMass.routeBAllOrderScale ell).Admissible
        κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j)
    (hP : ∀ ell : ℝ, 0 < ell → ell ≤ pScale → ∀ j,
      ((packet9RouteBReferenceAllOrderRun (movingNativeChart T.outer) band g c V hfin).routeBAllOrderScale
        ell).Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j)
    (hCompare : ∀ ell : ℝ, 0 < ell →
      ((routeBRestoreInitialOrdinaryQuartic (movingNativeChart T.outer) g
        (routeBOrientedTaylorRun (movingNativeChart T.outer) band g c V hfin)).routeBScale
          ell).Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 0 →
      ((packet8NativeRunYPhysical T).withoutLocalMass.routeBScale ell).Admissible
        κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 0 →
      ∃ Q, Packet8RouteBDifferenceAt
        ((routeBRestoreInitialOrdinaryQuartic (movingNativeChart T.outer) g
          (routeBOrientedTaylorRun (movingNativeChart T.outer) band g c V hfin)).routeBScale ell)
        ((packet8NativeRunYPhysical T).withoutLocalMass.routeBScale ell) c₁ cΓ ρ κ b Q)
    (hRead : ∀ (a : Fin (m+1) → EdgeSourceProfiles),
      Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k : ℕ+, k₀ ≤ k →
      ∀ (ell : ℝ), 0 < ell → ∀ j : ℕ,
        HasSum (testedContribution (packet8NativeRunYPhysical T).withoutLocalMass
          (packet9LatticeProfiles a k) ell j)
          (packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j)
            (packet9LatticeProfiles a k)) ∧
        HasSum (testedContribution
          (packet9RouteBReferenceAllOrderRun (movingNativeChart T.outer) band g c V hfin)
          (packet9LatticeProfiles a k) ell j)
          (packet9PlaneShell (physicalNativeShellChart (movingNativeChart T.outer)) g
            (fun i ω => packet9TransportedSourceR
              (packet9ChiralityTransport (physicalNativeShellChart (movingNativeChart T.outer)) c)
              (a i) k ω) j)) :
    ∃ (ell Q : ℝ)
      (Y P : Item5PrescribedExpansion (physicalKernelChart (movingNativeChart T.outer) false)),
      0 < ell ∧ 0 ≤ Q ∧
      Packet9RouteBLowShellCalibration B (physicalNativeShellChart (movingNativeChart T.outer))
        g (packet9ChiralityTransport (physicalNativeShellChart (movingNativeChart T.outer)) c)
        (physicalKernelChart (movingNativeChart T.outer) false) Y P
        (m+1) ε R S k₀ ell Q κ b δ₀ c₁ cΓ ρ Cend Cz Cs δ := by
  let A₀ := movingNativeChart T.outer
  let G := physicalKernelChart A₀ false
  let U := (packet8NativeRunYPhysical T).withoutLocalMass
  let X := packet9RouteBReferenceAllOrderRun A₀ band g c V hfin
  let P₀ := routeBRestoreInitialOrdinaryQuartic A₀ g (routeBOrientedTaylorRun A₀ band g c V hfin)
  let ell := min yScale pScale
  have hell : 0 < ell := lt_min hy hp
  have hY' := hY ell hell (min_le_left ..)
  have hP' := hP ell hell (min_le_right ..)
  have hTwo (Z : Item5PrescribedExpansion G)
      (hZ : (Z.routeBAllOrderScale ell).Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 0) :
      (Z.routeBScale ell).Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 0 := by
    rw [← twoSource_after_allOrderScale]
    exact (Z.routeBAllOrderScale ell).routeBScale_admissible_of_admissible zero_le_one le_rfl
      (by rw [one_mul]) (by rw [one_mul]) hb₀ hZ
  have hTwoP : (P₀.routeBScale ell).Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 0 :=
    (scaledReference A₀ band g c V hfin ell) ▸ hTwo X (hP' 0)
  obtain ⟨Q₀, hDiff⟩ := hCompare ell hell hTwoP (hTwo U (hY' 0))
  obtain ⟨Q, hQ, hBudget⟩ :=
    packet9RouteB_projectedAllOrderBudget_of_admissible T band g c V hfin
      hb₀ hδ hEnd h₁ hΓ (hP' 0) (hY' 0) hDiff
  refine ⟨ell, Q, U.routeBAllOrderScale ell, X.routeBAllOrderScale ell, hell, hQ,
    hδ, hδ₀, hY', hP', hBudget, ?_⟩
  intro a ha k hk A Jp L f j
  exact hRead a ha k hk ell hell j

/-- Intersect the two admission intervals before the test profiles.
The order-two projections at that same source scale meet the H₅
comparison, which supplies the full calibration difference budget. -/
theorem packet9RouteBLowShellCalibration_of_commonSourceScale
    {ν : StationaryErgodicLozengeLaw} (B : CoefficientRgBulkSourceResponseData ν)
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin)
    (m : ℕ) (ε R : ℝ) (S : ℕ × ℕ → ℝ) (k₀ : ℕ+)
    {κ b δ₀ c₁ cΓ ρ Cend Cz Cs δ yScale pScale : ℝ}
    (hy : 0 < yScale) (hp : 0 < pScale)
    (hb₀ : 0 ≤ b) (hδ : 0 ≤ δ) (hδ₀ : δ ≤ δ₀)
    (hEnd : 0 ≤ Cend) (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) :
    let A₀ := movingNativeChart T.outer
    let D := physicalNativeShellChart A₀
    let G := physicalKernelChart A₀ false
    let U := packet8NativeRunYPhysical T
    let X := packet9RouteBReferenceAllOrderRun A₀ band g c V hfin
    let P₀ := routeBRestoreInitialOrdinaryQuartic A₀ g (routeBOrientedTaylorRun A₀ band g c V hfin)
    (∀ ell : ℝ, 0 < ell → ell ≤ yScale → ∀ j,
      (U.withoutLocalMass.routeBAllOrderScale ell).Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j) →
    (∀ ell : ℝ, 0 < ell → ell ≤ pScale → ∀ j,
      (X.routeBAllOrderScale ell).Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j) →
    (∀ ell : ℝ, 0 < ell →
      (P₀.routeBScale ell).Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 0 →
      (U.withoutLocalMass.routeBScale ell).Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 0 →
      ∃ Q, Packet8RouteBDifferenceAt (P₀.routeBScale ell)
        (U.withoutLocalMass.routeBScale ell) c₁ cΓ ρ κ b Q) →
    (∀ (a : Fin (m+1) → EdgeSourceProfiles),
      Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k : ℕ+, k₀ ≤ k →
      let test := packet9LatticeProfiles a k
      let J := fun i ω => packet9TransportedSourceR (packet9ChiralityTransport D c) (a i) k ω
      ∀ (ell : ℝ), 0 < ell → ∀ j : ℕ,
        HasSum (testedContribution U.withoutLocalMass test ell j)
          (packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j) test) ∧
        HasSum (testedContribution X test ell j) (packet9PlaneShell D g J j)) →
    ∃ (k₁ : ℕ+) (ell Q δ' : ℝ) (Y' P' : Item5PrescribedExpansion G),
      0 < ell ∧ 0 ≤ Q ∧
      Packet9RouteBLowShellCalibration B D g (packet9ChiralityTransport D c) G Y' P'
        (m+1) ε R S k₁ ell Q κ b δ₀ c₁ cΓ ρ Cend Cz Cs δ' := by
  intro A₀ D G U X P₀ hY hP hCompare hRead
  obtain ⟨ell, Q, Y', P', hell, hQ, hCal⟩ :=
    packet9RouteBLowShellCalibration_of_commonSourceScale_atActivity B T band g c V hfin
      m ε R S k₀ hy hp hb₀ hδ hδ₀ hEnd h₁ hΓ hY hP hCompare hRead
  exact ⟨k₀, ell, Q, δ, Y', P', hell, hQ, hCal⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
