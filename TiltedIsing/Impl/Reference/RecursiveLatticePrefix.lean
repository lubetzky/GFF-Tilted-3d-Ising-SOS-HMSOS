-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticePrefixComponentEstimates
public import TiltedIsing.Impl.Reference.C3NativeOccurrenceTransport
public import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
public import TiltedIsing.Impl.Reference.RecursiveShellReadout
import Mathlib.Tactic

/-! # Lattice shell recursion with a receiving readout at each depth -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG

/-- Iterate a coefficient shell from a supplied seed. The index counts steps
since the seed. For physical depth one, use the successor depth in the
radius and direction data. -/
@[expose] def nativeJetRecursiveTrack {Pair : ℕ → ℝ → Type*}
    (seed : ∀ L, Pair 0 L)
    (shell : ∀ j L, Pair j L → Pair (j + 1) L) (j : ℕ) : ∀ L, Pair j L :=
  Nat.rec seed (fun k prev L => shell k L (prev L)) j

section

variable (G : AdaptedInfraredCutoffData)
variable {I : Fin 2 → Type*} (f : ∀ m, I m → ℕ)
variable (dirs : ∀ m, ℕ → ∀ l, Fin (f m l) → List (Fin 2))
variable (κ ρ : ℝ) (r : ℕ → ℝ) (site : ℝ → ℤ × ℤ → ℝ × ℝ)

local notation "c" => packet7InitialRadius G
local notation "Pair" => fun j L => NativeJetLatticePair f (fun m => dirs m j)
  ((c / 2) * L) κ ρ (r j) (r j) (site L)
local notation "mass" => fun j L => nativeJetCoupledLatticeNorm f (fun m => dirs m j)
  ((c / 2) * L) κ ρ (r j) (r j) (site L)

/-- The two recursive identities hold by construction. The native-step
bound and the plane-input defect are estimated separately. -/
theorem packet7R1RecursiveComponents_of_bounds
    (native sampled : ∀ L, Pair 0 L)
    (shellT shellP : ∀ (j : ℕ) (L : ℝ), Pair j L → Pair (j + 1) L)
    (j : ℕ) :
    let U := nativeJetRecursiveTrack native shellT
    let V := nativeJetRecursiveTrack sampled shellP
    (∃ K : ℝ, ∀ᶠ L : ℝ in atTop,
      mass (j + 1) L (shellT j L (U j L) - shellT j L (V j L)) ≤
        K * mass j L (U j L - V j L)) →
    Tendsto (fun L => mass (j + 1) L (shellT j L (V j L) - shellP j L (V j L)))
      atTop (𝓝 0) →
    Packet7R1LatticeShellComponentsAt G f dirs κ ρ r site j U V
      (shellT j) (shellP j) := by
  intro U V hStep hConsistency
  exact ⟨Eventually.of_forall fun _ => rfl, Eventually.of_forall fun _ => rfl,
    hStep, hConsistency⟩

end

section

variable (G : AdaptedInfraredCutoffData)
variable {I : ℕ → Fin 2 → Type*} {Pair : ℕ → ℝ → Type*}

local notation "c" => packet7InitialRadius G

/-- A coefficient representative has the receiving readout when its signed
rows sum to the projected target under each invariant linear test. This
allows the period-dependent representative to be obtained by recursion. -/
@[expose] def Packet7R1LatticeReceivingRows
    (depth : ℕ → ℕ)
    (row : ∀ j L, 0 < c / 2 * L → ∀ m : Fin 2, Pair j L → I j m → Alg (irDim c L))
    (target : ∀ (_j : ℕ) (L : ℝ), Fin 2 → Alg (irDim c L)) (j : ℕ) (U : ∀ L, Pair j L) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < c / 2 * L, ∀ m : Fin 2, ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
    (∀ X, read (nativeReceivingLowModeProjection c L (depth j) X) = read X) →
    HasSum (fun l => read (row j L hT m (U L) l))
      (read (nativeReceivingLowModeProjection c L (depth j) (target j L m)))

/-- At each sufficiently large period the same recursively propagated
rows can represent two targets only if their receiving projections agree. -/
theorem packet7R1LatticeReceivingRows_target_eq
    (depth : ℕ → ℕ)
    (row : ∀ j L, 0 < c / 2 * L → ∀ m : Fin 2, Pair j L → I j m → Alg (irDim c L))
    (X Y : ∀ (_j : ℕ) (L : ℝ), Fin 2 → Alg (irDim c L)) (j : ℕ) (U : ∀ L, Pair j L)
    (hX : Packet7R1LatticeReceivingRows G depth row X j U)
    (hY : Packet7R1LatticeReceivingRows G depth row Y j U) :
    ∀ᶠ L : ℝ in atTop, 0 < c / 2 * L → ∀ m : Fin 2,
      nativeReceivingLowModeProjection c L (depth j) (X j L m) =
        nativeReceivingLowModeProjection c L (depth j) (Y j L m) := by
  filter_upwards [hX, hY] with L hx hy hT m
  exact nativeReceivingTarget_eq_of_sameRows c L (depth j) (row j L hT m (U L))
    (X j L m) (Y j L m) (hx hT m) (hy hT m)

/-- The seed and masked successor readout identities give the invariant
for a recursive coefficient track under the prefix guard. -/
theorem packet7R1RecursiveReceivingRows_of_seed_and_step
    (depth : ℕ → ℕ)
    (row : ∀ j L, 0 < c / 2 * L → ∀ m : Fin 2, Pair j L → I j m → Alg (irDim c L))
    (target : ∀ (_j : ℕ) (L : ℝ), Fin 2 → Alg (irDim c L))
    (guard : ℕ → Prop) (seed : ∀ L, Pair 0 L) (shell : ∀ (j : ℕ) (L : ℝ), Pair j L → Pair (j+1) L)
    (hSeed : guard 0 → Packet7R1LatticeReceivingRows G depth row target 0 seed)
    (hStep : ∀ j U, (∀ k ≤ j+1, guard k) →
      Packet7R1LatticeReceivingRows G depth row target j U →
      Packet7R1LatticeReceivingRows G depth row target (j+1)
        (fun L => shell j L (U L))) :
    ∀ j, (∀ k ≤ j, guard k) →
      Packet7R1LatticeReceivingRows G depth row target j
        (nativeJetRecursiveTrack seed shell j) := by
  intro j
  induction j with
  | zero => exact fun h => hSeed (h 0 le_rfl)
  | succ j ih =>
    intro hGuard
    exact hStep j _ hGuard (ih fun k hk => hGuard k (Nat.le_trans hk (Nat.le_succ j)))

end

end TiltedIsing.Impl.Reference.Packet7R1
