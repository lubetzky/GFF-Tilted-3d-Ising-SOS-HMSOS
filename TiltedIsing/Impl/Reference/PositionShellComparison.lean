-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledShellLimit
import Mathlib.Tactic

/-! # Comparisons on finite-mass position families -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

section

variable {I : ℕ → Fin 2 → Type*} (f : ∀ j m, I j m → ℕ)
variable (dirs : ∀ j m i, Fin (f j m i) → List (Fin 2))
variable (T : ℝ → ℝ) (κ ρ : ℝ) (r : ℕ → ℝ)

/-- The two source degrees at a single depth, with common occurrence
labels and the torus comparison weight on positions. -/
abbrev NativeJetPositionPair (j : ℕ) (L : ℝ) :=
  ∀ m : Fin 2, nativeJetFiniteFamilies m.val (f j m) (T L) κ ρ (r j) (r j) (dirs j m)

/-- The sum of the two sector masses on finite signed position families. -/
@[expose] noncomputable def nativeJetPositionPairMass (j : ℕ) (L : ℝ)
    (U : NativeJetPositionPair f dirs T κ ρ r j L) : ℝ :=
  ∑ m : Fin 2, nativeJetFamilyRealNorm m.val (f j m) (T L) κ ρ (r j) (r j) (dirs j m) (U m)

local notation "Pair" => NativeJetPositionPair f dirs T κ ρ r
local notation "mass" => nativeJetPositionPairMass f dirs T κ ρ r

/-- The comparison for position-space tracks propagates through the two
shells given the fixed-depth native Lipschitz estimate and the defect at
the plane input. The plane rows here are viewed in the comparison mass at
the period under consideration. -/
theorem nativeJetPositionPairedShellLimit_of_twoShells
    (j : ℕ) (U V : ∀ k L, Pair k L)
    (shellT shellP : ∀ L, Pair j L → Pair (j + 1) L)
    (hIn : Tendsto (fun L => mass j L (U j L - V j L)) atTop (𝓝 0))
    (hNative : ∀ᶠ L in atTop, U (j + 1) L = shellT L (U j L))
    (hPlane : ∀ᶠ L in atTop, V (j + 1) L = shellP L (V j L))
    (K : ℝ) (hStep : ∀ᶠ L in atTop, mass (j + 1) L (shellT L (U j L) - shellT L (V j L)) ≤
      K * mass j L (U j L - V j L))
    (hConsistency : Tendsto (fun L => mass (j + 1) L (shellT L (V j L) - shellP L (V j L)))
      atTop (𝓝 0)) :
    Tendsto (fun L => mass (j + 1) L (U (j + 1) L - V (j + 1) L)) atTop (𝓝 0) := by
  have hNonneg (L : ℝ) (Y : Pair (j + 1) L) : 0 ≤ mass (j + 1) L Y :=
    Finset.sum_nonneg fun m _ => nativeJetFamilyRealNorm_nonneg m.val
      (f (j + 1) m) (T L) κ ρ (r (j + 1)) (r (j + 1)) (dirs (j + 1) m) (Y m)
  have hTriangle (L : ℝ) (X Y Z : Pair (j + 1) L) :
      mass (j + 1) L (X - Z) ≤ mass (j + 1) L (X - Y) + mass (j + 1) L (Y - Z) := by
    unfold nativeJetPositionPairMass
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ => nativeJetFamilyRealNorm_sub_le m.val
      (f (j + 1) m) (T L) κ ρ (r (j + 1)) (r (j + 1)) (dirs (j + 1) m) (X m) (Y m) (Z m)
  have hLimit := nativeJetShellLimit_of_lipschitz_and_consistency
    (mass j) (mass (j + 1)) (U j) (V j) (fun L => shellP L (V j L)) shellT K
    hNonneg hTriangle hStep hIn hConsistency
  exact hLimit.congr' (by filter_upwards [hNative, hPlane] with L hT hP; rw [hT, hP])

end

end TiltedIsing.Impl.Reference.Packet7R1
