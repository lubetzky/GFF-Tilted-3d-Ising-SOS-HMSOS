-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellComparison
public import TiltedIsing.Impl.Reference.PositionShellCarrier
import Mathlib.Tactic

/-! # Fixed-depth triangular bounds in the position comparison -/

public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The period-independent plane mass bounds the torus comparison
mass of the embedded plane input at every period. -/
theorem nativePositionPlaneWordsAtPeriod_mass_le_plane
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (T κ ρ R : ℝ) (hκ : 0 ≤ κ) (W : NativePositionPlaneWords labels κ ρ R) :
    (∑ m : Fin 2, nativeJetFamilyRealNorm m.val (labels.degree m) T κ ρ R R
      (labels.directions m) (nativePositionPlaneWordsAtPeriod labels T κ ρ R hκ W m)) ≤
    ∑ m : Fin 2, (nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R
      (labels.directions m) (W m).val).toReal := by
  apply Finset.sum_le_sum
  intro m _
  apply ENNReal.toReal_mono (W m).property.ne
  exact nativeJetFamilyMassAt_le_plane (labels.degree m)
    (fun l => ⟨.inl ⟨0, labels.positive m l⟩⟩) T κ ρ R R hκ (labels.directions m) (W m).val

section

variable {I : ℕ → Fin 2 → Type*} (f : ∀ j m, I j m → ℕ)
variable (dirs : ∀ j m i, Fin (f j m i) → List (Fin 2))
variable (T : ℝ → ℝ) (κ ρ : ℝ) (r : ℕ → ℝ)

local notation "Pair" => NativeJetPositionPair f dirs T κ ρ r
local notation "mass" => nativeJetPositionPairMass f dirs T κ ρ r
local notation "sector" => fun j L (U : Pair j L) (m : Fin 2) =>
  nativeJetFamilyRealNorm (Fin.val m) (f j m) (T L) κ ρ (r j) (r j) (dirs j m) (U m)

/-- A plane mass bound at one depth transfers to the native track at
that depth through the incoming comparison. -/
theorem nativeJetPositionMass_eventually_le_of_planeBound
    (j : ℕ) (U V : ∀ L, Pair j L) (B : ℝ)
    (hPlane : ∀ᶠ L in atTop, mass j L (V L) ≤ B)
    (hCompare : Tendsto (fun L => mass j L (U L - V L)) atTop (𝓝 0)) :
    ∀ᶠ L in atTop, mass j L (U L) ≤ B + 1 := by
  have hDiff : ∀ᶠ L in atTop, mass j L (U L - V L) < 1 :=
    hCompare.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hDiff, hPlane] with L hΔ hB
  have hSum : mass j L (U L) ≤ mass j L (U L - V L) + mass j L (V L) := by
    unfold nativeJetPositionPairMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro m _
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero] using
      nativeJetFamilyRealNorm_sub_le m.val (f j m) (T L) κ ρ (r j) (r j) (dirs j m)
        (U L m) (V L m) 0
  linarith only [hSum, hΔ, hB]

/-- An ordinary-to-source coefficient may use a mass bound at the
current depth. The joint prefix needs a finite Lipschitz constant
at that depth. -/
theorem nativeJetPositionShell_lipschitz_of_triangularBounds
    (j : ℕ) (U V : ∀ L, Pair j L) (shellT : ∀ L, Pair j L → Pair (j+1) L)
    (B diagonal cross : ℝ) (hCross : 0 ≤ cross)
    (hPlane : ∀ᶠ L in atTop, mass j L (V L) ≤ B)
    (hCompare : Tendsto (fun L => mass j L (U L - V L)) atTop (𝓝 0))
    (hOrd : ∀ᶠ L in atTop,
      sector (j+1) L (shellT L (U L) - shellT L (V L)) 0 ≤
        diagonal * sector j L (U L - V L) 0)
    (hSrc : ∀ᶠ L in atTop,
      sector (j+1) L (shellT L (U L) - shellT L (V L)) 1 ≤
        diagonal * sector j L (U L - V L) 1 +
          cross * (mass j L (U L) + mass j L (V L)) * sector j L (U L - V L) 0) :
    ∃ K : ℝ, ∀ᶠ L in atTop,
      mass (j+1) L (shellT L (U L) - shellT L (V L)) ≤ K * mass j L (U L - V L) := by
  let c := max 0 (cross * (2*B+1))
  refine ⟨diagonal+c, ?_⟩
  filter_upwards [hOrd, hSrc, hPlane,
    nativeJetPositionMass_eventually_le_of_planeBound f dirs T κ ρ r j U V B hPlane hCompare] with
    L hOrdL hSrcL hPlaneL hBound
  let Δ₀ := sector j L (U L - V L) 0
  let Δ₁ := sector j L (U L - V L) 1
  have h₀ : 0 ≤ Δ₀ := ENNReal.toReal_nonneg
  have h₁ : 0 ≤ Δ₁ := ENNReal.toReal_nonneg
  have hPair : mass j L (U L) + mass j L (V L) ≤ 2*B+1 := by
    linarith only [hPlaneL, hBound]
  have hCrossL : cross * (mass j L (U L) + mass j L (V L)) ≤ c :=
    (mul_le_mul_of_nonneg_left hPair hCross).trans (le_max_right _ _)
  unfold nativeJetPositionPairMass
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  change sector (j+1) L (shellT L (U L) - shellT L (V L)) 0 +
    sector (j+1) L (shellT L (U L) - shellT L (V L)) 1 ≤ (diagonal+c)*(Δ₀+Δ₁)
  calc
    _ ≤ diagonal * Δ₀ + (diagonal * Δ₁ + cross * (mass j L (U L) + mass j L (V L)) * Δ₀) :=
      add_le_add hOrdL hSrcL
    _ ≤ diagonal * Δ₀ + (diagonal * Δ₁ + c * Δ₀) :=
      add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCrossL h₀))
    _ ≤ _ := by
      have : 0 ≤ c * Δ₁ := mul_nonneg (le_max_left _ _) h₁
      nlinarith only [this]

end

end TiltedIsing.Impl.Reference.Packet7R1
