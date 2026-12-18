-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellDifferenceAssembly
import TiltedIsing.Impl.Reference.PositionTorusCarryDifference

/-! # The carry part of the graded torus shell difference -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The carry bound on trimmed position words applies directly to the
carry summands of the actual shell. -/
theorem nativePositionShellRowsT_carry_differenceMass_le_of_divisorGuard
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I) (contacts : NativePositionWordLabels C)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L κ ρ : ℝ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹*((packet7InitialRadius D/2)*L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2)*((packet7InitialRadius D/2)*L))]
    (U V : NativePositionWords labels) (a b : ∀ m, C m → ℂ) (m : Fin 2) :
    let R := ((2 : ℝ)^j)⁻¹
    let T := (packet7InitialRadius D/2)*L
    let d := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
    let ζ := if m = 0 then nativeDivisor D g (j+1) else (1 : ℂ)
    0 < κ → 0 ≤ ρ → ‖ζ⁻¹ * d‖ ≤ 2 →
    (∀ i, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U m i).variation) < ⊤) →
    (∀ i, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(V m i).variation) < ⊤) →
    let new := nativePositionShellWordLabels labels contacts
    let rowsU := nativePositionShellRowsT labels contacts D g j L U a
    let rowsV := nativePositionShellRowsT labels contacts D g j L V b
    let mass (l : NativePositionShellLabel labels (C := C) m) :=
      nativeJetMass T κ ρ (R/2) (R/2) (new.directions m l) (rowsU m l - rowsV m l)
    (∑' i : I m, ∑' b, mass (.carry i b)) ≤
      32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) *
        nativeJetFamilyMass (labels.degree m) T κ ρ R R (labels.directions m) (U m - V m) := by
  intro R T d ζ hκ hρ hDiv hU hV new rowsU rowsV mass
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have h := nativePositionTorusCarry_trimmedDifferenceMass_le
    (fun i => nativePositionCarryTrim labels i) (labels.positive m) (labels.even m)
    T κ ρ R hκ hρ hR d ζ hDiv (U m) (V m) hU hV
  dsimp only [nativeJetFamilyMass] at h ⊢
  rw [ENNReal.tsum_sigma'] at h
  exact h

end TiltedIsing.Impl.Reference.Packet7R1
