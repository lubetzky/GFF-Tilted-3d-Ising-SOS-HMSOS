-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellContactStep
public import TiltedIsing.Impl.Reference.PositionShellDegreeReserve
import TiltedIsing.Impl.Reference.PositionShellFinite
import Mathlib.Tactic

/-! # Mass bookkeeping for the complete torus shell difference -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The degree reserve absorbs the field conversion on every row of
the incoming sector, at the same spatial and engineering radii. -/
theorem nativePosition_scaledInputFamilyMass_le_of_degreeReserve
    {I : Type*} {m : ℕ} (f : I → ℕ) (hf : ∀ i, Even (f i))
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (T κ R A ρ : ℝ) [Fact (0 < R*T)] (hA : 0 ≤ A)
    (d : ℂ) (hReserve : A * Real.sqrt ‖d‖ ≤ ρ)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetFamilyMass f T κ A R R dirs (fun i => d^(f i/2) • U i) ≤
      nativeJetFamilyMass f T κ ρ R R dirs U := by
  unfold nativeJetFamilyMass
  apply ENNReal.tsum_le_tsum
  intro i
  let F := (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i) + m) / R^2
  let weight (x : (Fin (f i) ⊕ Fin m) → ℝ × ℝ) :=
    referenceUV_torusSteinerWeight (R*T) κ (R • x)
  have h := nativePosition_scaledInputMass_le_of_degreeReserve (f i) (hf i) A ρ hA d hReserve
    weight (U i)
  have hFactor (a : ℝ) :
      ENNReal.ofReal (a^(f i) * (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i) + m) / R^2) =
        ENNReal.ofReal (a^(f i) * F) := by
    congr 1
    unfold F
    ring
  have hρ : 0 ≤ ρ := (mul_nonneg hA (Real.sqrt_nonneg _)).trans hReserve
  change _ ≤ nativeJetMass T κ ρ R R (dirs i) (U i)
  unfold nativeJetMass
  rw [hFactor, hFactor, ENNReal.ofReal_mul (pow_nonneg hA _), ENNReal.ofReal_mul (pow_nonneg hρ _)]
  calc
    _ = ENNReal.ofReal F * (ENNReal.ofReal (A^f i) * ∫⁻ x, weight x ∂(d^(f i/2) • U i).variation) := by
      dsimp only [weight]
      ac_rfl
    _ ≤ ENNReal.ofReal F * (ENNReal.ofReal (ρ^f i) * ∫⁻ x, weight x ∂(U i).variation) :=
      mul_le_mul' le_rfl h
    _ = _ := by
      dsimp only [weight]
      ac_rfl

/-- The assembled signed shell difference is priced on its carry, proper
unary, positive-order Wick and contact labels. -/
theorem nativePositionShellRowsT_differenceMass_eq
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I) (contacts : NativePositionWordLabels C)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L κ ρ : ℝ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹*((packet7InitialRadius D/2)*L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2)*((packet7InitialRadius D/2)*L))]
    (U V : NativePositionWords labels) (a b : ∀ m, C m → ℂ) (m : Fin 2) :
    let R := ((2 : ℝ)^j)⁻¹/2
    let T := (packet7InitialRadius D/2)*L
    let new := nativePositionShellWordLabels labels contacts
    let rowsU := nativePositionShellRowsT labels contacts D g j L U a
    let rowsV := nativePositionShellRowsT labels contacts D g j L V b
    let mass (l : NativePositionShellLabel labels (C := C) m) :=
      nativeJetMass T κ ρ R R (new.directions m l) (rowsU m l - rowsV m l)
    let wick (r : ℕ) := ∑' p : NativePositionShellTuple I m r,
      ∑' l : NativePositionWickBranch labels m p, mass (.wick r p l.1.val l.1.property l.2)
    nativeJetFamilyMass (new.degree m) T κ ρ R R (new.directions m) (rowsU m - rowsV m) =
      (∑' i : I m, ∑' b, mass (.carry i b)) + wick 0 + (∑' n : ℕ, wick (n+1)) +
        nativeJetFamilyMass (contacts.degree m) T κ ρ R R (contacts.directions m)
          (nativePositionContactAtoms contacts a m - nativePositionContactAtoms contacts b m) := by
  intro R T new rowsU rowsV mass wick
  have hWick : (∑' r, wick r) = wick 0 + ∑' n : ℕ, wick (n+1) :=
    tsum_eq_zero_add' ENNReal.summable
  change (∑' l, mass l) = _
  rw [nativePositionShellLabel_tsum]
  change (∑' i : I m, ∑' b, mass (.carry i b)) + ((∑' r, wick r) + _) = _
  rw [hWick, ← add_assoc, ← add_assoc]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
