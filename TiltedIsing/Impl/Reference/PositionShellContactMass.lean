-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellContactDecomposition
import Mathlib.Tactic

/-! # Combining the three signed torus contact estimates -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The common kinetic subtraction cancels and the three signed local
coefficient bounds control the full contact block in the outgoing mass. -/
theorem nativePositionShellContactMass_le_of_componentBounds
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L κ ρ : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * ((packet7InitialRadius D / 2) * L))]
    (m : Fin 2) (U V : NativePositionWords labels)
    (kinetic : ∀ n, NativePositionLocalLabel n → ℂ)
    (C₀ C₁ C₂ : ℝ≥0∞) :
    let T := (packet7InitialRadius D / 2) * L
    let R := ((2 : ℝ)^j)⁻¹
    let geom := nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _))
    let carry (Y : NativePositionWords labels) (l : NativePositionLocalLabel m) :=
      let d := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let ζ := if m = 0 then nativeDivisor D g (j+1) else 1
      ∑' i : I m, nativePositionContactAmplitude (nativePositionCarryTrim labels i)
        geom (labels.colors m i) ζ (d ^ (labels.degree m i/2) • Y m i) l
    let unary (Y : NativePositionWords labels) (l : NativePositionLocalLabel m) :=
      ∑' i : I m, ∑' K, nativePositionUnaryContactRowT labels D g j L l Y i K
    let order (Y : NativePositionWords labels) (l : NativePositionLocalLabel m) (r : ℕ) :=
      ∑' p : NativePositionShellTuple I m r, ∑' K, nativePositionConnectedContactRowT labels D g j L l Y p K
    let contact (Y : NativePositionWords labels) (n : Fin 2) (l : NativePositionLocalLabel n) :=
      nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L) geom
        (nativeDivisor D g j) (nativeDivisor D g (j+1)) Y n l - kinetic n l
    (∀ l, Summable (fun n : ℕ => order U l (n+1))) →
    (∀ l, Summable (fun n : ℕ => order V l (n+1))) →
    (∀ l, ‖carry U l - carry V l‖ₑ ≤ C₀) →
    (∀ l, ‖unary U l - unary V l‖ₑ ≤ C₁) →
    (∀ l, ‖(∑' n : ℕ, order U l (n+1)) - (∑' n : ℕ, order V l (n+1))‖ₑ ≤ C₂) →
    nativeJetFamilyMass (nativePositionLocalWordLabels.degree m) T κ ρ (R/2) (R/2)
      (nativePositionLocalWordLabels.directions m)
      (nativePositionContactAtoms nativePositionLocalWordLabels (contact U) m -
        nativePositionContactAtoms nativePositionLocalWordLabels (contact V) m) ≤
      ENNReal.ofReal (∑ l : NativePositionLocalLabel m,
        nativeJetContactWeight m.val ρ (R/2) (nativePositionLocalWordLabels.directions m l)) *
        (C₀ + C₁ + C₂) := by
  intro T R geom carry unary order contact hU hV hCarry hUnary hOrder
  apply nativePositionContactAtoms_torus_differenceMass_le
  intro l
  have hEq (Y : NativePositionWords labels) (hY : Summable (fun n : ℕ => order Y l (n+1))) :
      contact Y m l = carry Y l + unary Y l + (∑' n : ℕ, order Y l (n+1)) - kinetic m l :=
    congrArg (fun a => a - kinetic m l)
      (nativePositionShellTaylorContacts_eq_of_summable labels D g j L l Y hY)
  rw [hEq U (hU l), hEq V (hV l)]
  rw [show (carry U l + unary U l + (∑' n : ℕ, order U l (n+1)) - kinetic m l) -
      (carry V l + unary V l + (∑' n : ℕ, order V l (n+1)) - kinetic m l) =
      (carry U l - carry V l) + (unary U l - unary V l) +
        ((∑' n : ℕ, order U l (n+1)) - (∑' n : ℕ, order V l (n+1))) by abel]
  exact (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add (hCarry l) (hUnary l))) (hOrder l))

end TiltedIsing.Impl.Reference.Packet7R1
