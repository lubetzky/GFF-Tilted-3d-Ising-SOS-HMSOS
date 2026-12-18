-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnBirth
public import TiltedIsing.Impl.Reference.NativeColumnReadout
import TiltedIsing.Impl.Reference.PositionShellContactDecomposition

/-! # The interacting contact of a marked unit birth -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters

/-- The zero-lag birth contact after subtraction of its direct carry is
the signed positive-order Wick series. The degree-two unit has no proper
unary contribution. -/
theorem nativePositionUnitBirth_contact_sub_carry
    {I : Fin 2 → Type} (ord : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹*((packet7InitialRadius D/2)*L))]
    (hRT : 1 < ((2 : ℝ)^j)⁻¹*((packet7InitialRadius D/2)*L))
    (hd : nativeDivisor D g j ≠ 0) (hd' : nativeDivisor D g (j+1) ≠ 0)
    (U₀ : ∀ l : I 0, VectorMeasure ((Fin (ord.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let T := packet7InitialRadius D/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let labels := nativeSeedLabels ord (decide (w = 1))
    let U := nativeSeedWords ord (decide (w = 1)) U₀ (nativeSourceUnitAtomAmplitude D g j)
    let b : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
    let term (n : ℕ) := ∑' p : NativePositionShellTuple (nativeSeedIndex (I 0)) 1 (n+1),
      ∑' K, nativePositionConnectedContactRowT labels D g j L b U p K
    Summable term →
    nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
      (nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _)))
      (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 1 b -
      nativeCarry D j g * nativeSourceUnitAtomAmplitude D g (j+1) = ∑' n, term n := by
  intro T R labels U b term hsum
  rw [nativePositionShellTaylorContacts_eq_of_summable labels D g j L b U hsum]
  have hunary :
      (∑' i : nativeSeedIndex (I 0) 1, ∑' K,
        nativePositionUnaryContactRowT labels D g j L b U i K) = 0 := by
    refine (tsum_congr fun i => ?_).trans tsum_zero
    have : IsEmpty (NativePositionProperUnarySubset (labels.colors 1 i)) :=
      ⟨fun K => by
        have h := K.val.pairs_eq_zero_of_sum_eq_two
          (by simp; rfl)
        exact absurd K.property (by rw [h]; exact lt_irrefl 0)⟩
    exact tsum_empty
  simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false]
  rw [nativeSeedLabels_activeCarryContact_eq ord D g w j T hRT hd hd' U₀, hunary,
    add_zero, add_sub_cancel_left]

/-- The signed zero-lag readout differs from the interacting contact by
the same corner error as the uncentred readout. The direct field carry
cancels exactly in the same units on both sides. -/
theorem nativeBirthColumn_self_contactError_enorm_le
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹*((packet7InitialRadius D/2)*L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2)*((packet7InitialRadius D/2)*L))]
    (κ ρ η : ℝ) (hρ : 0 < ρ) (U : NativePositionWords labels) :
    let T := packet7InitialRadius D/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let b : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
    let α := nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
      (nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _)))
      (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 1 b
    let u := nativeSourceUnitAtomAmplitude D g (j+1)
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionColumnRowsT labels D g w j L U (nativeSourceUnit D g w L j)
    let mass (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
      nativeJetMass T κ ρ (R/2) (R/2) (new.directions 1 l) (rows 1 l)
    let N := ∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
      ∀ d : NativePositionLocalLabel 1, l ≠ .contact d}, mass l.val
    N < ⊤ → (∑' l, mass l) ≤ (1 + ENNReal.ofReal (12*η)) * N →
    ‖(α - nativeCarry D j g * u) - nativeBirthColumn D g w L j j * u‖ₑ ≤
      ENNReal.ofReal ((ρ^2)⁻¹) * (ENNReal.ofReal (12*η) * N) := by
  intro T R b α u new rows mass N hN hTotal
  simp only [nativeBirthColumn, ite_true]
  rw [sub_mul, sub_sub_sub_cancel_right]
  exact nativeOutgoingProbe_contactError_enorm_le_of_centeredMass labels D g w j L κ ρ η hρ U
    (nativeSourceUnit D g w L j) hN hTotal

end TiltedIsing.Impl.Reference.Packet7R1
