-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnCenteredRows
import TiltedIsing.Impl.Reference.NativeSeedTrimmedMass
import Mathlib.Tactic

/-! # The local-unit cost of restoring an untrimmed marked shell -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open MeasureTheory

/-- The untrimmed coefficient family costs the centered family plus
the exact local atom removed by the zero-transfer probe. This is a
measure bound and hence works at either moving transfer. -/
theorem nativePositionShellRowsT_rawMass_le_centered_add_unit
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L κ ρ : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹ / 2) * ((packet7InitialRadius D / 2) * L))]
    (U : NativePositionWords labels) (x : Alg (irDim (packet7InitialRadius D) L)) :
    let T := packet7InitialRadius D / 2 * L
    let R := ((2 : ℝ)^j)⁻¹ / 2
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let raw := nativePositionShellRowsT_withContacts labels D g j L U
    let rows := nativePositionColumnRowsT labels D g w j L U x
    let γ := nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j x) *
      nativeSourceUnitAtomAmplitude D g (j+1)
    nativeJetFamilyMass (new.degree 1) T κ ρ R R (new.directions 1) (raw 1) ≤
      nativeJetFamilyMass (new.degree 1) T κ ρ R R (new.directions 1) (rows 1) +
        ENNReal.ofReal (ρ^2) * ‖γ‖ₑ := by
  classical
  intro T R new raw rows γ
  let β : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
  let J := NativePositionShellLabel labels (C := NativePositionLocalLabel) 1
  let l₀ : J := .contact β
  let addMass (l : J) : ℝ≥0∞ := if l = l₀ then ENNReal.ofReal (ρ^2) * ‖γ‖ₑ else 0
  have hR : 0 < R := half_pos (inv_pos.mpr (pow_pos zero_lt_two _))
  have hBound (l : J) :
      nativeJetMass T κ ρ R R (new.directions 1 l) (raw 1 l) ≤
        nativeJetMass T κ ρ R R (new.directions 1 l) (rows 1 l) + addMass l := by
    by_cases hl : l = l₀
    · subst l
      let α := nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
        (nativePositionTrimGeometryT T ((2 : ℝ)^j)⁻¹ (inv_pos.mpr (pow_pos zero_lt_two _)))
        (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 1 β
      have hRaw : raw 1 l₀ = VectorMeasure.dirac 0 α := by
        change VectorMeasure.dirac 0 (α - 0) = _
        rw [sub_zero]
        rfl
      have hRows : rows 1 l₀ = VectorMeasure.dirac 0 (α - γ) := by
        have hγ : nativePositionColumnContactSubtraction D g w j L x 1 β = γ := ite_eq_left rfl
        exact (nativePositionColumnRowsT_contact labels D g w j L U x β).trans (by rw [hγ])
      rw [hRaw, hRows]
      change nativeJetMass T κ ρ R R (fun _ : Fin 2 => []) (VectorMeasure.dirac 0 α) ≤
        nativeJetMass T κ ρ R R (fun _ : Fin 2 => []) (VectorMeasure.dirac 0 (α-γ)) + addMass l₀
      rw [nativeJetMass_markedPairAtom T κ ρ R R hR, nativeJetMass_markedPairAtom T κ ρ R R hR]
      rw [show addMass l₀ = ENNReal.ofReal (ρ^2) * ‖γ‖ₑ from ite_eq_left rfl, ← mul_add]
      exact mul_le_mul' le_rfl (by simpa only [sub_add_cancel] using enorm_add_le (α - γ) γ)
    · have he : rows 1 l = raw 1 l :=
        nativePositionColumnRowsT_eq_of_ne_active labels D g w j L U x l hl
      rw [he]
      exact le_add_right le_rfl
  have hSum : ∑' l, addMass l = ENNReal.ofReal (ρ^2) * ‖γ‖ₑ := by
    rw [tsum_eq_single l₀ (fun l hl => ite_eq_right hl)]
    exact ite_eq_left rfl
  unfold nativeJetFamilyMass
  refine (ENNReal.tsum_le_tsum hBound).trans_eq ?_
  rw [ENNReal.tsum_add, hSum]

end TiltedIsing.Impl.Reference.Packet7R1
