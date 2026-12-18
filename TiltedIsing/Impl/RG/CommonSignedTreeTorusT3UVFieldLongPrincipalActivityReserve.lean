-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalExtendedProfile
import Mathlib.Tactic

/-! # Size reserve for the empty-source principal BBF activity -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer
open scoped ENNReal Topology Classical

private theorem uvPrincipalEmpty_wordLength {T : RGTorusShape}
    (x : TorusFirstTreesInput T ∅) :
    ((physicalTorusOuterWords (fun _ : Fin 1 => x) 0).length : ℝ) =
      2 * vacuumTorusInputSize x := by
  rcases x with P | e
  · have hlen (L : List (RGTorusEdgeOrbit T)) :
        (L.flatMap torusFirstTreesPatternEdgeWord).length = 2 * L.length := by
      induction L with
      | nil => simp
      | cons u L ih =>
        simp only [List.flatMap_cons, List.length_append, ih, torusFirstTreesPatternEdgeWord,
          List.length_cons, List.length_nil]
        omega
    change ((P.val.toList.flatMap torusFirstTreesPatternEdgeWord).length : ℝ) = 2 * (P.val.card : ℝ)
    rw [hlen, Finset.length_toList, Nat.cast_mul, Nat.cast_ofNat]
  · exact (Finset.notMem_empty e.val e.property).elim

/-- The reserved root profile charges the BBF slot factor on the actual
empty-source word. The regular-length reserve and the slot factor use the
same size budget, while the constant from the regular-length estimate is
charged once per endpoint. -/
theorem uvPrincipalEmpty_rootedActivity_le_of_sizeReserve
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (chart : ∀ x : TorusFirstTreesInput T ∅, Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern x))
    {η M σ v t u c : ℝ} (hσ : u + 2*t*(4*Real.exp 4) ≤ σ)
    (z : QuotientHexVertex (rgPeriodLattice T.basis)) (B : ℝ≥0∞)
    (hsite : (∑' x : TorusFirstTreesInput T ∅,
      if z ∈ torusFirstTreesInputSupport x then
        (ENNReal.ofReal (Real.exp (σ * vacuumTorusInputSize x)) *
          ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w y η M chart x)) *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport x)
      else 0) ≤ B) :
    (∑' x : TorusFirstTreesInput T ∅, if z ∈ torusFirstTreesInputSupport x then
      (ENNReal.ofReal (Real.exp ((t*(4*Real.exp 4)) *
        (physicalTorusOuterWords (fun _ : Fin 1 => x) 0).length)) *
        (ENNReal.ofReal (Real.exp c * Real.exp (u * vacuumTorusInputSize x)) *
          ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w y η M chart x))) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport x)
      else 0) ≤ ENNReal.ofReal (Real.exp c) * B := by
  refine le_trans ?_ (mul_le_mul' le_rfl hsite)
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : z ∈ torusFirstTreesInputSupport x
  · simp only [if_pos hx]
    rw [uvPrincipalEmpty_wordLength, ENNReal.ofReal_mul (Real.exp_nonneg c)]
    have hxSize : 0 ≤ vacuumTorusInputSize x := by
      cases x <;> simp [vacuumTorusInputSize]
    have hweight : ENNReal.ofReal (Real.exp ((t*(4*Real.exp 4)) *
        (2 * vacuumTorusInputSize x))) * ENNReal.ofReal (Real.exp (u * vacuumTorusInputSize x)) ≤
        ENNReal.ofReal (Real.exp (σ * vacuumTorusInputSize x)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      convert mul_le_mul_of_nonneg_right hσ hxSize using 1
      ring
    calc
      _ = ENNReal.ofReal (Real.exp c) *
          ((ENNReal.ofReal (Real.exp ((t*(4*Real.exp 4)) * (2 * vacuumTorusInputSize x))) *
            ENNReal.ofReal (Real.exp (u * vacuumTorusInputSize x))) *
            ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w y η M chart x) *
            TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
              (torusFirstTreesInputSupport x)) := by ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hweight le_rfl) le_rfl)
  · simp [hx]

end TiltedIsing.Impl.RG.Packet3
