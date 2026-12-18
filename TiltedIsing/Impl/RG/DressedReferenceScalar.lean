-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedReference
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusTerminalMoments
import Mathlib.Tactic

/-! # The connected scalar polynomial of the dressed weight -/

public section

namespace TiltedIsing.Impl.RG

open MvPowerSeries Reference.TwoBlock

private theorem scalarPart_inverse {m : ℕ} (W : Alg m) (hW : scalarPart W ≠ 0) :
    scalarPart (packet9ReferenceOrdinaryInverse W) = (scalarPart W)⁻¹ := by
  let s := scalarPart W
  let t := 1 - s⁻¹ • W
  have ht : scalarPart t = 0 := by simp [t, s, scalarPart_one, hW]
  have hs : scalarPart (∑ r ∈ Finset.range (4 * m + 1), t ^ r) = 1 := by
    rw [map_sum, Finset.sum_eq_single 0]
    · simp [scalarPart_one]
    · intro r _ hr
      rw [scalarPart_pow, ht, zero_pow hr]
    · simp
  change scalarPart (s⁻¹ • ∑ r ∈ Finset.range (4 * m + 1), t ^ r) = s⁻¹
  simp [hs]

/-- The finite geometric polynomial inverts the ordinary weight whenever
its scalar coefficient is nonzero. -/
theorem packet9ReferenceOrdinaryInverse_mul_of_nonzero {m : ℕ} (W : Alg m)
    (hW : scalarPart W ≠ 0) : packet9ReferenceOrdinaryInverse W * W = 1 := by
  let s := scalarPart W
  let t := 1 - s⁻¹ • W
  have ht : scalarPart t = 0 := by simp [t, s, scalarPart_one, hW]
  have h : 1 - t = s⁻¹ • W := by simp [t]
  change (s⁻¹ • ∑ r ∈ Finset.range (4 * m + 1), t ^ r) * W = 1
  rw [smul_mul_assoc, ← mul_smul_comm, ← h, geom_sum_mul_neg,
    pow_eq_zero_of_scalarPart_eq_zero ht, sub_zero]

/-- The scalar of the mixed exterior logarithm is the same connected
moment polynomial used by the terminal reference consumer. The moments
here are those of the supplied dressed step. No factorial multiplies
this square-free source coefficient. -/
theorem packet9ReferenceMixedLog_scalar_eq_terminalCoefficient_of_nonzero {q m : ℕ}
    (W : Finset (Fin q) → Alg m) (hW : scalarPart (W ∅) ≠ 0) :
    scalarPart (packet9ReferenceMixedLog W Finset.univ) =
      referenceTorus_terminalCoefficient (fun S => scalarPart (W S)) (scalarPart (W ∅)) := by
  let a : Alg m →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  let Z := scalarPart (W ∅)
  let I := packet9ReferenceOrdinaryInverse (W ∅)
  let V := packet9ReferenceLabelSeries (fun S => I * W S)
  have ha (X : Alg m) : a.toRingHom X = scalarPart X := (scalarPart_apply X).symm
  have hv : MvPowerSeries.map a.toRingHom V =
      referenceUV_labeledIncrement (fun S => scalarPart (W S) / Z) := by
    simp only [V, packet9ReferenceLabelSeries, referenceUV_labeledIncrement, map_sum,
      MvPowerSeries.map_monomial, ha, scalarPart_mul, I, scalarPart_inverse _ hW,
      Z, div_eq_mul_inv, mul_comm (scalarPart (W ∅))⁻¹]
    exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
  unfold packet9ReferenceMixedLog packet9ReferenceLabelLog
  rw [← ha, ← MvPowerSeries.coeff_map]
  change coeff _ (MvPowerSeries.map a.toRingHom
    (∑ r ∈ (Finset.range (q + 1)).erase 0,
      C (algebraMap ℂ (Alg m) (((-1 : ℂ) ^ (r - 1)) / (r : ℂ))) * V ^ r)) = _
  simp only [referenceTorus_terminalCoefficient, referenceUV_finiteLog, map_sum, map_mul,
    map_pow, MvPowerSeries.map_C, ha, scalarPart_algebraMap, Fintype.card_fin,
    MvPowerSeries.smul_eq_C_mul, Z, hv]

end TiltedIsing.Impl.RG
