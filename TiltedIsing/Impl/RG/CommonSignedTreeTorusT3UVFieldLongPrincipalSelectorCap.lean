-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalRate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
import Mathlib.Tactic

/-! # A scale cap for the selected-member principal patch and arity prices -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- A common exterior mass bound suffices to choose the patch and arity
scale cutoff before constructing the member. -/
theorem uvLongPrincipal_memberScalarMargins_of_exteriorCap
    {support E Cg ρ η p : ℝ} (hSupport : 0 < support) (hE : 0 < E) (hCg : 0 < Cg)
    (hρ : 0 < ρ) (hη : 0 < η) (hp : 0 < p) :
    ∃ cap : ℝ, 0 < cap ∧
      ∀ {W : CoefficientRgCompactLiquidWeightSet} {s : {x : ℝ // 0 < x}} {b : ℝ}
        (P : VacuumPacketOneMember W support s b), P.C.externalMass ≤ E → s.val ≤ cap →
        let loss := 4 * support * s.val / Real.pi
        let e₀ := Fintype.card JetLeg * (Real.sqrt P.C.scale * P.C.externalMass) * Real.sqrt (Cg*s.val)
        let e₁ := Fintype.card JetLeg * ((Real.sqrt P.C.scale)⁻¹ * P.C.externalMass) *
          (Real.sqrt (Cg*s.val) * 2)
        let A := 2 * Fintype.card JetLeg * P.C.externalMass
        4*loss < η ∧ 3*e₀*e₁ ≤ (η/2-loss)*(η/4-loss) ∧
          (ρ * Real.sqrt (s.val/2) * A) * (4*Real.exp 4) ≤ p/16 := by
  let J : ℝ := Fintype.card JetLeg
  have hJnat : 0 < Fintype.card JetLeg := Fintype.card_pos_iff.mpr ⟨(0, JetMultiIndex.zero)⟩
  have hJ : 0 < J := Nat.cast_pos.mpr hJnat
  let K := 4 * Real.exp 4
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨cap, hcap, hFor⟩ := uvLongPrincipal_scaleCap_of_positive hSupport
    (mul_pos hJ hE) hCg hρ (show 0 < 2*J*E by positivity) hK hη hp
  refine ⟨cap, hcap, ?_⟩
  intro W s b P hExt hs
  intro loss e₀ e₁ A
  obtain ⟨hLoss, hGram, hArity⟩ := hFor s.val s.property hs
  have hCancel : 3*e₀*e₁ = 6*(J*P.C.externalMass)^2 * (Real.sqrt (Cg*s.val))^2 := by
    dsimp [e₀, e₁, J]
    field_simp [(Real.sqrt_pos.2 P.C.scale_pos).ne']
    <;> ring
  rw [Real.sq_sqrt (mul_nonneg hCg.le s.property.le)] at hCancel
  have hE' : J*P.C.externalMass ≤ J*E := mul_le_mul_of_nonneg_left hExt hJ.le
  have hGram' : 3*e₀*e₁ ≤ 21*η^2/256 := by
    rw [hCancel]
    have hSq := pow_le_pow_left₀ (mul_nonneg hJ.le P.C.externalMass_pos.le) hE' 2
    calc
      _ ≤ 6 * (J * E)^2 * (Cg * s.val) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (by norm_num))
          (mul_nonneg hCg.le s.property.le)
      _ = 6 * (J * E)^2 * Cg * s.val := by ring
      _ ≤ _ := hGram
  have hProd : 21*η^2/256 ≤ (η/2-loss)*(η/4-loss) := by
    have h₁ : 7*η/16 ≤ η/2-loss := by linarith
    have h₂ : 3*η/16 ≤ η/4-loss := by linarith
    calc
      _ = (7*η/16)*(3*η/16) := by ring
      _ ≤ _ := mul_le_mul h₁ h₂ (by positivity) ((by positivity : 0 ≤ 7*η/16).trans h₁)
  refine ⟨by linarith, hGram'.trans hProd, ?_⟩
  apply le_trans _ hArity
  dsimp [A]
  gcongr

end TiltedIsing.Impl.RG.Packet3
