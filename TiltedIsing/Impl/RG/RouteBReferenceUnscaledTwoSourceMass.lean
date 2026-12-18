-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceTwoSourcePreparedEnvelope
public import TiltedIsing.Impl.RG.RouteBSourceScale
public import TiltedIsing.Impl.RG.RouteBSourceScalePrepared
public import TiltedIsing.Impl.RG.RouteBReferenceRawSectorEnvelope

/-! # Retain the two-source absolute envelope after restoring source units -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- Positive source rescaling preserves absolute summability of the
prepared two-source inputs when the two external units are restored. -/
theorem twoSourcePrepared_env_of_routeBScale
    {D : KernelChart} (X : Item5PrescribedExpansion D) (j : ℕ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {κ b : ℝ} {C : ℝ≥0∞} :
    let s := infraredScale D.shell j
    let Z := X.routeBScale ℓ
    Env (fun u (r : Item5RelativeSourceSlot 1) =>
      let p := r.atAnchor u
      r.weight κ b s s u * ‖Z.toPrimitive.sourcePrepared j p.word p.degree p.legs p.positions‖ₑ) C →
    Env (fun u (r : Item5RelativeSourceSlot 1) =>
      let p := r.atAnchor u
      r.weight κ b s s u * ‖X.toPrimitive.sourcePrepared j p.word p.degree p.legs p.positions‖ₑ)
      (‖((ℓ : ℂ)^2)⁻¹‖ₑ * C) := by
  intro s Z hEnv
  let v : ℂ := ((ℓ : ℂ)^2)⁻¹
  obtain ⟨B, hB, hSum⟩ := hEnv
  refine ⟨fun r => ‖v‖ₑ * B r, ?_, ?_⟩
  · intro u r
    let p := r.atAnchor u
    have hLength : p.word.length = 2 := by simp [p, Item5RelativeSourceSlot.atAnchor]
    have hCoef : v * Z.toPrimitive.sourcePrepared j p.word p.degree p.legs p.positions =
        X.toPrimitive.sourcePrepared j p.word p.degree p.legs p.positions := by
      change v * (X.routeBScale ℓ).toPrimitive.sourcePrepared j p.word p.degree p.legs p.positions = _
      rw [X.routeBScale_sourcePrepared ℓ j p.word hLength.le]
      simp only [hLength]
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hℓ.ne')), one_mul]
    change r.weight κ b s s u * ‖X.toPrimitive.sourcePrepared j p.word p.degree p.legs p.positions‖ₑ ≤
      ‖v‖ₑ * B r
    rw [← hCoef, enorm_mul, mul_left_comm]
    exact mul_le_mul' le_rfl (hB u r)
  · rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hSum

/-- After restoring the source units, every fixed ordered pair of
source labels has a summable raw sector in the signed vacuum expansion. -/
theorem twoSourceCorrectionSector_summable_of_scaledPreparedEnv
    {D : KernelChart} (X : Item5PrescribedExpansion D) (j : ℕ)
    {ℓ κ b : ℝ} (hℓ : 0 < ℓ) (hκ : 0 ≤ κ) (hb : 0 ≤ b)
    {C : ℝ≥0∞} (hC : C < ⊤) (typ : Fin 2 → Fin 3) :
    let s := infraredScale D.shell j
    let Z := X.routeBScale ℓ
    Env (fun u (r : Item5RelativeSourceSlot 1) =>
      let p := r.atAnchor u
      r.weight κ b s s u * ‖Z.toPrimitive.sourcePrepared j p.word p.degree p.legs p.positions‖ₑ) C →
    Summable (correctionSectorRow (X.toPrimitive.sourcePrepared j) typ κ b s) := by
  intro s Z hEnv
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  exact routeB_correctionSector_summable_of_relativeSourceEnvelope
    (X.toPrimitive.sourcePrepared j) hκ hb hs 1 typ (ENNReal.mul_lt_top enorm_lt_top hC)
    (X.twoSourcePrepared_env_of_routeBScale j hℓ hEnv)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
