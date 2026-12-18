-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortBounds
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusLine
import Mathlib.Tactic

/-! # Marked short lines retain a summable line weight after paying winding -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer

/-- Periodized positive line mass before taking the norm of the signed
sum. It retains every spatial displacement in its original fibre. -/
@[expose] noncomputable def vacuumShortLineMajorant (Γ : AddSubgroup HexCoord)
    (mass : HexCoord → ℝ) (d : HexCoord) : ℝ :=
  ∑' γ : Γ, mass (d + γ.val)

/-- Different representatives give the same positive image majorant. -/
theorem vacuumShortLineMajorant_add_period (Γ : AddSubgroup HexCoord)
    (mass : HexCoord → ℝ) (d : HexCoord) (p : Γ) :
    vacuumShortLineMajorant Γ mass (d+p.val) = vacuumShortLineMajorant Γ mass d := by
  unfold vacuumShortLineMajorant
  have h := (Equiv.addLeft p).tsum_eq (fun γ : Γ => mass (d+γ.val))
  change (∑' γ : Γ, mass (d + ((p + γ : Γ) : HexCoord))) = _ at h
  simpa only [add_assoc, AddSubgroup.coe_add] using h

/-- The absolute image majorant sums over all quotient displacements
with the original lattice mass. A marked line can therefore be
summed in the rooted tree just as an unmarked line can. -/
theorem vacuumShortLineMajorant_row_le (Γ : AddSubgroup HexCoord) (mass : HexCoord → ℝ)
    (hm₀ : ∀ x, 0 ≤ mass x) (hm : Summable mass) {n : ℕ} (d : Fin n → HexCoord)
    (hd : Function.Injective fun i => (d i : HexCoord ⧸ Γ)) :
    (∑ i, vacuumShortLineMajorant Γ mass (d i)) ≤ ∑' x, mass x := by
  let lift (i : Fin n) (γ : Γ) := d i + γ.val
  have hq (i : Fin n) (γ : Γ) : (lift i γ : HexCoord ⧸ Γ) = (d i : HexCoord ⧸ Γ) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa only [lift,add_sub_cancel_left] using γ.property)
  have hi : Function.Injective (fun u : Fin n × Γ => lift u.1 u.2) := by
    rintro ⟨i,γ⟩ ⟨k,τ⟩ he
    change lift i γ = lift k τ at he
    have h := (hq i γ).symm.trans ((congrArg (fun w : HexCoord => (w : HexCoord ⧸ Γ)) he).trans (hq k τ))
    obtain rfl := hd h
    exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
  have h : Summable (fun u : Fin n × Γ => mass (lift u.1 u.2)) := hm.comp_injective hi
  calc
    _ = ∑' u : Fin n × Γ, mass (lift u.1 u.2) := by rw [h.tsum_prod, tsum_fintype]; rfl
    _ ≤ _ := tsum_comp_le_tsum_of_inj hm hm₀ hi

/-- A short selected-line difference pays the winding factor while it
retains the weighted mass in its own displacement fibre. The full
and principal selected lines have the same fibre majorant without
the winding factor. -/
theorem physicalVacuumNativeSite_shortLine_le_of_fibreMass
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (x z : HexCoord) (C : ℂ)
    {a : ℝ} (ha : 0 ≤ a)
    (hshort : let d := torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates z
      momentumNorm (rgIntegerDisplacement d) ≤ vacuumTreeSystole T / 4)
    (hf : Summable (fun d : HexCoord => firstIntegrationSpatialWeight a d *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖))
    (hC : HasSum (physicalVacuumNativeSiteImage S O j x z) C) :
    let Γ := torusFirstStepModePeriodLattice T
    let d := torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates z
    let mass (t : HexCoord) := firstIntegrationSpatialWeight a t * ‖physicalVacuumNativeLatticeRow S.family S.member O j t‖
    let K := vacuumShortLineMajorant Γ mass d
    let I := physicalVacuumNativeSiteImage S O j x z
    ‖C‖ ≤ K ∧ ‖I 0‖ ≤ K ∧
      ‖C - I 0‖ ≤ Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4)) * K := by
  intro Γ d mass K I
  have hm₀ (t : HexCoord) : 0 ≤ mass t := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hZ : Summable (fun γ : Γ => mass (d+γ.val)) :=
    hf.comp_injective (fun _ _ he => Subtype.ext (add_left_cancel he))
  have hle (γ : Γ) : ‖I γ‖ ≤ mass (d+γ.val) := by
    rw [physicalVacuumNativeSiteImage_norm_eq]
    apply le_mul_of_one_le_left (norm_nonneg _)
    exact Real.one_le_exp (mul_nonneg ha (Real.sqrt_nonneg _))
  have hsum := hZ.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨?_,?_,?_⟩
  · rw [← hC.tsum_eq]
    exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hle hZ)
  · exact (hle 0).trans (hZ.le_tsum 0 fun γ _ => hm₀ _)
  let Z := {γ : Γ // γ ≠ 0}
  let decay := Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4))
  have hsum' : Summable (fun γ : Z => ‖I γ.val‖) := hsum.comp_injective Subtype.val_injective
  have hZ' : Summable (fun γ : Z => mass (d+γ.val.val)) := hZ.comp_injective Subtype.val_injective
  have htail (γ : Z) : ‖I γ.val‖ ≤ decay * mass (d+γ.val.val) := by
    let e := torusFirstStep_periodModeEquiv T
    let p := e.symm γ.val
    have hp : p ≠ 0 := by
      intro h
      apply γ.property
      rw [← e.apply_symm_apply γ.val, ← show p = e.symm γ.val from rfl, h, map_zero]
    have hlen := (vacuumTreeSystole_spec T).2 p hp
    have hea : γ.val.val = torusFirstStepModeCoordinates p.val :=
      (congrArg Subtype.val (e.apply_symm_apply γ.val)).symm
    have hperiod : vacuumTreeSystole T ≤ momentumNorm (γ.val.val.1, γ.val.val.2) := by
      rw [hea]
      simpa [torusFirstStepModeCoordinates, momentumNorm, rgIntegerDisplacement] using hlen
    let z := d + γ.val.val
    have ht : momentumNorm (((z + (-d)).1 : ℝ), ((z + (-d)).2 : ℝ)) ≤
        momentumNorm (z.1,z.2) + momentumNorm (((-d).1 : ℝ), ((-d).2 : ℝ)) := by
      simpa only [Prod.fst_add, Prod.snd_add, Int.cast_add, Prod.mk_add_mk] using
        firstIntegration_momentumNorm_add_le (z.1,z.2) (((-d).1 : ℝ), ((-d).2 : ℝ))
    have hx' : z + (-d) = γ.val.val := by unfold z; abel
    have hneg : momentumNorm (((-d).1 : ℝ), ((-d).2 : ℝ)) =
        momentumNorm (d.1, d.2) := by simp [momentumNorm]
    rw [hx', hneg] at ht
    change momentumNorm (d.1, d.2) ≤ vacuumTreeSystole T / 4 at hshort
    have hR : 3 * vacuumTreeSystole T / 4 ≤ momentumNorm (z.1, z.2) :=
      by linarith only [hperiod,ht,hshort]
    have hpay : 1 ≤ decay * firstIntegrationSpatialWeight a (d + γ.val.val) := by
      unfold decay firstIntegrationSpatialWeight
      rw [← Real.exp_add]
      apply Real.one_le_exp
      change 0 ≤ -a * Real.sqrt (3 * vacuumTreeSystole T / 4) +
        a * Real.sqrt (momentumNorm (z.1,z.2))
      linarith only [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hR) ha]
    rw [physicalVacuumNativeSiteImage_norm_eq, show decay * mass (d+γ.val.val) =
      (decay * firstIntegrationSpatialWeight a (d+γ.val.val)) *
        ‖physicalVacuumNativeLatticeRow S.family S.member O j (d+γ.val.val)‖ by unfold mass; ring]
    exact le_mul_of_one_le_left (norm_nonneg _) hpay
  have hsub : (∑' γ : Z, I γ.val) = C - I 0 := by
    have h := hC.summable.tsum_eq_add_tsum_ite 0
    refine (tsum_subtype {γ | γ ≠ 0} I).trans ?_
    have hI (γ : Γ) : Set.indicator {γ | γ ≠ 0} I γ = if γ = 0 then 0 else I γ := by
      by_cases hz : γ = 0 <;> simp [Set.indicator,hz]
    simp_rw [hI]
    rw [hC.tsum_eq] at h
    exact (eq_sub_iff_add_eq').mpr h.symm
  change ‖C - I 0‖ ≤ decay * K
  rw [← hsub]
  refine (norm_tsum_le_tsum_norm hsum').trans ((hsum'.tsum_le_tsum htail (hZ'.mul_left _)).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left
    (tsum_comp_le_tsum_of_inj hZ (fun γ => hm₀ _) Subtype.val_injective) (Real.exp_nonneg _)

end TiltedIsing.Impl.RG.Packet3

