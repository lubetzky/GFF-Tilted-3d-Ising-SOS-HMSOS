-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridMomentum
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumePeriodization
public import TiltedIsing.Impl.RG.JetKernelOnsiteSymbol

/-! # Onsite kernels in the shifted-grid chart gauge -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

/-- In the gauge used for the shifted-grid coefficients, an onsite kernel
has exactly its planar coefficient at zero relative displacement. The
chosen lift of the zero class can be a nonzero period. Its phase cancels
against the external-leg gauge. This applies to the compensation and to
local shell corrections (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; eq. (5.40) [`eq:finite-source-shell-difference`]). -/
theorem lastMode_gaugedPeriodizedRow_eq_of_onsite
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} (hK : K.IsOnsite)
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (n : ℕ) (a : Fin (n + 1) → JetLeg) (q : Fin n → (ℤ × ℤ) ⧸ Γ) :
    let χ (i : Fin n) := if (a i.succ).1.val % 2 = 0 then
      (τ (infraredLabelFlavor (a i.succ).1))⁻¹ else τ (infraredLabelFlavor (a i.succ).1)
    (∏ i, finiteVolumeBBFLegGauge Γ τ (a i.succ).1 (q i)) *
      K.periodizedRelativeRow Γ n a (fun i => (χ i).compAddMonoidHom Γ.subtype) q =
      if q = 0 then K.value (n + 1) a 0 else 0 := by
  intro χ
  let e := finiteVolumeRelativeImageEquiv Γ (Fin n)
  let γ₀ := (e.symm 0).2
  have hproj (u : (Fin n → (ℤ × ℤ) ⧸ Γ) × (Fin n → Γ)) :
      (fun i => ((e u i : ℤ × ℤ) : (ℤ × ℤ) ⧸ Γ)) = u.1 := by
    funext i
    exact infraredTorusImageEquiv_quotient Γ (u.1 i) (u.2 i)
  have he : e (0, γ₀) = 0 := by
    have h := hproj (e.symm 0)
    rw [e.apply_symm_apply] at h
    have h₀ : (e.symm 0).1 = 0 := by
      funext i
      simpa only [Pi.zero_apply, QuotientAddGroup.mk_zero] using congrFun h.symm i
    exact (congrArg e (Prod.ext h₀.symm rfl)).trans (e.apply_symm_apply 0)
  have hzero (x : Fin n → ℤ × ℤ) (hx : x ≠ 0) :
      K.value (n + 1) a (Fin.cons 0 x) = 0 := by
    apply hK
    intro h
    apply hx
    funext i
    simpa only [Fin.cons_succ, Fin.cons_zero, Pi.zero_apply] using h i.succ 0
  unfold JetKernel.periodizedRelativeRow finiteVolumeRelativePeriodization
  change (∏ i, finiteVolumeBBFLegGauge Γ τ (a i.succ).1 (q i)) *
    (∑' γ : Fin n → Γ, (∏ i, χ i (γ i).val) * K.value (n + 1) a (Fin.cons 0 (e (q, γ)))) = _
  by_cases hq : q = 0
  · subst q
    rw [ite_eq_left rfl, tsum_eq_single γ₀]
    · have hcons : Fin.cons (α := fun _ => ℤ × ℤ) 0 (0 : Fin n → ℤ × ℤ) = 0 := by
        funext i
        cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ, Pi.zero_apply]
      rw [he, hcons]
      rw [← mul_assoc, ← Finset.prod_mul_distrib]
      have hphase (i : Fin n) : finiteVolumeBBFLegGauge Γ τ (a i.succ).1 0 *
          χ i (γ₀ i).val = 1 := by
        have hg : finiteVolumeBBFLegGauge Γ τ (a i.succ).1 0 =
            χ i (infraredTorusImageEquiv Γ (0, 0)) := by
          unfold finiteVolumeBBFLegGauge χ
          split_ifs <;> simp only [AddChar.inv_apply']
        have hi := congrFun he i
        change infraredTorusImageEquiv Γ (0, γ₀ i) = 0 at hi
        rw [hg, ← AddChar.map_add_eq_mul, ← infraredTorusImageEquiv_add, hi, AddChar.map_zero_eq_one]
      simp only [Pi.zero_apply, hphase, Finset.prod_const_one, one_mul]
    · intro γ hγ
      rw [hzero _ (fun h => hγ (congrArg Prod.snd (e.injective (h.trans he.symm)))), mul_zero]
  · rw [ite_eq_right hq]
    have h (γ : Fin n → Γ) : e (q, γ) ≠ 0 := by
      intro he'
      apply hq
      have hp := hproj (q, γ)
      rw [he'] at hp
      funext i
      simpa only [Pi.zero_apply, QuotientAddGroup.mk_zero] using congrFun hp.symm i
    have hz (γ : Fin n → Γ) : K.value (n + 1) a (Fin.cons 0 (e (q, γ))) = 0 :=
      hzero _ (h γ)
    simp only [hz, mul_zero, tsum_zero]

end TiltedIsing.Impl.Transfer
