-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCompensationMatch
public import TiltedIsing.Impl.RG.JetKernelLocalization
import TiltedIsing.Impl.RG.JetKernelTrimAssembly
import TiltedIsing.Impl.RG.JetKernelLocalNorm
import Mathlib.Tactic

/-! # The exact localized kernel of the moving compensating jet -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers
open scoped Classical

/-- The onsite compensation used on the shifted grid is the full bulk
localized quadratic kernel at scale (s_0). The derivative coefficient
includes the white-leg multiplier convention, and the minus flavor has
the conjugate constant and negative conjugate slope (eq. (5.21) [`eq:physical-dispersion`]; Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem lastMode_compensatingOnsiteKernel_eq_localize
    (P : PhysicalDispersionSetup) (p : Fin 2 → ℝ × ℝ) :
    (JetKernel.finSum fun i : Fin 2 × Option (Fin 2) =>
      jetLocalQuadratic p i.1 (i.2.elim JetMultiIndex.zero JetMultiIndex.unit)
        (lastMode_compensatingJetCoefficient P i.1 i.2)) =
      JetKernel.localize p P.s0.val
        { nu := fun ω => if ω = 0 then P.y.1 else star P.y.1
          slope := fun ω a =>
            let v := if a = 0 then P.y.2.1 else P.y.2.2
            if ω = 0 then v else -star v
          quartic := 0 } := by
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.localize, JetKernel.add, JetKernel.finSum, Fintype.sum_prod_type,
    Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.sum_add_distrib]
  have hconst (ω : Fin 2) :
      lastMode_compensatingJetCoefficient P ω none =
        (P.s0.val : ℂ) * (if ω = 0 then P.y.1 else star P.y.1) := by
    change (if ω = 0 then (P.s0.val : ℂ) * P.y.1 else star ((P.s0.val : ℂ) * P.y.1)) =
      (P.s0.val : ℂ) * (if ω = 0 then P.y.1 else star P.y.1)
    by_cases h : ω = 0 <;> simp [h, mul_comm]
  have hquartic : (jetLocalQuartic p 0).value n a x = 0 := by
    simp [jetLocalQuartic, JetKernel.onsite]
  rw [hquartic, add_zero]
  simp only [hconst]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Exterior projection identifies the actual moving compensation with
the periodized full local bulk kernel on the same chart
(the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_alternatingCompensatingChart_eq_localizedPeriodization
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ v x, ‖τ v x‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (p : Fin 2 → ℝ × ℝ) (P : PhysicalDispersionSetup) :
    let χ (l : JetLeg) := if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
      (χ (a i.succ)).compAddMonoidHom Γ.subtype
    let coeff : JetLocalCoefficients :=
      { nu := fun ω => if ω = 0 then P.y.1 else star P.y.1
        slope := fun ω a =>
          let v := if a = 0 then P.y.2.1 else P.y.2.2
          if ω = 0 then v else -star v
        quartic := 0 }
    ∀ (hphase : ∀ n a i γ, ‖phase n a i γ‖ = 1),
    witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs (lastMode_compensatingChart Γ τ κ ρ s P) =
      (JetKernel.localize p P.s0.val coeff).periodizedChart Γ phase hphase κ ρ s hκ hρ hs
        ((JetKernel.localize_isOnsite p P.s0.val coeff).finiteAt_of_degree_bound 4
          (JetKernel.localize_value_eq_zero_of_four_lt p P.s0.val coeff) κ ρ s) := by
  intro χ phase coeff hphase
  let K (i : Fin 2 × Option (Fin 2)) :=
    jetLocalQuadratic p i.1 (i.2.elim JetMultiIndex.zero JetMultiIndex.unit)
      (lastMode_compensatingJetCoefficient P i.1 i.2)
  have hK (i) : (K i).FiniteAt κ ρ s := by
    apply (jetLocalQuadratic_isOnsite p i.1 _ _).finiteAt_of_degree_bound 2
    intro n hn a x
    simp only [K, jetLocalQuadratic, JetKernel.onsite, dite_eq_right (Nat.ne_of_gt hn)]
  have he : JetKernel.finSum K = JetKernel.localize p P.s0.val coeff :=
    lastMode_compensatingOnsiteKernel_eq_localize P p
  have hV : (JetKernel.localize p P.s0.val coeff).FiniteAt κ ρ s :=
    (JetKernel.localize_isOnsite p P.s0.val coeff).finiteAt_of_degree_bound 4
      (JetKernel.localize_value_eq_zero_of_four_lt p P.s0.val coeff) κ ρ s
  have h := lastMode_alternatingCompensatingChart_eq_periodized
    Γ τ hτ κ ρ s hκ hρ hs p P hphase hK (he.symm ▸ hV)
  dsimp only at h
  exact h.trans (by congr)

end TiltedIsing.Impl.Transfer
