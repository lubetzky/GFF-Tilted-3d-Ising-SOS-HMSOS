-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridBasis
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridMomentum
import Mathlib.Tactic

/-! # Periodized ordinary interactions on the actual shifted grid -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Boundary phase used in the signed anchored output row of a grid
chart. The phase depends on the spinor label and the flavour twist. -/
@[expose] noncomputable def finiteVolumeBBFGridRowPhase
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (a : Fin 4) : AddChar Γ ℂ :=
  (if a.val % 2 = 0 then (τ (infraredLabelFlavor a))⁻¹ else τ (infraredLabelFlavor a)).compAddMonoidHom
    Γ.subtype

/-- The charged multiplier for every allowed shifted-grid mode
restricts to the same row phase at fixed label
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem finiteVolumeBBFGridCharge_restrict_eq
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (a : Fin 4) (χ : AddChar Q[Γ] ℂ) :
    let q := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a, χ)
    (finiteVolumeJetChargeCharacter a q).compAddMonoidHom Γ.subtype =
      finiteVolumeBBFGridRowPhase Γ τ a := by
  intro q
  ext γ
  have hγ : ((γ : ℤ × ℤ) : Q[Γ]) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr γ.property
  have hw := infraredShiftedCharacter_planeWave Γ (τ (infraredLabelFlavor a))
    (hτ _) χ (γ : ℤ × ℤ)
  change Complex.exp (Complex.I * (momentumPairing q (γ.val.1, γ.val.2) : ℂ)) =
    (τ (infraredLabelFlavor a) γ.val)⁻¹ * χ (γ.val : Q[Γ]) at hw
  rw [hγ, AddChar.map_zero_eq_one, mul_one] at hw
  change Complex.exp (Complex.I * ((jetLabelSign a *
    momentumPairing q (γ.val.1, γ.val.2) : ℝ) : ℂ)) = _
  by_cases h : a.val % 2 = 0
  · simpa only [jetLabelSign, finiteVolumeBBFGridRowPhase, h, ite_true, one_mul,
      AddChar.compAddMonoidHom_apply, AddSubgroup.subtype_apply, AddChar.inv_apply'] using hw
  · simp only [jetLabelSign, finiteVolumeBBFGridRowPhase, h, ite_false, neg_mul, one_mul,
      Complex.ofReal_neg, mul_neg, Complex.exp_neg, hw, inv_inv,
      AddChar.compAddMonoidHom_apply, AddSubgroup.subtype_apply]

/-- The literal chart polynomial of an anchored periodized bulk kernel
is its finite-mode restriction with the physical normalization.
The equality applies to all modes and every exterior coordinate, so
it survives any adapted active projection
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem JetKernel.periodizedChart_gridPolynomial_eq
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (κ ρ s : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hK : K.FiniteAt κ ρ s) :
    let phase := finiteVolumeBBFGridRowPhase Γ τ
    ∀ hphase : ∀ a γ, ‖phase a γ‖ = 1,
    let T := K.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
      (fun _ a i γ => hphase (a i.succ).1 γ) κ ρ s hκ hρ hs hK
    finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s T =
      jetFiniteModePolynomial
        (p := p) (M := Fin 4 × AddChar Q[Γ] ℂ) Prod.fst
        (fun a => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a.1, a.2))
        (fun a => finiteVolumeBBFGridField Γ grid a.1 a.2)
        (fun k => (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)) K := by
  intro phase hphase T
  unfold finiteVolumeBBFGridChartPolynomial
  rw [(K.periodizedChart_norm_le Γ (fun _ a i => phase (a i.succ).1)
    (fun _ a i γ => hphase (a i.succ).1 γ) κ ρ s hκ hρ hs hK).1]
  exact K.periodizedRelativeRow_polynomial_eq Γ _ _ _ _ phase
    (fun m => finiteVolumeBBFGridCharge_restrict_eq Γ τ hτ m.1 m.2) hκ hρ hs hK

end TiltedIsing.Impl.RG
