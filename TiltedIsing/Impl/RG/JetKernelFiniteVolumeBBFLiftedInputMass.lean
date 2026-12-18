-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedEndpoints
public import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import Mathlib.Tactic

/-! # Positive input mass of gauged lattice endpoints -/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- The endpoint gauge has unit modulus and hence leaves the existing
masked input mass unchanged for any choice of the pivot. -/
theorem JetKernelOneStepColorDatum.liftedInput_mass
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (V : Fin r → JetKernel p) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ w z, ‖τ w z‖ = 1) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (i : Fin r) (hV : (V i).FiniteAt κ ρ s) (pin : Fin (d.family.words i).length) :
    let c (j : Fin r) : ℂ :=
      ((ρ ^ (d.degree j + 2) * (Real.sqrt s) ^ (d.degree j + 2) : ℝ) : ℂ)
    let T (y : {y : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ) // (y pin).2 = 0}) :=
      (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
        ‖d.liftedInput V τ ρ s i (fun j => (y.val j).1) (fun j => (y.val j).2)‖
    Summable T ∧ (∑' y, T y) = ((d.family.words i).length.factorial : ℝ) * d.inputMass V κ s c i := by
  intro c T
  let f := (d.family.words i).length
  have hn (α : Fin f → JetLeg) (x : Fin f → ℤ × ℤ) :
      ‖d.liftedInput V τ ρ s i α x‖ =
        ‖if d.mask i α then c i * ((V i).rescaleJets s).value f α x else 0‖ := by
    let χ := fun a : JetLeg => if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    have hχ (j : Fin f) : ‖χ (α j) (x j)‖ = 1 := by
      unfold χ
      split_ifs <;> simp [hτ]
    have hp : ‖∏ j, χ (α j) (x j)‖ = 1 := by simp only [norm_prod, hχ, Finset.prod_const_one]
    have hprod : (∏ j, (s : ℂ) ^ (α j).2.order) = (s : ℂ) ^ jetWordOrder α := by
      rw [jetWordOrder, Finset.prod_pow_eq_pow_sum]
    have hc : (((ρ ^ f * (Real.sqrt s) ^ f : ℝ)) : ℂ) = c i := by
      change _ = (((ρ ^ (d.degree i + 2) * (Real.sqrt s) ^ (d.degree i + 2) : ℝ)) : ℂ)
      rw [show f = d.degree i + 2 from d.length i]
    rw [d.liftedInput_eq_masked V τ ρ s i α x]
    change ‖((ρ ^ f * (Real.sqrt s) ^ f : ℝ) : ℂ) *
        (∏ j, (s : ℂ) ^ (α j).2.order) * (∏ j, χ (α j) (x j)) *
        jetKernelOneStepMaskedInput d.family d.mask V i α x‖ = _
    rw [hc, hprod]
    unfold jetKernelOneStepMaskedInput
    by_cases hm : d.mask i α
    · simp only [ite_eq_left hm, JetKernel.rescaleJets, norm_mul, hp, one_mul, mul_assoc] <;> rfl
    · simp only [ite_eq_right hm, mul_zero]
  have hT := hV.masked_joint_of_length hρ hs f (d.degree i) (d.length i) pin (c i) (d.mask i)
  dsimp only at hT
  simp_rw [← hn] at hT
  refine ⟨hT.1, hT.2.trans ?_⟩
  unfold JetKernelOneStepColorDatum.inputMass
  ring

end TiltedIsing.Impl.RG
