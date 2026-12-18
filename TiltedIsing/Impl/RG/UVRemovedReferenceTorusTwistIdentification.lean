-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridMomentum
public import TiltedIsing.Impl.RG.JetKernelLocalWords
import Mathlib.Tactic

/-! # The colour twist on the period lattice versus a real wrap sign

The finite-volume periodization (`finiteVolumeBBFPhysicalInput_hasSum_at_pivot`)
twists a leg of label `a` by `χ a = τ_ω⁻¹` (black, `a` even) or `χ a = τ_ω`
(white), with `τ_ω = e^{i p_ω · (·)} θ` (`finiteVolumeBBFFlavorTwist`), `θ` the
physical boundary character and `p_ω` the Fermi points. The quotient kernel of
the antiperiodic square-torus reference model is consistent under a change of
root only if every leg twist restricted to the period lattice `Γ` is the 
wrap sign, a `±1`-valued function on `Γ`.

This file proves the exact condition
(`finiteVolumeBBFColourTwist_eq_sign_iff`): the colour twist equals a
`±1`-valued `s` on `Γ` for all four labels iff `e^{i p_ω · γ} θ(γ) = s(γ)` for
both flavours and every `γ ∈ Γ`. Consequently the two Fermi phases must agree
on `Γ` (`finiteVolumeBBF_fermiPhase_eq_of_colourTwist_eq_sign`), and when they
do not, NO boundary character `θ` makes the twist equal to any real sign
(`finiteVolumeBBFColourTwist_ne_sign_of_fermiPhase`). No property of the
reference model enters.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The leg twist of a colour/flavour label (the `χ` of
`finiteVolumeBBFPhysicalInput_hasSum_at_pivot`): `τ_ω⁻¹` on black (even)
labels and `τ_ω` on white labels. -/
@[expose] noncomputable def finiteVolumeBBFColourTwist (p : Fin 2 → ℝ × ℝ)
    (θ : AddChar (ℤ × ℤ) ℂ) (a : Fin 4) : AddChar (ℤ × ℤ) ℂ :=
  if a.val % 2 = 0 then (finiteVolumeBBFFlavorTwist p θ (infraredLabelFlavor a))⁻¹
  else finiteVolumeBBFFlavorTwist p θ (infraredLabelFlavor a)

/-- The flavour twist is the Fermi phase times the boundary character. -/
theorem finiteVolumeBBFFlavorTwist_apply (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ)
    (w : Fin 2) (x : ℤ × ℤ) :
    finiteVolumeBBFFlavorTwist p θ w x =
      Complex.exp (Complex.I * (momentumPairing (p w) (rgIntegerDisplacement x) : ℂ)) * θ x := by
  change finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) x * θ x = _
  congr 1
  change Complex.exp (Complex.I * ((jetLabelSign (jetBlackLabel w) *
    momentumPairing (p w) (rgIntegerDisplacement x) : ℝ) : ℂ)) = _
  have hs : jetLabelSign (jetBlackLabel w) = 1 := by simp [jetLabelSign, jetBlackLabel]
  rw [hs, one_mul]

private theorem inv_eq_of_sign {z s : ℂ} (hs : s = 1 ∨ s = -1) : z⁻¹ = s ↔ z = s := by
  rcases hs with rfl | rfl
  · simp
  · constructor
    · intro h; rw [← inv_inv z, h]; norm_num
    · intro h; rw [h]; norm_num

/-- **Exact identification condition.** For a `±1`-valued `s`, the colour
twist restricted to `Γ` equals `s` for all four labels iff each flavour twist
`e^{i p_ω · γ} θ(γ)` equals `s(γ)` on `Γ`. -/
theorem finiteVolumeBBFColourTwist_eq_sign_iff (p : Fin 2 → ℝ × ℝ)
    (θ : AddChar (ℤ × ℤ) ℂ) (Γ : AddSubgroup (ℤ × ℤ)) (s : ℤ × ℤ → ℂ)
    (hs : ∀ x, s x = 1 ∨ s x = -1) :
    (∀ a : Fin 4, ∀ γ ∈ Γ, finiteVolumeBBFColourTwist p θ a γ = s γ) ↔
      ∀ w : Fin 2, ∀ γ ∈ Γ,
        Complex.exp (Complex.I * (momentumPairing (p w) (rgIntegerDisplacement γ) : ℂ)) *
          θ γ = s γ := by
  simp_rw [← finiteVolumeBBFFlavorTwist_apply]
  constructor
  · intro h w γ hγ
    have hb := h (jetWhiteLabel w) γ hγ
    have hodd : (jetWhiteLabel w).val % 2 ≠ 0 := by simp [jetWhiteLabel]
    have hfl : infraredLabelFlavor (jetWhiteLabel w) = w := by
      ext; simp [infraredLabelFlavor, jetWhiteLabel]; omega
    simpa [finiteVolumeBBFColourTwist, hodd, hfl] using hb
  · intro h a γ hγ
    unfold finiteVolumeBBFColourTwist
    split_ifs
    · rw [AddChar.inv_apply', inv_eq_of_sign (hs γ)]
      exact h _ γ hγ
    · exact h _ γ hγ

/-- **Necessary condition: equal Fermi phases on the period lattice.** If the
colour twist is a real sign on `Γ`, the two Fermi phases agree on `Γ`. -/
theorem finiteVolumeBBF_fermiPhase_eq_of_colourTwist_eq_sign (p : Fin 2 → ℝ × ℝ)
    (θ : AddChar (ℤ × ℤ) ℂ) (Γ : AddSubgroup (ℤ × ℤ)) (s : ℤ × ℤ → ℂ)
    (hs : ∀ x, s x = 1 ∨ s x = -1)
    (h : ∀ a : Fin 4, ∀ γ ∈ Γ, finiteVolumeBBFColourTwist p θ a γ = s γ) :
    ∀ γ ∈ Γ, Complex.exp (Complex.I *
      (momentumPairing (p 0 - p 1) (rgIntegerDisplacement γ) : ℂ)) = 1 := by
  intro γ hγ
  have H := (finiteVolumeBBFColourTwist_eq_sign_iff p θ Γ s hs).1 h
  have h0 := H 0 γ hγ
  have h1 := H 1 γ hγ
  have hθ : θ γ ≠ 0 := (θ.val_isUnit γ).ne_zero
  have heq : Complex.exp (Complex.I * (momentumPairing (p 0) (rgIntegerDisplacement γ) : ℂ)) =
      Complex.exp (Complex.I * (momentumPairing (p 1) (rgIntegerDisplacement γ) : ℂ)) :=
    mul_right_cancel₀ hθ (h0.trans h1.symm)
  have hsplit : momentumPairing (p 0 - p 1) (rgIntegerDisplacement γ) =
      momentumPairing (p 0) (rgIntegerDisplacement γ) -
        momentumPairing (p 1) (rgIntegerDisplacement γ) := by
    simp only [momentumPairing, Prod.fst_sub, Prod.snd_sub]; ring
  rw [hsplit, Complex.ofReal_sub, mul_sub, Complex.exp_sub, heq,
    div_self (Complex.exp_ne_zero _)]

/-- **Obstruction.** If the Fermi phases differ at one period, then for EVERY
boundary character `θ` the colour twist is not a real sign on `Γ`; in
particular it is not the antiperiodic wrap sign of the square-torus reference
model. -/
theorem finiteVolumeBBFColourTwist_ne_sign_of_fermiPhase (p : Fin 2 → ℝ × ℝ)
    (Γ : AddSubgroup (ℤ × ℤ))
    (hp : ∃ γ ∈ Γ, Complex.exp (Complex.I *
      (momentumPairing (p 0 - p 1) (rgIntegerDisplacement γ) : ℂ)) ≠ 1)
    (θ : AddChar (ℤ × ℤ) ℂ) (s : ℤ × ℤ → ℂ) (hs : ∀ x, s x = 1 ∨ s x = -1) :
    ¬ ∀ a : Fin 4, ∀ γ ∈ Γ, finiteVolumeBBFColourTwist p θ a γ = s γ := by
  intro h
  obtain ⟨γ, hγ, hne⟩ := hp
  exact hne (finiteVolumeBBF_fermiPhase_eq_of_colourTwist_eq_sign p θ Γ s hs h γ hγ)

/-! ## Statement

* Source: the twist `χ` of the periodized chart
  (`finiteVolumeBBFPhysicalInput_hasSum_at_pivot`, the
  boundary character `θ` and the momentum grid `𝒫_N(θ)` of §5.5.2 [`sec:finite-volume-sources`]).
* Lean: `finiteVolumeBBFColourTwist_eq_sign_iff` (iff),
  `finiteVolumeBBF_fermiPhase_eq_of_colourTwist_eq_sign` (necessary condition
  `e^{i(p₀−p₁)·γ} = 1` on `Γ`), `finiteVolumeBBFColourTwist_ne_sign_of_fermiPhase`
  (obstruction for every `θ`).
* Premises: `s` is `±1`-valued; nothing else. No reference-model input.
-/

end TiltedIsing.Impl.RG
