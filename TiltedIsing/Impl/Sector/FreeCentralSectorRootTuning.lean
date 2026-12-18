-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorGridSign

import TiltedIsing.Impl.Transfer.FreeWeightRootClassification

/-! # A liquid specialization with a specified singular parity twist -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

noncomputable section

private theorem freeSectorMomentumCharacter_neg (T : RGTorusShape) (p : ℝ × ℝ) :
    freeSectorMomentumCharacter T (-p) = (freeSectorMomentumCharacter T p)⁻¹ := by
  simp only [← freeSectorPeriodCharacter_momentumPoint, ← freeSectorPeriodHom_apply]
  rw [show freeSectorMomentumPoint (-p) = (freeSectorMomentumPoint p)⁻¹ from
    Prod.ext (Circle.exp_neg _) (Circle.exp_neg _), map_inv]

/-- The only twists with zero Fourier product are the restrictions of the
two free nodes to the period lattice. -/
theorem freeSectorGridProduct_eq_zero_iff (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (θ : Circle × Circle) :
    (∏ z ∈ freeSectorCharacterGrid T θ, freeSectorGridSymbol ρ z) = 0 ↔
      θ = freeSectorMomentumCharacter T (freeFermiMomentum ρ) ∨
      θ = freeSectorMomentumCharacter T (-freeFermiMomentum ρ) := by
  constructor
  · intro hz
    obtain ⟨z, hmem, hzero⟩ := Finset.prod_eq_zero_iff.mp hz
    let k := freeSectorPrincipalAngles z
    have hk' := freeSectorPrincipalAngles_mem z
    have hk : k ∈ momentumSquare := ⟨⟨hk'.1.1.le, hk'.1.2⟩, ⟨hk'.2.1.le, hk'.2.2⟩⟩
    have hz' : freeSectorMomentumPoint k = z := freeSectorMomentumPoint_principalAngles z
    rw [← hz', freeSectorGridSymbol_momentumPoint] at hzero
    have hθ := mem_freeSectorCharacterGrid.mp hmem
    rw [← hz', freeSectorPeriodCharacter_momentumPoint] at hθ
    rcases (Transfer.freeDispersion_zero_iff ρ k hk).mp hzero with h | h
    · exact Or.inl (h ▸ hθ.symm)
    · exact Or.inr (h ▸ hθ.symm)
  · intro h
    rcases h with h | h <;> rw [h]
    · exact freeSectorGridProduct_eq_zero_of_singular T ρ _
        (Transfer.freeDispersion_prescribed_zeros ρ).1
    · exact freeSectorGridProduct_eq_zero_of_singular T ρ _
        (Transfer.freeDispersion_prescribed_zeros ρ).2

/-- Statement — auxiliary for the signed assembly in the proof of Lemma 5.41 [`lem:free-central-sector`].
For a fixed shape bound and all sufficiently large tori, each real parity
twist can be made the unique singular twist by choosing interior weights.
The phase-corrected momentum lies in the open Fermi-momentum triangle,
so the weights come from a density in the actual open simplex. -/
theorem freeSector_exists_density_with_unique_singular_twist (H : ℝ) :
    ∃ N₀ : ℕ, ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
      ∀ θ : Circle × Circle, θ⁻¹ = θ →
        ∃ ρ : OpenDensitySimplex, ∀ ξ : Circle × Circle,
          (∏ z ∈ freeSectorCharacterGrid T ξ, freeSectorGridSymbol ρ z) = 0 ↔ ξ = θ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (12 * H)
  refine ⟨N₀, ?_⟩
  intro T hN hshape θ hθ
  let p : ℝ × ℝ := (2 * Real.pi / 3, -(2 * Real.pi / 3))
  let k := freeSectorCharacterMode T θ p
  have hscale : (N₀ : ℝ) ≤ (T.scale : ℝ) := by exact_mod_cast hN
  have hn : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hsmall : ‖k - p‖ < Real.pi / 6 :=
    (freeSectorCharacterMode_sub_norm_le T H hshape θ p).trans_lt
      ((div_lt_iff₀ hn).mpr (by nlinarith [Real.pi_pos, hN₀.trans_le hscale]))
  have h₁ : |k.1 - p.1| < Real.pi / 6 := by
    simpa only [Prod.fst_sub, Real.norm_eq_abs] using (norm_fst_le (k - p)).trans_lt hsmall
  have h₂ : |k.2 - p.2| < Real.pi / 6 := by
    simpa only [Prod.snd_sub, Real.norm_eq_abs] using (norm_snd_le (k - p)).trans_lt hsmall
  have hk₁ : k.1 < Real.pi := by
    have h := (abs_lt.mp h₁).2
    dsimp [p] at h
    linarith [Real.pi_pos]
  have hk₂ : -Real.pi < k.2 := by
    have h := (abs_lt.mp h₂).1
    dsimp [p] at h
    linarith [Real.pi_pos]
  have hk₁₂ : Real.pi < k.1 - k.2 := by
    have ha := (abs_lt.mp h₁).1
    have hb := (abs_lt.mp h₂).2
    dsimp [p] at ha hb
    linarith
  let s : Fin 3 → ℝ := ![(k.1 - k.2 - Real.pi) / Real.pi,
    (Real.pi + k.2) / Real.pi, (Real.pi - k.1) / Real.pi]
  have hs (i : Fin 3) : 0 < s i := by
    fin_cases i
    · exact div_pos (sub_pos.mpr hk₁₂) Real.pi_pos
    · exact div_pos (by linarith) Real.pi_pos
    · exact div_pos (sub_pos.mpr hk₁) Real.pi_pos
  have hsum : ∑ i, s i = 1 := by
    rw [Fin.sum_univ_three]
    dsimp [s]
    field_simp [Real.pi_ne_zero]
    ring
  let ρ : OpenDensitySimplex := ⟨s, hs, hsum⟩
  have hp : freeFermiMomentum ρ = k := by
    apply Prod.ext
    · change Real.pi * (1 - (Real.pi - k.1) / Real.pi) = k.1
      field_simp [Real.pi_ne_zero]
      ring
    · change -Real.pi * (1 - (Real.pi + k.2) / Real.pi) = k.2
      field_simp [Real.pi_ne_zero]
      ring
  refine ⟨ρ, fun ξ => ?_⟩
  rw [freeSectorGridProduct_eq_zero_iff, hp, freeSectorMomentumCharacter_neg,
    show freeSectorMomentumCharacter T k = θ from freeSectorCharacterMode_spec T θ p, hθ,
    or_self]

end

end TiltedIsing.Impl.RG

end
