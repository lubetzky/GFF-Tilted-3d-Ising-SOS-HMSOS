-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import all TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusNeutral
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import Mathlib.Tactic

/-! # The free step preserves conserving support

The free step `F = partialWick C ∘ substitute` commutes with the translation automorphism
`nativeOrdinaryTranslate` (the charge automorphism of the generators commutes with `substitute`
and with `partialWick`, `O4ReferenceSourceCharge`, repository), hence maps a vector all of whose
nonzero coordinates are conserving `φ`-block monomials to a vector with the same property
(`freeStep_consSupported`). This is what lets the Haar-restored words of the staged terms be
contracted before restoration (`SelectedFiniteWindowTransferWord`,
`finiteWindowTransferWord_coord_eq_area_mul_pinned`). -/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The free step commutes with the translation automorphism (PROVEN). -/
theorem nativeOrdinaryTranslate_freeStep (c L T : ℝ) (z : ℝ × ℝ) (C : Fin (irDim c L) → ℂ)
    (X : Alg (irDim c L)) :
    Packet7R1.nativeOrdinaryTranslate c L T z (partialWick C (substitute X)) =
      partialWick C (substitute (Packet7R1.nativeOrdinaryTranslate c L T z X)) := by
  unfold Packet7R1.nativeOrdinaryTranslate Packet7R1.translationWeights
  rw [charge_partialWick _ (fun _ => Packet7R1.translationPhase_ne_zero _ _ _), charge_substitute]

/-- A vector all of whose nonzero coordinates are conserving `φ`-block monomials. -/
def ConsSupported (c L T : ℝ) (x : Alg (irDim c L)) : Prop :=
  ∀ u : Finset (Fin (4 * irDim c L)), (basis _).coord u x ≠ 0 →
    (∀ i ∈ u, InPhiBlock i) ∧
      ∀ z : ℝ × ℝ, (∏ l ∈ u, Packet7R1.nativeCenteredRetainedTranslation c L T z l) = 1

/-- On the `φ`-block, the centered retained translation is the translation weight (PROVEN). -/
private theorem centered_eq_translationWeights (c L T : ℝ) (z : ℝ × ℝ) (l : Fin (4 * irDim c L))
    (hl : InPhiBlock l) :
    Packet7R1.nativeCenteredRetainedTranslation c L T z l =
      Packet7R1.translationWeights c L T z l := by
  obtain ⟨a, p, rfl⟩ | ⟨a, p, rfl⟩ := phi_or_xi l
  · rw [Packet7R1.nativeCenteredRetainedTranslation_phiIdx, Packet7R1.translationWeights,
      chargeWeight_phi]
    cases p
    · simp [Packet7R1.translationPhase, ← Complex.exp_neg,
        referenceDensityTorusRawFourierPhase]
      ring_nf
    · rfl
  · exact (notInPhi a p hl).elim

/-- A conserving-supported vector is invariant under all translations (PROVEN). -/
theorem consSupported_translate_eq (c L T : ℝ) (x : Alg (irDim c L)) (hx : ConsSupported c L T x)
    (z : ℝ × ℝ) : Packet7R1.nativeOrdinaryTranslate c L T z x = x := by
  refine (basis _).ext_elem fun u => ?_
  unfold Packet7R1.nativeOrdinaryTranslate
  rw [repr_torus]
  by_cases h : (basis _).repr x u = 0
  · rw [h, mul_zero]
  · obtain ⟨hphi, hcons⟩ := hx u h
    have hprod : (∏ i ∈ u, Packet7R1.translationWeights c L T z i) = 1 := by
      rw [← hcons z]
      exact Finset.prod_congr rfl fun i hi => (centered_eq_translationWeights c L T z i (hphi i hi)).symm
    rw [hprod, one_mul]

/-- The coordinates of `partialWick g y` vanish off the `φ`-block (PROVEN). -/
theorem partialWick_coord_phi {m : ℕ} (g : Fin m → ℂ) (y : Alg m) (u : Finset (Fin (4 * m)))
    (h : (basis m).coord u (partialWick g y) ≠ 0) : ∀ i ∈ u, InPhiBlock i := by
  classical
  have hy : partialWick g y = ∑ S : Finset (Fin (4 * m)),
      (basis m).repr y S • partialWick g (basis m S) := by
    conv_lhs => rw [← (basis m).sum_repr y]
    rw [map_sum]
    exact Finset.sum_congr rfl fun S _ => by rw [map_smul]
  rw [hy, map_sum] at h
  obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [map_smul, smul_eq_mul, ne_eq, mul_eq_zero, not_or] at hS
  have h2 := hS.2
  rw [partialWick, Module.Basis.constr_basis] at h2
  by_cases hc : XiPairClosed S
  · rw [if_pos hc, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul] at h2
    by_cases hu : S.filter InPhiBlock = u
    · intro i hi
      rw [← hu] at hi
      exact (Finset.mem_filter.1 hi).2
    · exfalso
      apply h2
      rw [if_neg hu, mul_zero]
  · rw [if_neg hc] at h2
    simp at h2

/-- **The free step preserves conserving support** (PROVEN): if every nonzero coordinate of `x`
is a conserving `φ`-block monomial, so is every nonzero coordinate of `F x`,
`F = partialWick C ∘ substitute`. -/
theorem freeStep_consSupported (c L T : ℝ) (C : Fin (irDim c L) → ℂ) (x : Alg (irDim c L))
    (hx : ConsSupported c L T x) : ConsSupported c L T (partialWick C (substitute x)) := by
  intro u hu
  have hphi := partialWick_coord_phi C (substitute x) u hu
  refine ⟨hphi, ?_⟩
  exact Packet7R1.nativeOrdinaryTranslate_neutral_of_coord_ne_zero c L T _
    (fun z => by rw [nativeOrdinaryTranslate_freeStep, consSupported_translate_eq c L T x hx z])
    u hphi hu

/-- **The free step preserves the translation character of a monomial** (PROVEN): if the
coordinate `S` of `F e_u` is nonzero, `u, S` monomials of the `φ`-block, then the products of the
centered translation characters of `S` and `u` coincide, for every translation. -/
theorem freeStep_basis_coord_char (c L T : ℝ) (C : Fin (irDim c L) → ℂ)
    (u S : Finset (Fin (4 * irDim c L))) (hu : ∀ i ∈ u, InPhiBlock i)
    (hS : ∀ i ∈ S, InPhiBlock i)
    (h : (basis _).coord S (partialWick C (substitute (basis _ u))) ≠ 0) (z : ℝ × ℝ) :
    (∏ l ∈ S, Packet7R1.nativeCenteredRetainedTranslation c L T z l) =
      ∏ l ∈ u, Packet7R1.nativeCenteredRetainedTranslation c L T z l := by
  have h1 := nativeOrdinaryTranslate_freeStep c L T z C (basis _ u)
  have h2 : Packet7R1.nativeOrdinaryTranslate c L T z (basis _ u) =
      (∏ i ∈ u, Packet7R1.translationWeights c L T z i) • basis _ u := by
    unfold Packet7R1.nativeOrdinaryTranslate
    exact torus_basis _ u
  rw [h2, map_smul, map_smul] at h1
  have h3 := congrArg ((basis _).coord S) h1
  unfold Packet7R1.nativeOrdinaryTranslate at h3
  simp only [Module.Basis.coord_apply] at h3 h
  rw [repr_torus, map_smul, Finsupp.smul_apply, smul_eq_mul] at h3
  have h4 : (∏ i ∈ S, Packet7R1.translationWeights c L T z i) =
      ∏ i ∈ u, Packet7R1.translationWeights c L T z i :=
    mul_right_cancel₀ h h3
  rw [Finset.prod_congr rfl fun i hi => centered_eq_translationWeights c L T z i (hS i hi),
    Finset.prod_congr rfl fun i hi => centered_eq_translationWeights c L T z i (hu i hi)]
  exact h4

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
