-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVPositionWick
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoupling
import Mathlib.Tactic

/-! # Simultaneous Fourier tests of surviving fields

Each finite labelled test list is a linear substitution of the
common Fourier generator space. Repeated modes contribute to every
requested probe slot through the same substitution.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Coordinate of a coloured basis generator in the exterior carrier. -/
@[expose] def referenceUV_fieldGeneratorIndex {m : ℕ} (black : Bool) (i : Fin m) : Fin (2*m) :=
  if black then i.castLE (by omega) else ⟨m+i.val, by omega⟩

private theorem referenceUV_colourCombination_read {m : ℕ}
    (b c : Bool) (a : Fin m → ℂ) (i : Fin m) :
    (∑ j, a j • (if b then blackVector j else whiteVector j : GeneratorSpace m))
        (referenceUV_fieldGeneratorIndex c i) =
      if c = b then a i else 0 := by
  classical
  have h₀ (i j : Fin m) :
      (⟨m+i.val, by omega⟩ : Fin (2*m)) ≠ j.castLE (by omega) := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castLE] at this
    omega
  have h₁ (i j : Fin m) :
      (⟨m+i.val, by omega⟩ : Fin (2*m)) = ⟨m+j.val, by omega⟩ ↔ i = j := by
    simp [Fin.ext_iff]
  cases b <;> cases c <;>
    simp [referenceUV_fieldGeneratorIndex, blackVector, whiteVector, Pi.single_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h₀, Ne.symm (h₀ _ _), h₁]

/-- The actual spatial mode vector of one position generator. The
white vector uses the opposite phase in the density convention. -/
@[expose] noncomputable def referenceUV_positionFieldVector
    (L : ℝ) (hL : 0 < L) (M : ℕ) (ω black : Bool) (x : ℝ × ℝ) :
    GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) :=
  ∑ k, referenceUV_positionProbe L hL M ω (if black then x else -x) k •
    (if black then blackVector k else whiteVector k)

/-- A finite list of labelled Fourier tests shares one linear map on the
common carrier. Its coordinates are rescaled by the field factor L². -/
@[expose] noncomputable def referenceUV_fourierTestMap
    (L : ℝ) (hL : 0 < L) (M : ℕ) {f d : ℕ}
    (α : Fin f → Bool × Bool) (k : Fin f → ReferenceDensityRetainedMode L hL M)
    (e : Fin f → GeneratorSpace d) :
    GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d :=
  ∑ j, (LinearMap.proj (referenceUV_fieldGeneratorIndex (α j).2
    (referenceDensityTorusFieldModeEquiv L hL M ((α j).1,k j)))).smulRight ((L : ℂ)^2 • e j)

/-- The one finite-carrier substitution supplies each requested
position phase, with the fermion chirality and colour enforced. -/
theorem referenceUV_fourierTestMap_positionFieldVector
    (L : ℝ) (hL : 0 < L) (M : ℕ) {f d : ℕ}
    (α : Fin f → Bool × Bool) (k : Fin f → ReferenceDensityRetainedMode L hL M)
    (e : Fin f → GeneratorSpace d) (ω black : Bool) (x : ℝ × ℝ) :
    referenceUV_fourierTestMap L hL M α k e (referenceUV_positionFieldVector L hL M ω black x) =
      ∑ j, (if α j = (ω,black) then Complex.exp
        (referenceDensityTorusRawFourierPhase L (k j).val (if black then x else -x)) else 0) • e j := by
  classical
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  simp only [referenceUV_fourierTestMap, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, referenceUV_positionFieldVector, referenceUV_colourCombination_read,
    referenceUV_positionProbe, referenceDensityTorusDecode, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hω : (α j).1 = ω <;> by_cases hb : (α j).2 = black
  · have hα : α j = (ω,black) := Prod.ext hω hb
    simp only [hα, ite_true, smul_smul]
    congr 1
    have hpow : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ hL'
    rw [mul_comm _ ((L : ℂ)^2), ← mul_assoc, mul_inv_cancel₀ hpow, one_mul]
  · simp [hb, show α j ≠ (ω,black) from fun h => hb (congrArg Prod.snd h)]
  · simp [hω, show α j ≠ (ω,black) from fun h => hω (congrArg Prod.fst h)]
  · simp [hb, show α j ≠ (ω,black) from fun h => hb (congrArg Prod.snd h)]

end TiltedIsing.Impl.RG
