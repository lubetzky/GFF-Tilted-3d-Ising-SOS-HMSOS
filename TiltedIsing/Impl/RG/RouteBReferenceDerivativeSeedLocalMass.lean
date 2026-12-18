-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionKineticAtoms
public import TiltedIsing.Impl.Reference.PlaneContactsNeutral
public import TiltedIsing.Impl.Reference.PositionShellAssembly
import all TiltedIsing.Impl.Reference.PositionKineticAtoms
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedMeasure
public import TiltedIsing.Impl.Reference.PositionPlaneComparison
import Mathlib.Tactic

/-! # The finite kinetic block in the derivative-labelled UV seed -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

private theorem seedKineticContact_zero_of_not_label
    (D : AdaptedInfraredCutoffData) (g : ℂ) (l : NativePositionLocalLabel 0)
    (hl : ∀ p : Bool × Fin 2, l ≠ nativePositionKineticLabel p.1 p.2) :
    nativePositionKineticContacts D g 0 0 l = 0 := by
  rcases l with ⟨β, _ | ⟨field, axis⟩⟩ | β
  · rfl
  · change (if field = 1 ∧ β = nativePositionLocalPairColors (β 0).1 then _ else 0) = 0
    rw [ite_eq_right_iff]
    rintro ⟨rfl, hβ⟩
    exact (hl ((β 0).1, axis) (by simp only [nativePositionKineticLabel, ← hβ]; rfl)).elim
  · rfl

/-- The only nonzero local atoms in the ordinary derivative seed are
chirality pairs, so these rows are flavour neutral or zero. -/
theorem packet9RouteB_derivativeSeedLocalAtoms_neutral
    (D : AdaptedInfraredCutoffData) (g : ℂ) (l : NativePositionLocalLabel 0) :
    PlaneFlavourNeutral D (nativePositionLocalWordLabels.colors 0 l) ∨
      (VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l) :
        VectorMeasure ((Fin (nativePositionLocalWordLabels.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ) = 0 := by
  classical
  by_cases h : ∃ p : Bool × Fin 2, l = nativePositionKineticLabel p.1 p.2
  · obtain ⟨⟨χ, a⟩, rfl⟩ := h
    exact Or.inl (planeFlavourNeutral_localPairColors D χ)
  · push Not at h
    exact Or.inr (by simp [seedKineticContact_zero_of_not_label D g l h])

/-- The plane mass of the four signed kinetic Diracs at depth zero.
Their positions coincide, so the spatial factor is one at every price. -/
theorem packet9RouteB_derivativeSeedLocalAtoms_planeMass
    (D : AdaptedInfraredCutoffData) (g : ℂ) (κ ρ : ℝ) :
    let L := nativePositionLocalWordLabels
    nativeJetPlaneFamilyMass (m := 0) (L.degree 0) κ ρ 1 1 (L.directions 0)
      (fun l => VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l)) =
      4 * ENNReal.ofReal (ρ^2) * ‖(nativeDivisor D g 0)⁻¹ * nativeStepRatio D g 0‖ₑ := by
  classical
  intro L
  unfold nativeJetPlaneFamilyMass
  simp only [Real.sqrt_one, one_pow, mul_one, div_one, one_smul]
  let S : Finset (NativePositionLocalLabel 0) :=
    Finset.univ.image (fun p : Bool × Fin 2 => nativePositionKineticLabel p.1 p.2)
  let m (l : NativePositionLocalLabel 0) :=
    ENNReal.ofReal (ρ^L.degree 0 l) *
      (∫⁻ x : (Fin (L.degree 0 l) ⊕ Fin 0) → ℝ × ℝ, referencePlanar_steinerWeight κ x
        ∂(VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l)).variation)
  change (∑' l, m l) = _
  have hRead (l : NativePositionLocalLabel 0) :
      m l = ENNReal.ofReal (ρ^L.degree 0 l) * ‖nativePositionKineticContacts D g 0 0 l‖ₑ := by
    letI : Nonempty (Fin (L.degree 0 l) ⊕ Fin 0) := ⟨.inl ⟨0,L.positive 0 l⟩⟩
    have hzero : referencePlanar_steinerWeight κ
        (0 : (Fin (L.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) = 1 := steinerWeight_zero_positions κ
    unfold m
    rw [VectorMeasure.variation_dirac, lintegral_smul_measure,
      lintegral_dirac' _ (referencePlanar_steinerWeight_measurable κ),
      hzero, smul_eq_mul, mul_one, enorm_neg]
  rw [tsum_fintype, ← Finset.sum_subset (Finset.subset_univ S), Finset.sum_image
    (fun _ _ _ _ h => kineticLabel_injective h)]
  · have hk (p : Bool × Fin 2) : m (nativePositionKineticLabel p.1 p.2) =
        ENNReal.ofReal (ρ^2) * ‖(nativeDivisor D g 0)⁻¹ * nativeStepRatio D g 0‖ₑ := by
      rcases p with ⟨χ,a⟩
      rw [hRead]
      change ENNReal.ofReal (ρ^2) *
        ‖(if (1 : Fin 2) = 1 ∧ nativePositionLocalPairColors χ =
          nativePositionLocalPairColors (nativePositionLocalPairColors χ 0).1
          then _ else 0)‖ₑ = _
      rw [if_pos (show (1 : Fin 2) = 1 ∧ nativePositionLocalPairColors χ =
        nativePositionLocalPairColors (nativePositionLocalPairColors χ 0).1 from ⟨rfl,rfl⟩)]
      by_cases h : a = 0
      · simp [h]
      · simp only [if_neg h]
        split <;> simp [← ofReal_norm, norm_mul]
    simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, Nat.reduceMul, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]
  · intro l _ hl
    rw [hRead, seedKineticContact_zero_of_not_label D g l
      (fun p hp => hl (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,hp.symm⟩)),
      enorm_zero, mul_zero]

end TiltedIsing.Impl.Reference.Packet7R1
