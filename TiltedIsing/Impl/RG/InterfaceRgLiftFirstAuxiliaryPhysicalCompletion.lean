-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryTorusPolynomial
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliarySignedImageMass
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorInactiveSum
import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryImageMass

/-! # Revised matchingwise RG completion and physical image mass -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
local notation "S" => U.sectorEquiv s

/-- Read the revised signed fixed-matching coefficient on an RG torus.
A vertically frozen auxiliary sector uses the reference-mark gas. -/
def auxiliaryLiftFirstRgSectorCoefficient
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (T : RGTorusShape) (hperiod : rgPeriodLattice T.basis = diagonalLattice (S).n (S).Θ₁ (S).Θ₂)
    (P : RGTorusPattern T) : ℝ :=
  let Q := hmsosRgPattern T (S).n (S).Θ₁ (S).Θ₂ hperiod P.val
  if AuxiliarySectorVerticalActive S then
    auxiliaryLiftFirstActiveTileCoefficient U s β L hL R hR t Q
  else auxiliaryReferenceTileCoefficient U s t Q

-- Statement (Proposition 4.15 [`prop:interface-perturbed-positive-completion`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]; §6.5.1 [`sec:interface-rooting`]).
-- The temperature threshold precedes every sector, torus basis and window
-- scale. The exact connected-pattern completion on each matching is the
-- positive primitive history sum, including frozen reference-mark sectors.
theorem interfaceLiftFirstAuxiliaryPrimitive_eq_rgCompletion :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (s : U.family.Sector)
      (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
      (T : RGTorusShape)
      (hperiod : rgPeriodLattice T.basis =
        diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂),
      let S' := U.sectorEquiv s
      interfacePerturbedPositivePrimitiveCompletion U s t =
        ENNReal.ofReal (rgTorusPatternCompletion
          (auxiliaryLiftFirstRgSectorCoefficient U s t β L hL R hR T hperiod)
          (interfaceRgMatchingEdges T S'.n S'.Θ₁ S'.Θ₂ hperiod S'.matching)) := by
  obtain ⟨t₀, ht₀⟩ := interfaceLiftFirstAuxiliaryPrimitive_eq_rgTileSum_of_active U
  refine ⟨max t₀ U.threshold, ?_⟩
  intro t ht s β L hL R hR T hperiod S'
  unfold auxiliaryLiftFirstRgSectorCoefficient
  by_cases h : AuxiliarySectorVerticalActive (U.sectorEquiv s)
  · simp only [if_pos h]
    exact ht₀ t ((le_max_left _ _).trans ht) s h β L hL R hR T hperiod
  · simp only [if_neg h]
    exact interfaceAuxiliaryPrimitive_eq_rgReferenceSum_of_noVertical U s t
      ((le_max_right _ _).trans ht) (Nat.eq_zero_of_not_pos h) T hperiod

-- Statement (Definition 4.3 [`def:rg-admissible`]; Step 1 of the proof of Proposition 4.15 [`st:interface-completion-bounds`]).
-- The real completion is strictly positive on every auxiliary matching
-- at sufficiently large inverse temperature, by the empty-history contribution.
theorem interfaceLiftFirstRgSectorCompletion_pos :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (s : U.family.Sector)
      (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
      (T : RGTorusShape)
      (hperiod : rgPeriodLattice T.basis =
        diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂),
      let S' := U.sectorEquiv s
      0 < rgTorusPatternCompletion
        (auxiliaryLiftFirstRgSectorCoefficient U s t β L hL R hR T hperiod)
        (interfaceRgMatchingEdges T S'.n S'.Θ₁ S'.Θ₂ hperiod S'.matching) := by
  obtain ⟨t₀, ht₀⟩ := interfaceLiftFirstAuxiliaryPrimitive_eq_rgCompletion U
  refine ⟨t₀, ?_⟩
  intro t ht s β L hL R hR T hperiod S'
  apply ENNReal.ofReal_pos.mp
  rw [← ht₀ t ht s β L hL R hR T hperiod]
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
    (interfacePerturbedPositivePrimitiveCompletion_reference_le U s t)

-- Statement (Proposition 4.15 [`prop:interface-perturbed-positive-completion`]; §6.5.1 [`sec:interface-rooting`]).
-- The physical image mass on every prescribed matching is the revised
-- matchingwise RG completion. The torus basis represents the same
-- diagonal period lattice, and the threshold is uniform in that basis.
theorem interfaceImageMass_eq_liftFirstRgSectorCompletion :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n a b)
      (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
      (T : RGTorusShape),
      let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M.val)
      let S' := U.sectorEquiv s
      ∀ (hperiod : rgPeriodLattice T.basis = diagonalLattice S'.n S'.Θ₁ S'.Θ₂),
        interfaceImageMass U t hn M =
          ENNReal.ofReal (rgTorusPatternCompletion
            (auxiliaryLiftFirstRgSectorCoefficient U s t β L hL R hR T hperiod)
            (interfaceRgMatchingEdges T S'.n S'.Θ₁ S'.Θ₂ hperiod S'.matching)) := by
  obtain ⟨t₀, ht₀⟩ := interfaceLiftFirstAuxiliaryPrimitive_eq_rgCompletion U
  refine ⟨t₀, ?_⟩
  intro t ht n a b hn M β L hL R hR T s S' hperiod
  have hp : interfaceLiftFirstPrimitiveIn U s t
      (cylFaces (auxiliaryPeriodMap S') (auxiliaryReference S')) = interfaceImageMass U t hn M :=
    interfaceLiftFirstPrimitiveIn_reference_eq_imageMass U t hn M
  rw [interfaceLiftFirstPrimitiveIn_reference_eq] at hp
  exact hp.symm.trans (ht₀ t ht s β L hL R hR T hperiod)

end
end TiltedIsing.Impl.RG
