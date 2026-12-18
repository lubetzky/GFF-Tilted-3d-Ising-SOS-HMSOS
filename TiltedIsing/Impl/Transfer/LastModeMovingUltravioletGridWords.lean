-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSiteFields
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletImage
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRoots

/-! # Spatial words of the actual positive-degree ultraviolet logarithm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Removing the ultraviolet scalar leaves exactly the nonempty site
words on the full shifted grid. Their coefficients are the signed
moving BBF coordinates of the same logarithm, available order by order
from `ultravioletLogCoefficient_eq_selectedBBF`
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.ultravioletGridLogCoefficient_eq_siteWords
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (c : ℝ)
    {d m : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (r : ℕ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let volume : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let n : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let f := lastModeFourierNormalization T
    let rB := c / Real.sqrt cut.cutoff.d.1
    let rW := c * Real.sqrt cut.cutoff.d.1
    let moment := firstSourceExternalMomentSeries
      (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T S.family S.member y))
      (witnessSpatialInteraction D β ξ hT cut y c out)
    let W := firstSourceOrdinaryLogCoefficient moment r
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let b j := (out j).2
    let scale j := if b j then volume * (f * (n⁻¹ * (rB : ℂ)⁻¹))
      else volume⁻¹ * (f⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out grid p)
      (W - grassmannScalarPart d W • 1) =
      ∑ U ∈ (Finset.univ : Finset (Finset (Fin (2 * d)))).erase ∅,
        let e := U.orderEmbOfFin rfl
        ((monomialBasis d).coord U W * ∏ i, scale (e i)) •
          ∑ w : Fin U.card → Fin 2, ExteriorAlgebra.ιMulti ℂ U.card
            (fun i => finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
              (if b (e i) then jetBlackLabel (w i) else jetWhiteLabel (w i))
              JetMultiIndex.zero (x (e i))) := by
  intro Γ τ volume n f rB rW moment W x b scale
  let coeff (U : Finset (Fin (2 * d))) := (monomialBasis d).coord U W • monomialBasis d U
  have hrepr : ∑ U, coeff U = W := (monomialBasis d).sum_repr W
  have hsplit := Finset.sum_erase_add (s := Finset.univ) coeff
    (Finset.mem_univ (∅ : Finset (Fin (2 * d))))
  rw [hrepr, ← eq_sub_iff_add_eq] at hsplit
  have hempty : coeff ∅ = grassmannScalarPart d W • 1 := by
    change (monomialBasis d).coord ∅ W • monomialBasis d ∅ = _
    rw [monomialBasis_empty]
    rfl
  rw [← hempty, ← hsplit, map_sum]
  apply Finset.sum_congr rfl
  intro U _
  let e := U.orderEmbOfFin rfl
  have hb : monomialBasis d U =
      ExteriorAlgebra.ιMulti ℂ U.card (fun i => (Pi.single (e i) 1 : GeneratorSpace d)) := by
    rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ (rfl : U.card = U.card)]
    simp only [← Pi.basisFun_apply]
    rfl
  change ExteriorAlgebra.map _ ((monomialBasis d).coord U W • monomialBasis d U) = _
  rw [map_smul, hb, lastModeSpatialGridMap_word y rB rW out grid p e, smul_smul]

end TiltedIsing.Impl.Transfer
