-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedReadoutMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualSectionCoordinates
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualSectionCoordinates

/-! # Ordered coefficients of the successive planar logarithm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge PowerSeries Transfer Weak51
open scoped Classical Matrix FirstSourceGaussianBanach

private theorem uvFieldPlanarSection_taggedColor_perm
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    (e : JetKernelOneStepColorDatum (r+1)) (U : ℕ → Raw) (k n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → Pt) (σ : Equiv.Perm (Fin n)) :
    physicalT3NativeUVPlanarTaggedColor g e U k n (a ∘ σ) (x ∘ σ) =
      (σ.sign : ℂ) * physicalT3NativeUVPlanarTaggedColor g e U k n a x := by
  unfold physicalT3NativeUVPlanarTaggedColor
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  unfold sourceRGRawColorContraction
  exact uvResidualSection_rawSector_perm _
    (jetKernelOneStepAlternating_comp _) n a x σ

private theorem uvFieldPlanarSection_test_degreeReadout
    {V : Finset Pt} {m n : ℕ} (ix : Fin m ≃ JetLeg × V) (word : Fin n → JetLeg × V)
    (degrees : Finset ℕ) (hn : n ∈ degrees) (row : ∀ d, (Fin d → JetLeg × V) → ℂ)
    (hAltWord : ∀ v (σ : Equiv.Perm (Fin n)), row n (v ∘ σ) = (σ.sign : ℂ) * row n v) :
    let L := ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix))
    uvFieldSectionCoefficientTest word (L
      (∑ d ∈ degrees, (d.factorial : ℂ)⁻¹ •
        ∑ α : Fin d → JetLeg, ∑ x : Fin d → V, row d (fun j => (α j, x j)) •
          ExteriorAlgebra.ιMulti ℂ d (fun j => vacuumPlanarSpatial_jetGenerator ix (α j, x j)))) =
      row n word := by
  intro L
  have hSum (d : ℕ) :
      (∑ α : Fin d → JetLeg, ∑ x : Fin d → V,
        row d (fun l => (α l, x l)) • ExteriorAlgebra.ιMulti ℂ d
          (fun l => (Pi.single (α l, x l) (1 : ℂ) : (JetLeg × V) → ℂ))) =
        ∑ v : Fin d → JetLeg × V, row d v • ExteriorAlgebra.ιMulti ℂ d
          (fun l => (Pi.single (v l) (1 : ℂ) : (JetLeg × V) → ℂ)) := by
    let e := Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => JetLeg) (fun _ => ↥V)
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    rfl

  simp only [map_smul, map_sum, ExteriorAlgebra.map_apply_ιMulti,
    uvResidualSection_restrictGenerator, L, Function.comp_def]
  have hRead := uvFieldSectionCoefficientTest_degreeSum word degrees hn row hAltWord
  simp only [map_sum, map_smul] at hRead
  refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) hRead
  have hTest := congrArg (uvFieldSectionCoefficientTest word) (hSum d)
  simp only [map_sum, map_smul] at hTest
  exact congrArg (fun z : ℂ => (d.factorial : ℂ)⁻¹ • z) hTest

/-- Extract one ordered site-and-jet coefficient of the successive planar
logarithm. This keeps the primitive and correction orders independent and
uses the exterior factorial only to invert the signed word readout. -/
theorem physicalT3_masked_uvFieldPlanarSectionOrder_coordinate_eq_logTest
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (fits : FirstTreeCanonicalInput → Prop) (V : Finset Pt) {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (r k cut n : ℕ) (hcut : Fintype.card (JetLeg × V) ≤ 2*cut)
    (hn : n ∈ Finset.Icc 2 ((r+1)*(2*cut))) (word : Fin n → JetLeg × V) :
    let O := P.O i y
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let K := physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites fits
    let U (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K j) []
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let A := PowerSeries.mk (fun j => vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (K j))
    let M := PowerSeries.mk (fun j => PowerSeries.mk (fun l =>
      ((j.factorial : ℂ)⁻¹) • finiteVolumeShellMoment C LinearMap.id LinearMap.id (coeff l (A^j))))
    ((r+1).factorial : ℂ)⁻¹ * (∑' e : JetKernelOneStepColorDatum (r+1),
      physicalT3NativeUVPlanarTaggedColor g e U k n (fun j => (word j).1) (fun j => (word j).2.val)) =
      uvFieldSectionCoefficientTest word
        (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix))
          (vacuumPlanarSpatial_positivePart m (coeff k (firstSourceOrdinaryLogCoefficient M (r+1))))) := by
  intro O g K U C A M
  let L := ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix))
  let row (d : ℕ) (v : Fin d → JetLeg × V) :=
    ∑' e : JetKernelOneStepColorDatum (r+1), physicalT3NativeUVPlanarTaggedColor g e U k d
      (fun j => (v j).1) (fun j => (v j).2.val)
  have hAlt (v : Fin n → JetLeg × V) (σ : Equiv.Perm (Fin n)) :
      row n (v ∘ σ) = (σ.sign : ℂ) * row n v := by
    simp only [row, ← tsum_mul_left]
    apply tsum_congr
    intro e
    have he := uvFieldPlanarSection_taggedColor_perm g e U k n
      (fun j => (v j).1) (fun j => (v j).2.val) σ
    rw [show (fun j => (v j).1) ∘ σ = (fun j => (v (σ j)).1) from rfl,
      show (fun j => (v j).2.val) ∘ σ = (fun j => (v (σ j)).2.val) from rfl] at he
    exact he
  let test := (uvFieldSectionCoefficientTest word).comp L.toLinearMap
  have hRead := physicalT3_masked_nativeUVPlanarPrimitiveLog_eq_retainedDegreeReadout_of_card
    Q P i y sites fits V ix LinearMap.id r k cut hcut
  simp only [Function.comp_apply, LinearMap.id_apply] at hRead
  change ((r+1).factorial : ℂ)⁻¹ * row n word =
    test (vacuumPlanarSpatial_positivePart m (coeff k (firstSourceOrdinaryLogCoefficient M (r+1))))
  rw [hRead]
  simp only [test, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_smul, smul_eq_mul]
  exact congrArg (fun z : ℂ => ((r+1).factorial : ℂ)⁻¹ * z)
    (uvFieldPlanarSection_test_degreeReadout ix word _ hn row hAlt).symm

end TiltedIsing.Impl.RG.Packet3
