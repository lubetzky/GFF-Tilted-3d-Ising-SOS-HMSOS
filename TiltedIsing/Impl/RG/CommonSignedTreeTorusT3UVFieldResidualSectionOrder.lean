-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVResidualDiagonalOrders

/-! # Tagged compensator orders on a finite plane section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge PowerSeries Transfer Weak51
open scoped Classical Matrix

private theorem uvFieldResidual_constantCoeff_log
    {B : Type*} [Ring B] [Algebra ℂ B] (M : PowerSeries (PowerSeries B)) (k : ℕ) :
    coeff 0 (firstSourceOrdinaryLogCoefficient M k) =
      firstSourceOrdinaryLogCoefficient (PowerSeries.map constantCoeff M) k := by
  unfold firstSourceOrdinaryLogCoefficient
  simp only [coeff_zero_eq_constantCoeff, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [show (PowerSeries.map constantCoeff M - 1)^n =
    PowerSeries.map constantCoeff ((M - 1)^n) by simp, coeff_map]
  rw [← coeff_zero_eq_constantCoeff, coeff_smul]

/-- At primitive order zero the complete tagged section readout at connected
order `r+1` is the quadratic matrix chain with `r` correction lines.
Both factorials are those of the original section readout. -/
theorem physicalT3_uvFieldResidualSectionOrder_eq_bilinearPower
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (window : Finset HexVertex) (V : Finset Pt) {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (r cut : ℕ) (hcut : Fintype.card (JetLeg × V) ≤ 2*cut) (hquad : 2 ≤ 2*cut) :
    let O := P.O i y
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let K := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites window
    let U (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K j) []
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let J := vacuumPlanarSpatial_windowCompensator (sourceFastSetup (P.fast i) y) V ix
    (((r+1).factorial : ℂ)⁻¹) •
        ∑ n ∈ Finset.Icc 2 ((r+1)*(2*cut)),
          (n.factorial : ℂ)⁻¹ •
            ∑ α : Fin n → JetLeg, ∑ x : Fin n → V,
              (∑' e : JetKernelOneStepColorDatum (r+1),
                physicalT3NativeUVPlanarTaggedColor g e U 0 n α (Subtype.val ∘ x)) •
              ExteriorAlgebra.ιMulti ℂ n
                (fun j => vacuumPlanarSpatial_jetGenerator ix (α j, x j)) =
      bilinearForm m (J * (-(C.transpose * J))^r) := by
  intro O g K U C J
  let A := PowerSeries.mk (fun j => vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (K j))
  let M := PowerSeries.mk (fun n => PowerSeries.mk (fun j =>
    ((n.factorial : ℂ)⁻¹) • finiteVolumeShellMoment C LinearMap.id LinearMap.id (coeff j (A^n))))
  let E := (externalCovarianceFunctional C).comp
    (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id :
      GeneratorSpace m →ₗ[ℂ] GeneratorSpace m × GeneratorSpace m)).toLinearMap
  have hRead := physicalT3_nativeUVPlanarPrimitiveLog_eq_retainedDegreeReadout_of_card
    Q P i y sites window V ix LinearMap.id r 0 cut hcut
  dsimp only [Function.comp_apply, LinearMap.id_apply] at hRead
  rw [← hRead]
  change vacuumPlanarSpatial_positivePart m (coeff 0 (firstSourceOrdinaryLogCoefficient M (r+1))) = _
  rw [uvFieldResidual_constantCoeff_log]
  have hScale : O.shell.dStar.val = (sourceFastSetup (P.fast i) y).s0.val :=
    congrArg Subtype.val (P.chart i y).1
  have hA : coeff 0 A = bilinearForm m J := by
    rw [show coeff 0 A = vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (K 0) from coeff_mk _ _]
    change vacuumPlanarSpatial_rawPolynomial V (2*cut) ix
      (JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y.val)).value = _
    rw [hScale]
    change vacuumPlanarSpatial_rawPolynomial V (2*cut) ix
      (JetKernel.localize O.shell.p (sourceFastSetup (P.fast i) y).s0.val
        (coefficientRgCompensatingJet (sourceFastSetup (P.fast i) y).y)).value = _
    rw [vacuumPlanarSpatial_rawPolynomial_eq_quadratic V (2*cut) ix _ hquad]
    · rw [vacuumPlanarSpatial_compensatingJet_polynomial,
        vacuumPlanarSpatial_windowCompensator_bilinearForm]
    · intro n a x hn
      rw [vacuumPlanarSpatial_compensatingJet_eq_localize]
      simp [JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite, hn]
  have hM : PowerSeries.map constantCoeff M = firstSourceExternalMomentSeries E (bilinearForm m J) := by
    ext n
    simp only [M, coeff_map, coeff_mk, firstSourceExternalMomentSeries,
      ← coeff_zero_eq_constantCoeff]
    rw [coeff_zero_eq_constantCoeff, map_pow, ← coeff_zero_eq_constantCoeff, hA]
    rfl
  rw [hM]
  exact PhysicalT3Successor.uvResidualDiagonalSection_connectedOrder_eq_bilinearPower C J r

end TiltedIsing.Impl.RG.Packet3
