-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualRootAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualSectionWords
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualSectionCoordinates

/-! # Read the complete tagged root on a finite planar section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical Matrix

private theorem uvFieldResidual_localize_eq_zero_of_degree_ne_two
    (P : PhysicalDispersionSetup) (p : Fin 2 → ℝ × ℝ) (n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → Pt) (hn : n ≠ 2) :
    (JetKernel.localize p P.s0.val (coefficientRgCompensatingJet P.y)).value n a x = 0 := by
  rw [vacuumPlanarSpatial_compensatingJet_eq_localize]
  simp [JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite, hn]

private theorem uvFieldResidualSection_carry_readout
    (P : PhysicalDispersionSetup) (p : Fin 2 → ℝ × ℝ)
    (V : Finset Pt) {m n : ℕ} (ix : Fin m ≃ JetLeg × V) (word : Fin n → JetLeg × V) :
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let K := JetKernel.localize p P.s0.val (coefficientRgCompensatingJet P.y)
    K.value n (fun j => (word j).1) (fun j => (word j).2.val) =
      uvFieldSectionCoefficientTest word
        (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix))
          (bilinearForm m J)) := by
  intro J K
  by_cases hn : n = 2
  · subst n
    let L := ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix))
    let row (v : Fin 2 → JetLeg × V) := K.value 2 (fun j => (v j).1) (fun j => (v j).2.val)
    have hPoly := vacuumPlanarSpatial_compensatingJet_polynomial P p V
      (vacuumPlanarSpatial_jetGenerator ix)
    rw [← vacuumPlanarSpatial_windowCompensator_bilinearForm P V ix] at hPoly
    have hMap := congrArg L hPoly
    simp only [L, map_smul, map_sum, ExteriorAlgebra.map_apply_ιMulti,
      uvResidualSection_restrictGenerator, Function.comp_def] at hMap
    have hOrder :
        (∑ α : Fin 2 → JetLeg, ∑ x : Fin 2 → V,
          K.value 2 α (fun j => (x j).val) • ExteriorAlgebra.ιMulti ℂ 2
            (fun j => (Pi.single (α j,x j) (1 : ℂ) : (JetLeg × V) → ℂ))) =
        ∑ v : Fin 2 → JetLeg × V, row v • ExteriorAlgebra.ιMulti ℂ 2
          (fun j => (Pi.single (v j) (1 : ℂ) : (JetLeg × V) → ℂ)) := by
      let e := Equiv.arrowProdEquivProdArrow (Fin 2) (fun _ => JetLeg) (fun _ => ↥V)
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      rfl
    have hAlt (v : Fin 2 → JetLeg × V) (σ : Equiv.Perm (Fin 2)) :
        row (v ∘ σ) = (σ.sign : ℂ) * row v :=
      K.antisymmetric 2 (fun j => (v j).1) (fun j => (v j).2.val) σ
    have hRead := uvFieldSectionCoefficientTest_orderedSum word row hAlt
    change row word = uvFieldSectionCoefficientTest word (L (bilinearForm m J))
    rw [← hMap, hOrder]
    exact hRead.symm
  · rw [uvFieldResidual_localize_eq_zero_of_degree_ne_two P p n _ _ hn,
      uvFieldResidualSection_test_bilinearForm_otherDegree ix word hn]

/-- The complete section-restricted root sum, with the carry included once,
is the original ordered coefficient of the absorbed compensator. This
identifies both exterior orderings before any receiving Fourier test. -/
theorem physicalT3_uvPlanarTaggedResidualSection_root_tsum_eq_resolvent_of_memberReserves
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (window : Finset HexVertex) (V : Finset Pt) {m n : ℕ} (ix : Fin m ≃ JetLeg × V)
    (hn : 2 ≤ n) (word : Fin n → JetLeg × V)
    {M : ℝ} (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast i) y) (P.O i y) M) :
    let O := P.O i y
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let K := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites window
    let U (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K j) []
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let J := vacuumPlanarSpatial_windowCompensator (sourceFastSetup (P.fast i) y) V ix
    let f (j : OrderedFieldRoot) :=
      physicalT3NativeUVPlanarTaggedRoot g U 0 j n (fun j => (word j).1) (fun j => (word j).2.val)
    Summable f →
    (∑' j, f j) = uvFieldSectionCoefficientTest word
      (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix))
        (bilinearForm m (J - J * (C * (1 + J.transpose * C)⁻¹).transpose * J))) := by
  intro O g K U C J f hSum
  let setup := sourceFastSetup (P.fast i) y
  let a : Fin n → JetLeg := fun j => (word j).1
  let x : Fin n → Pt := fun j => (word j).2.val
  have hScale : O.shell.dStar.val = setup.s0.val := congrArg Subtype.val (P.chart i y).1
  have hK : K 0 = (JetKernel.localize O.shell.p setup.s0.val
      (coefficientRgCompensatingJet setup.y)).value := by
    change (JetKernel.localize O.shell.p O.shell.dStar.val
      (coefficientRgCompensatingJet y.val)).value = _
    rw [hScale]
    rfl
  have hQuad (d : ℕ) (α : Fin d → JetLeg) (z : Fin d → Pt) (hd : d ≠ 2) :
      U 0 d α z = 0 := by
    simp only [U, vacuumPlanarSpatialRestrict, hK,
      uvFieldResidual_localize_eq_zero_of_degree_ne_two setup O.shell.p d α z hd, ite_self]
  rw [physicalT3_uvPlanarTaggedRoot_zero_tsum_of_quadratic g U hQuad n a x hSum]
  have hCarry : U 0 n a x = uvFieldSectionCoefficientTest word
      (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix)) (bilinearForm m J)) := by
    have hx : ∀ j, x j ∈ V := fun j => (word j).2.property
    simp only [U, vacuumPlanarSpatialRestrict, ite_eq_left hx, hK]
    exact uvFieldResidualSection_carry_readout setup O.shell.p V ix word
  let series (r : ℕ) := ((r+1).factorial : ℂ)⁻¹ * (∑' d : JetKernelOneStepColorDatum (r+1),
    physicalT3NativeUVPlanarTaggedColor g d U 0 n a x)
  have hSeries : HasSum series _ :=
    physicalT3_uvFieldResidualSection_word_hasSum_of_memberReserves Q P i y sites window V ix hn word hM
  have hHead : series 0 = U 0 n a x := by
    let cut := Fintype.card (JetLeg × V) + n
    have hcut : Fintype.card (JetLeg × V) ≤ 2*cut := by omega
    have hquad : 2 ≤ 2*cut := by omega
    have hd : n ∈ Finset.Icc 2 ((0+1)*(2*cut)) := by
      apply Finset.mem_Icc.mpr
      constructor
      · exact hn
      · rw [Nat.zero_add, one_mul]
        omega
    have h := physicalT3_uvFieldResidualSectionOrder_coordinate_eq_test Q P i y sites window V ix
      0 cut n hcut hquad hd word
    change series 0 = _ at h
    exact (by simpa only [pow_zero, Matrix.mul_one] using h : series 0 = _).trans hCarry.symm
  rw [← hSeries.tsum_eq, hSeries.summable.tsum_eq_zero_add, hHead]

end TiltedIsing.Impl.RG.Packet3
