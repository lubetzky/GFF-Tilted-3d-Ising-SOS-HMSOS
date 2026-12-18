-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarCompensatedWindowMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveWindowLogMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedDegree
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveWindowLog
import TiltedIsing.Impl.RG.JetKernelOneStepColorGeometry
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFreeStep

/-! # The retained-degree readout of the finite physical planar logarithm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge PowerSeries Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local instance nativeUVPlanarTaggedReadoutOrderMask : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- At fixed connected and primitive orders, read the positive physical planar
logarithm by retained degree. The coefficient at each ordered exterior word
sums all tagged colours of the spatially restricted children. The correction
factorial and the exterior factorial accompany their respective orders. -/
theorem physicalT3_masked_nativeUVPlanarPrimitiveLog_eq_retainedDegreeReadout_of_card
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (fits : FirstTreeCanonicalInput → Prop) (V : Finset Pt) {m d : ℕ} (ix : Fin m ≃ JetLeg × V)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d) (r k cut : ℕ)
    (hcut : Fintype.card (JetLeg × V) ≤ 2*cut) :
    let O := P.O i y
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let K := physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites fits
    let U (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K j) []
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let v := emit ∘ vacuumPlanarSpatial_jetGenerator ix
    let A := PowerSeries.mk (fun j => vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (K j))
    let M := PowerSeries.mk (fun n => PowerSeries.mk (fun j =>
      ((n.factorial : ℂ)⁻¹) • finiteVolumeShellMoment C LinearMap.id emit (coeff j (A^n))))
    vacuumPlanarSpatial_positivePart d (coeff k (firstSourceOrdinaryLogCoefficient M (r+1))) =
      (((r+1).factorial : ℂ)⁻¹) •
        ∑ n ∈ Finset.Icc 2 ((r+1)*(2*cut)),
          (n.factorial : ℂ)⁻¹ •
            ∑ α : Fin n → JetLeg, ∑ x : Fin n → V,
              (∑' e : JetKernelOneStepColorDatum (r+1),
                physicalT3NativeUVPlanarTaggedColor g e U k n α (Subtype.val ∘ x)) •
              ExteriorAlgebra.ιMulti ℂ n (fun j => v (α j, x j)) := by
  intro O g K U C v A M
  rw [physicalT3_nativeUVPlanarPrimitiveLog_eq_taggedSection g V cut ix emit K r k]
  congr 1
  let J := VacuumPlanarSpatialBoundedColorIndex r cut
  let e (j : J) := vacuumPlanarSpatial_boundedColorDatum j
  let read (n : ℕ) (j : J) : Grassmann.Algebra d :=
    (n.factorial : ℂ)⁻¹ •
      ∑ α : Fin n → JetLeg, ∑ x : Fin n → V,
        physicalT3NativeUVPlanarTaggedColor g (e j) U k n α (Subtype.val ∘ x) •
          ExteriorAlgebra.ιMulti ℂ n (fun l => v (α l, x l))
  let degrees := Finset.Icc 2 ((r+1)*(2*cut))
  have hDegree (j : J) : (e j).external ∈ degrees := by
    refine Finset.mem_Icc.mpr ⟨(e j).nonconstant, ?_⟩
    rw [(e j).external_eq]
    calc
      _ ≤ ∑ l : Fin (r+1), 2*cut := by
        apply Finset.sum_le_sum
        intro l _
        have hSlots := (e j).selection l
        have hBound : (e j).degree l + 2 ≤ 2*cut :=
          (vacuumPlanarSpatial_boundedColorEquiv r cut j).property l
        have hRetained : (e j).retained l ≤ (e j).degree l + 2 :=
          hSlots.property.symm.trans_le (hSlots.val.card_le_univ.trans_eq (Fintype.card_fin _))
        exact hRetained.trans hBound
      _ = _ := by simp
  have hZero (j : J) (n : ℕ) (h : n ≠ (e j).external) : read n j = 0 := by
    have hSector : n ≠ firstTreeRoleCount (jetKernelOneStepInputRole (e j).selection
        (fun l z => jetKernelOneStepColorRepresentative ((e j).color l z))) .external := h
    simp [read, physicalT3NativeUVPlanarTaggedColor, sourceRGRawColorContraction,
      sourceRGRawSector, hSector]
  change (∑ j : J, read (e j).external j) = _
  calc
    _ = ∑ j : J, ∑ n ∈ degrees, read n j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (Finset.sum_eq_single_of_mem _ (hDegree j) (fun n _ hn => hZero j n hn)).symm
    _ = ∑ n ∈ degrees, ∑ j : J, read n j := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [read, ← Finset.smul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      exact physicalT3_nativeUVPlanarCompensatedSectionMask_boundedColors_eq_tsum_of_card
        Q P i y sites fits V r k cut n hcut α (Subtype.val ∘ x)

/-- On the finite physical patch, the signed retained-degree readouts sum
over correction order to the positive absorbed site logarithm. The same
retained generator map and primitive-zero normalization are used in both
representations. -/
theorem physicalT3_masked_nativeUVPlanarPrimitiveWindowReadout_hasSum_of_memberReserves
    {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (e : Fin 2 → CoefficientRgEdge)
    (sites : ℕ ≃ HexCoord) (patch : Finset HexVertex) (Z : Finset TorusFirstTreesPlanarInput)
    (hZ : ∀ a ∈ Z, a.support ⊆ patch) {n d : ℕ}
    (loc : HexVertex → Fin n) (x : Fin n → Pt)
    (hsite : ∀ v ∈ patch, x (loc v) = torusFirstStepModeCoordinates v.1)
    (V : Finset Pt) {m l : ℕ} (ix : Fin m ≃ JetLeg × V)
    (hd : ∀ v : V, sites.symm (-v.val) < d)
    (hV : ∀ v : Fin 2 × V,
      vacuumPlanarSpatial_originalOccurrence V v ∈ firstTreeWindowSupport sites d)
    (cut : ℕ) (hcut₂ : 2 ≤ 2*cut) (hcut : Fintype.card (JetLeg × V) ≤ 2*cut)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace l) :
    let O := P.O i y
    let J := vacuumPlanarSpatial_windowCompensator (sourceFastSetup (P.fast i) y) V ix
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let A := 1 + J.transpose * C
    let K := C * A⁻¹
    let R := firstStepGaussianLinearGeneratorMap
      ((1 + C * J.transpose)⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      (A.transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ)
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => (P.K i).covariance.kernel y (x u - x v)
    let B := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
      (fun u v => (Real.sqrt P.C.scale : ℂ) * (P.K i).externalKernel y (x u - v.val))
    let W := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
      (fun u v => (Real.sqrt P.C.scale : ℂ)⁻¹ * (P.K i).externalKernel y (v.val - x u))
    let L := firstStepGaussianLinearGeneratorMap B W
    let X := ∑ w ∈ Z,
      vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ (P.K i).weights e 0) w
    let site := fast + Matrix.of (fun u v => ∑ a, ∑ b, B u a * K a b * W v b)
    let absorbed := (externalCovarianceFunctional site).comp
      (ExteriorAlgebra.map (LinearMap.id.prod ((emit.comp R).comp L))).toLinearMap
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let v := emit ∘ vacuumPlanarSpatial_jetGenerator ix
    let K₀ := physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites
      (uvPlanarFitsIn Z)
    let U (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀ j) []
    let row (k : ℕ) : ℕ → Algebra l := fun
      | 0 => 0
      | r+1 => (((r+1).factorial : ℂ)⁻¹) •
        ∑ n ∈ Finset.Icc 2 ((r+1)*(2*cut)),
          (n.factorial : ℂ)⁻¹ •
            ∑ α : Fin n → JetLeg, ∑ x : Fin n → V,
              (∑' e : JetKernelOneStepColorDatum (r+1),
                physicalT3NativeUVPlanarTaggedColor g e U k n α (Subtype.val ∘ x)) •
              ExteriorAlgebra.ιMulti ℂ n (fun j => v (α j, x j))
    ∀ M : ℝ, VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast i) y) O M →
    ∀ k : ℕ, k ≠ 0 → HasSum (row k)
      (vacuumPlanarSpatial_positivePart l
        (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries absorbed X) k)) := by
  intro O J C A K R fast B W L X site absorbed g v K₀ U row M hM k hk
  let slot (a : Fin 2 × V) : JetLeg × V :=
    ((Fin.castLE (by decide : 2 ≤ 4) a.1, JetMultiIndex.zero), a.2)
  have hSlot : Function.Injective slot := by
    intro a b h
    apply Prod.ext
    · apply Fin.ext
      exact congrArg (fun z : JetLeg × V => z.1.1.val) h
    · exact congrArg (fun z : JetLeg × V => z.2) h
  have hCard := (Fintype.card_le_of_injective slot hSlot).trans hcut
  have h := physicalT3_masked_nativeUVPlanarPrimitiveWindowLog_hasSum_of_memberReserves
    Q P i y e sites patch Z hZ loc x hsite V ix hd hV (2*cut) hcut₂ hCard emit M hM k hk
  refine h.congr_fun fun n => ?_
  cases n with
  | zero =>
    have hZero (F : PowerSeries (PowerSeries (Grassmann.Algebra l))) :
        firstSourceOrdinaryLogCoefficient F 0 = 0 := by
      simp [firstSourceOrdinaryLogCoefficient]
    simp only [row, hZero, map_zero]
  | succ r =>
    have hC : (fun i j : Fin m =>
        g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)) = C := by
      unfold C vacuumPlanarSpatial_sectionCutoffMatrix
      rw [vacuumPlanarSpatial_sectionDiagonal_zero]
    have hRead := physicalT3_masked_nativeUVPlanarPrimitiveLog_eq_retainedDegreeReadout_of_card
      Q P i y sites (uvPlanarFitsIn Z) V ix emit r k cut hcut
    dsimp only at hRead
    rw [hC] at hRead
    exact hRead.symm

end TiltedIsing.Impl.RG.Packet3
