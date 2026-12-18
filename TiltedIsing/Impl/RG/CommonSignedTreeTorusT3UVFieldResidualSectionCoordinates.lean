-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualSectionOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSectionCoefficientTest

/-! # Read the complete compensator section in ordered jet coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical Matrix

/-- The original black or white generator slot of a finite section site and jet. -/
@[expose] def uvResidualSectionSlot {V : Finset Pt} {m : ℕ}
    (ix : Fin m ≃ JetLeg × V) (u : JetLeg × V) : Fin (2*m) :=
  if u.1.1.val % 2 = 0 then (ix.symm u).castLE (by omega)
  else ⟨m + (ix.symm u).val, by omega⟩

private theorem uvResidualSectionSlot_injective {V : Finset Pt} {m : ℕ}
    (ix : Fin m ≃ JetLeg × V) : Function.Injective (uvResidualSectionSlot ix) := by
  intro u v h
  have hu := (ix.symm u).isLt
  have hv := (ix.symm v).isLt
  apply ix.symm.injective
  apply Fin.ext
  have he := congrArg Fin.val h
  unfold uvResidualSectionSlot at he
  split_ifs at he <;> simp only [Fin.val_castLE] at he <;> omega

private theorem uvResidualSection_restrictGenerator {V : Finset Pt} {m : ℕ}
    (ix : Fin m ≃ JetLeg × V) (u : JetLeg × V) :
    LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix) (vacuumPlanarSpatial_jetGenerator ix u) =
      Pi.single u 1 := by
  have hv : vacuumPlanarSpatial_jetGenerator ix u = Pi.single (uvResidualSectionSlot ix u) 1 := by
    simp only [vacuumPlanarSpatial_jetGenerator, uvResidualSectionSlot]
    split_ifs <;> rfl
  rw [hv]
  ext v
  simp only [LinearMap.funLeft_apply, Pi.single_apply, (uvResidualSectionSlot_injective ix).eq_iff]

private theorem uvResidualSection_rawSector_perm
    {d : ℕ} (W : (Fin d → JetLeg) → (Fin d → Pt) → ℂ)
    (hW : ∀ a x (σ : Equiv.Perm (Fin d)),
      W (a ∘ σ) (x ∘ σ) = (σ.sign : ℂ) * W a x)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) (σ : Equiv.Perm (Fin n)) :
    sourceRGRawSector W n (a ∘ σ) (x ∘ σ) =
      (σ.sign : ℂ) * sourceRGRawSector W n a x := by
  by_cases hn : n = d
  · subst n
    simpa only [sourceRGRawSector, dite_true] using hW a x σ
  · simp only [sourceRGRawSector, dite_eq_right hn, mul_zero]

private theorem uvResidualSection_taggedColor_perm
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    (e : JetKernelOneStepColorDatum (r+1)) (U : ℕ → Raw) (n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → Pt) (σ : Equiv.Perm (Fin n)) :
    physicalT3NativeUVPlanarTaggedColor g e U 0 n (a ∘ σ) (x ∘ σ) =
      (σ.sign : ℂ) * physicalT3NativeUVPlanarTaggedColor g e U 0 n a x := by
  unfold physicalT3NativeUVPlanarTaggedColor
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  unfold sourceRGRawColorContraction
  exact uvResidualSection_rawSector_perm _
    (jetKernelOneStepAlternating_comp _) n a x σ

/-- Extract the selected ordered tagged row from the compensator matrix
chain. The test uses the original jet labels, exterior permutation sign
and factorial in every receiving degree. -/
theorem physicalT3_uvFieldResidualSectionOrder_coordinate_eq_test
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (window : Finset HexVertex) (V : Finset Pt) {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (r cut n : ℕ) (hcut : Fintype.card (JetLeg × V) ≤ 2*cut) (hquad : 2 ≤ 2*cut)
    (hn : n ∈ Finset.Icc 2 ((r+1)*(2*cut))) (word : Fin n → JetLeg × V) :
    let O := P.O i y
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let K := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites window
    let U (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K j) []
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let J := vacuumPlanarSpatial_windowCompensator (sourceFastSetup (P.fast i) y) V ix
    ((r+1).factorial : ℂ)⁻¹ * (∑' e : JetKernelOneStepColorDatum (r+1),
      physicalT3NativeUVPlanarTaggedColor g e U 0 n (fun j => (word j).1) (fun j => (word j).2.val)) =
      uvFieldSectionCoefficientTest word
        (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix))
          (bilinearForm m (J * (-(C.transpose * J))^r))) := by
  intro O g K U C J
  let L := ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix))
  let row (d : ℕ) (v : Fin d → JetLeg × V) :=
    ∑' e : JetKernelOneStepColorDatum (r+1), physicalT3NativeUVPlanarTaggedColor g e U 0 d
      (fun j => (v j).1) (fun j => (v j).2.val)
  have hAlt (v : Fin n → JetLeg × V) (σ : Equiv.Perm (Fin n)) :
      row n (v ∘ σ) = (σ.sign : ℂ) * row n v := by
    simp only [row, ← tsum_mul_left]
    apply tsum_congr
    intro e
    have he := uvResidualSection_taggedColor_perm g e U n
      (fun j => (v j).1) (fun j => (v j).2.val) σ
    rw [show (fun j => (v j).1) ∘ σ = (fun j => (v (σ j)).1) from rfl,
      show (fun j => (v j).2.val) ∘ σ = (fun j => (v (σ j)).2.val) from rfl] at he
    exact he
  have hSum (d : ℕ) :
      (∑ α : Fin d → JetLeg, ∑ x : Fin d → V,
        row d (fun l => (α l, x l)) • ExteriorAlgebra.ιMulti ℂ d
          (fun l => (Pi.single (α l, x l) (1 : ℂ) : (JetLeg × V) → ℂ))) =
        ∑ v : Fin d → JetLeg × V, row d v • ExteriorAlgebra.ιMulti ℂ d
          (fun l => (Pi.single (v l) (1 : ℂ) : (JetLeg × V) → ℂ)) := by
    let e := Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => JetLeg) (fun _ => ↥V)
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    rfl
  have hMap := congrArg L
    (physicalT3_uvFieldResidualSectionOrder_eq_bilinearPower Q P i y sites window V ix
      r cut hcut hquad)
  have hPoly :
      (((r+1).factorial : ℂ)⁻¹) •
        ∑ d ∈ Finset.Icc 2 ((r+1)*(2*cut)), (d.factorial : ℂ)⁻¹ •
          ∑ v : Fin d → JetLeg × V, row d v •
            ExteriorAlgebra.ιMulti ℂ d (fun l => (Pi.single (v l) (1 : ℂ) : (JetLeg × V) → ℂ)) =
      L (bilinearForm m (J * (-(C.transpose * J))^r)) := by
    simp only [L, map_smul, map_sum, ExteriorAlgebra.map_apply_ιMulti,
      uvResidualSection_restrictGenerator, Function.comp_def] at hMap
    simp_rw [← hSum]
    exact hMap
  change ((r+1).factorial : ℂ)⁻¹ * row n word =
    uvFieldSectionCoefficientTest word (L (bilinearForm m (J * (-(C.transpose * J))^r)))
  rw [← hPoly, map_smul]
  exact congrArg (fun c : ℂ => ((r+1).factorial : ℂ)⁻¹ * c)
    (uvFieldSectionCoefficientTest_degreeSum word (Finset.Icc 2 ((r+1)*(2*cut))) hn row hAlt).symm

end TiltedIsing.Impl.RG.Packet3
