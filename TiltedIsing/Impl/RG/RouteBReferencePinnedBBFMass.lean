-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordVacuumMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2EmittedSeries
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceSubwordDependence

/-! # Joint BBF mass over the pinned two-source displacement -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Lozenge

/-- The two-source sector reserve controls the BBF series jointly over
the unpinned source displacement and the complete vacuum row. -/
theorem routeB_pinnedPairBBF_summable_of_sectorReserve
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Ci Cg Cp ρ x : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ) (hτ : Real.sqrt Cg / ρ ≤ 1/8)
    (hSmall : 2 * (Ci/Cg) * x < 1) (U : SourceWord → Raw)
    (hU : ∀ (v : Pt) w n a z,
      ‖U (w.map (fun f => (f.1 + selectedPatchFourierCoord v,f.2))) n a (fun j => z j+v)‖ =
        ‖U w n a z‖)
    (hSector : ∀ {m : ℕ}, m ≤ 2 → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow U typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow U (Fin.elim0 : Fin 0 → Fin 3) κ ρ s z) < x)
    (i t : Fin 3) :
    Summable (fun y : Pt × BulkVacuumRowIndex 2 =>
      ‖bulkVacuumBBFRow g U [(0,i),(-y.1,t)] y.2‖) := by
  classical
  obtain ⟨a,A,ha,_,_,hA,hAs,hAx,hInput⟩ :=
    physicalT2_inputReserve_of_sectorMass 2 U κ hρ G.scale_pos hSector hOrd
  let B (w : SourceWord) : Raw := if w.length ≤ 2 then U w else 0
  have hB (v : Pt) (w : SourceWord) (n : ℕ) (α : Fin n → JetLeg) (z : Fin n → Pt) :
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord v,f.2))) n α (fun j => z j+v)‖ =
        ‖B w n α z‖ := by
    simp only [B, List.length_map]
    split
    · exact hU v w n α z
    · rfl
  have hInputB {m : ℕ} (typ : Fin m → Fin 3) (k : ℕ) :
      let child := correctionRelativeSourceMass B (0 : Fin (k+2)) typ κ s
      Summable child ∧
        ((ρ * Real.sqrt s)^(k+2) / s^2) * (∑' z, child z) ≤ a⁻¹^m * A k := by
    intro child
    by_cases hm : m ≤ 2
    · have he : child = correctionRelativeSourceMass U (0 : Fin (k+2)) typ κ s := by
        funext z
        simp only [child, correctionRelativeSourceMass, B, List.length_ofFn, ite_eq_left hm]
      rw [he]
      exact hInput hm typ k
    · have he : child = 0 := by
        funext z
        simp [child, correctionRelativeSourceMass, B, hm]
      refine ⟨he ▸ summable_zero, ?_⟩
      simp only [he, Pi.zero_apply, tsum_zero, mul_zero]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr ha.le) _) (hA k)
  let basis : RGPeriodBasis := ⟨1,0,0,1,1,0,0,1,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hTop : rgPeriodLattice basis = ⊤ := by
    have h₁ : ((1,0) : Pt) ∈ rgPeriodLattice basis :=
      AddSubgroup.subset_closure ⟨0, by simp [basis]⟩
    have h₂ : ((0,1) : Pt) ∈ rgPeriodLattice basis :=
      AddSubgroup.subset_closure ⟨1, by simp [basis]⟩
    apply top_unique
    rintro ⟨u,v⟩ _
    convert add_mem (zsmul_mem h₁ u) (zsmul_mem h₂ v) using 1
    simp
  let T : RGTorusShape := ⟨1, basis, by
    rw [hTop]
    let := QuotientAddGroup.subsingleton_quotient_top (G := HexCoord)
    infer_instance⟩
  let e : Fin 2 → CoefficientRgEdge := ![(0,i),(0,t)]
  have hImage := (allWord_vacuumImageMass_le_of_inputReserve G hCi hCg hρ hτ ha hSmall
    A hA hAs hAx B hB hInputB T e).1
  let I := Σ r : ℕ, Σ owner : Fin 2 → Fin (r+1), Σ degree : Fin (r+1) → ℕ,
    (Fin 1 → rgPeriodLattice T.basis) × BulkVacuumDegreeRows (r := r) degree
  let img (z : Pt) : Fin 1 → rgPeriodLattice T.basis := fun _ => ⟨-z, by
    change -z ∈ rgPeriodLattice basis
    rw [hTop]
    trivial⟩
  let f (y : Pt × BulkVacuumRowIndex 2) : I :=
    ⟨y.2.1,y.2.2.2.1,y.2.2.1.degree,img y.1,⟨y.2.2.1,rfl⟩,y.2.2.2.2⟩
  let back (u : I) : Pt × BulkVacuumRowIndex 2 :=
    (- (u.2.2.2.1 0).val, ⟨u.1, u.2.2.2.2.1.val, u.2.1, u.2.2.2.2.2⟩)
  have hf : Function.Injective f := by
    apply Function.LeftInverse.injective (g := back)
    rintro ⟨z,r,d,o,y,h⟩
    simp [f, back, img]
  refine (hImage.comp_injective hf).congr ?_
  rintro ⟨z,r,d,o,y,h⟩
  let w : BulkVacuumDegreeRows (r := r) d.degree := ⟨⟨d,rfl⟩,(y,h)⟩
  have hRow := allWord_vacuumImageRow_eq_norm g B T e r o d.degree (Prod.mk (img z) w)
  change allWord_vacuumImageRow g B T e r o d.degree (Prod.mk (img z) w) = _
  rw [hRow]
  let F (w : Fin 2 → CoefficientRgEdge) :=
    ‖bulkVacuumBBFRow g B (List.ofFn w)
      ⟨r,d,o ∘ Fin.cast List.length_ofFn,y,h⟩‖
  change F (vacuumLiftedSourceEdge T e (img z)) = _
  have he : vacuumLiftedSourceEdge T e (img z) = ![(0,i),(-z,t)] := by
    funext l
    fin_cases l <;> simp [vacuumLiftedSourceEdge, e, img]
  rw [he]
  change ‖bulkVacuumBBFRow g B [(0,i),(-z,t)] ⟨r,d,o,y,h⟩‖ = _
  simp only [bulkVacuumBBFRow]
  have hChild (l : Fin (r+1)) : (subword [(0,i),(-z,t)] o l).length ≤ 2 :=
    (item5_subword_sublist [(0,i),(-z,t)] o l).length_le
  simp only [B, ite_eq_left (hChild _)]

end TiltedIsing.Impl.RG.Packet3
