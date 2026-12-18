-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionPlaneNestedLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneCorrectionNestedMass
import Mathlib.Tactic

/-! # Pinned reserved mass on the original plane correction datum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped Classical ENNReal

/-- The fixed-layout majorant applies to the original plane datum at
every retained history and permutation. It uses the original nested
length, vertex factor and child masks before any exterior collection.
The extra selector can enforce the tag or length restriction, or an
independent window's omission, without changing the price. -/
theorem UVPlaneDatumAddress.pinned_reservedMass_le_of_childCaps
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {κ s c Ci Cg Cp : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) (κ + 2*c) s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (F : PhysicalT3PlaneShellCutoff) {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (he : d.external = 4)
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (π : Equiv.Perm (Fin d.external)) (pin : Fin d.external) (site : Pt)
    {H : Type} [Fintype H]
    (row : H → SourceWord → (n : ℕ) → (Fin n → JetLeg) → (Fin n → Pt) → ℂ)
    (L : H → ℝ) (hL : ∀ j, 0 ≤ L j) (N : Fin (r+1) → ℝ≥0∞)
    (keep : (Fin d.external → JetLeg × Pt) → UVPlaneDatumAddress F d H → Prop) :
    let child (i : Fin (r+1)) (v : Fin (d.family.words i).length → JetLeg × Pt) :
        PhysicalT3PlaneRows :=
      ⟨H, inferInstance, fun j => row j [] _ (Prod.fst ∘ v) (Prod.snd ∘ v)⟩
    (∀ i j t, (∑' v : {v : Fin (d.family.words i).length → JetLeg × Pt // (v j).2 = t},
      ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v.val) * jetPositionWeight κ s (Prod.snd ∘ v.val)) *
        (child i v.val).reservedMass L s c) ≤ N i) →
    let vertex (u : F.internal d.pairs) :
        PhysicalT3ProductionVertex d.family [] (F.internal d.pairs) := ⟨Fin.elim0,π,u,h⟩
    (∑' y : {y : Fin d.external → JetLeg × Pt // (y pin).2 = site},
      ∑ u : F.internal d.pairs, ∑ j : Fin (r+1) → H,
        if keep y.val ⟨vertex u,j⟩ then
          ENNReal.ofReal (Real.exp (c * Real.sqrt (s * UVPlaneDatumAddress.length (F := F) (d := d) L (vertex u,j))) *
            jetPositionWeight κ s (Prod.snd ∘ y.val) * s ^ jetWordOrder (Prod.fst ∘ y.val)) *
            ‖UVPlaneDatumAddress.weight (F := F) (d := d) g.value row (y.val ∘ Fin.cast he.symm) (vertex u,j)‖ₑ
        else 0) ≤
      ENNReal.ofReal ((((r+1).factorial : ℝ) * ∏ i, ((d.family.words i).length.factorial : ℝ))⁻¹) *
        (ENNReal.ofReal ((Cg*s)^(d.pairs-h.1.val.toList.length)) *
          ((Fintype.card JetLeg : ℝ≥0∞) * ENNReal.ofReal (Ci/s))^r * ∏ i, N i) := by
  intro child hChild vertex
  let word (y : Fin d.external → JetLeg × Pt) (u : F.internal d.pairs) (i : Fin (r+1)) :=
    physicalT3PlaneChildWord (Prod.fst ∘ y) (Prod.snd ∘ y) (vertex u) i
  have hweight (y : Fin d.external → JetLeg × Pt) (u : F.internal d.pairs) (j : Fin (r+1) → H) :
      UVPlaneDatumAddress.weight (F := F) (d := d) g.value row (y ∘ Fin.cast he.symm) (vertex u,j) =
        if ∀ i, d.mask i (Prod.fst ∘ word y u i) then
          physicalT3PlaneVertexFactor g.value (vertex u) *
            ∏ i, (child i (word y u i)).amplitude (j i)
        else 0 := by
    have hα : Prod.fst ∘ (y ∘ Fin.cast he.symm) ∘ Fin.cast he = Prod.fst ∘ y := by
      funext i
      exact congrArg (Prod.fst ∘ y) (Fin.ext rfl)
    have hx : Prod.snd ∘ (y ∘ Fin.cast he.symm) ∘ Fin.cast he = Prod.snd ∘ y := by
      funext i
      exact congrArg (Prod.snd ∘ y) (Fin.ext rfl)
    have hnil (i : Fin (r+1)) : subword [] (vertex u).1 i = [] := by simp [subword]
    unfold UVPlaneDatumAddress.weight
    rw [dite_eq_left he]
    simp only [hα, hx, hnil]
    by_cases hm : ∀ i, d.mask i (Prod.fst ∘ word y u i)
    · rw [ite_eq_left hm]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      exact ite_eq_left (hm i)
    · rw [ite_eq_right hm]
      obtain ⟨i, hi⟩ := not_forall.mp hm
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      exact ite_eq_right hi
  have hb := uvPlaneCorrectionNested_reservedMass_le_of_pinnedChildren g G hκ hc d.family h
    (F.internal d.pairs) π pin site d.mask child (fun _ _ => L) (fun _ _ => hL) N hChild
  refine le_trans ?_ hb
  apply ENNReal.tsum_le_tsum
  intro y
  apply Finset.sum_le_sum
  intro u _
  change _ ≤ (if ∀ i, d.mask i (Prod.fst ∘ word y.val u i) then
    ∑ j : Fin (r+1) → H,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s *
        ((∑ i, L (j i)) + physicalT3PlaneVertexSelectedLength (vertex u)))) *
        jetPositionWeight κ s (Prod.snd ∘ y.val) * s ^ jetWordOrder (Prod.fst ∘ y.val)) *
        ‖physicalT3PlaneVertexFactor g.value (vertex u) *
          ∏ i, (child i (word y.val u i)).amplitude (j i)‖ₑ
    else 0)
  by_cases hm : ∀ i, d.mask i (Prod.fst ∘ word y.val u i)
  · rw [ite_eq_left hm]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : keep y.val ⟨vertex u,j⟩
    · rw [ite_eq_left hj, hweight, ite_eq_left hm]
      exact le_rfl
    · rw [ite_eq_right hj]
      exact bot_le
  · rw [ite_eq_right hm]
    refine le_of_eq (Finset.sum_eq_zero fun j _ => ?_)
    by_cases hj : keep y.val ⟨vertex u,j⟩
    · rw [ite_eq_left hj, hweight, ite_eq_right hm, enorm_zero, mul_zero]
    · exact ite_eq_right hj

end TiltedIsing.Impl.RG.Packet3
