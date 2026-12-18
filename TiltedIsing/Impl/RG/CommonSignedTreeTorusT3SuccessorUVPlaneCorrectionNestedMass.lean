-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneCorrectionPinnedVertex
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneBranchLength
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTreeLength
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWeightedTupleBound
import Mathlib.Tactic

/-! # Pinned mass of the ordered nested plane correction rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped ENNReal Classical

/-- Sum absolute amplitudes with the length reserve on each original child
address, so different histories of the same ordered word can have different
lengths. -/
@[expose] noncomputable def PhysicalT3PlaneRows.reservedMass
    (R : PhysicalT3PlaneRows) (L : R.Index → ℝ) (s c : ℝ) : ℝ≥0∞ :=
  ∑ j ∈ @Finset.univ R.Index R.finite,
    ENNReal.ofReal (Real.exp (c * Real.sqrt (s * L j))) * ‖R.amplitude j‖ₑ

theorem PhysicalT3PlaneRows.reservedMass_ne_top
    (R : PhysicalT3PlaneRows) (L : R.Index → ℝ) (s c : ℝ) :
    R.reservedMass L s c ≠ ⊤ := by
  unfold PhysicalT3PlaneRows.reservedMass
  exact ENNReal.sum_ne_top.mpr fun j _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top

private theorem uvPlaneNested_lengthWeight_le {V : Type*} [Fintype V]
    (L : V → ℝ) (l : ℝ) (hL : ∀ i, 0 ≤ L i) (hl : 0 ≤ l)
    {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) :
    Real.exp (c * Real.sqrt (s * ((∑ i, L i) + l))) ≤
      Real.exp (c * Real.sqrt (s * l)) * ∏ i, Real.exp (c * Real.sqrt (s * L i)) := by
  have hsum := vacuumPlanar_sqrt_sum_le Finset.univ (fun i => s * L i)
    (fun i => mul_nonneg hs (hL i))
  rw [← Finset.mul_sum] at hsum
  rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, ← mul_add, mul_add s]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hc
  rw [add_comm (Real.sqrt (s * l))]
  exact (vacuumPlanar_sqrt_add_le
    (mul_nonneg hs (Finset.sum_nonneg fun i _ => hL i)) (mul_nonneg hs hl)).trans
    (add_le_add_left hsum _)

/-- At one compatible correction history and output permutation, sum the
original nested child addresses and integrate the spatial assignments at
the raw outgoing pin. The hypothesis is a literal pinned bound on the
length-reserved child fibres. The original colour masks can be retained
at every vertex and child. -/
theorem uvPlaneCorrectionNested_reservedMass_le_of_pinnedChildren
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {κ s c Ci Cg Cp : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) (κ + 2*c) s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (S : Finset (Fin (q+q) → JetLeg × Pt)) (π : Equiv.Perm (Fin n))
    (pin : Fin n) (site : Pt)
    (mask : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (R : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg × Pt) → PhysicalT3PlaneRows)
    (L : ∀ i v, (R i v).Index → ℝ) (hL : ∀ i v j, 0 ≤ L i v j)
    (N : Fin (r+1) → ℝ≥0∞)
    (hChild : ∀ i j t, (∑' v : {v : Fin (a.words i).length → JetLeg × Pt // (v j).2 = t},
      ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v.val) *
        jetPositionWeight κ s (Prod.snd ∘ v.val)) *
          (R i v.val).reservedMass (L i v.val) s c) ≤ N i) :
    let vertex (u : S) : PhysicalT3ProductionVertex a [] S := ⟨Fin.elim0,π,u,h⟩
    let word (y : Fin n → JetLeg × Pt) (u : S) (i : Fin (r+1)) :=
      physicalT3PlaneChildWord (Prod.fst ∘ y) (Prod.snd ∘ y) (vertex u) i
    let child (y : Fin n → JetLeg × Pt) (u : S) (i : Fin (r+1)) := R i (word y u i)
    letI childFinite y u i : Fintype (child y u i).Index := (child y u i).finite
    (∑' y : {y : Fin n → JetLeg × Pt // (y pin).2 = site}, ∑ u : S,
      if ∀ i, mask i (Prod.fst ∘ word y.val u i) then
        ∑ j : (i : Fin (r+1)) → (child y.val u i).Index,
          ENNReal.ofReal (Real.exp (c * Real.sqrt (s *
            ((∑ i, L i (word y.val u i) (j i)) + physicalT3PlaneVertexSelectedLength (vertex u)))) *
            jetPositionWeight κ s (Prod.snd ∘ y.val) * s ^ jetWordOrder (Prod.fst ∘ y.val)) *
            ‖physicalT3PlaneVertexFactor g.value (vertex u) *
              ∏ i, (child y.val u i).amplitude (j i)‖ₑ
      else 0) ≤
      ENNReal.ofReal ((((r+1).factorial : ℝ) * ∏ i, ((a.words i).length.factorial : ℝ))⁻¹) *
        (ENNReal.ofReal ((Cg*s)^(q-h.1.val.toList.length)) *
          ((Fintype.card JetLeg : ℝ≥0∞) * ENNReal.ofReal (Ci/s))^r * ∏ i, N i) := by
  classical
  intro vertex word child
  let childFinite y u i : Fintype (child y u i).Index := (child y u i).finite
  let M i v := (R i v).reservedMass (L i v) s c
  let K (i : Fin (r+1)) (v : Fin (a.words i).length → JetLeg × Pt) : ℂ := (M i v).toReal
  have hK (i : Fin (r+1)) (v : Fin (a.words i).length → JetLeg × Pt) : ‖K i v‖ₑ = M i v := by
    rw [← ofReal_norm, show K i v = ((M i v).toReal : ℂ) from rfl,
      Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal]
    exact (R i v).reservedMass_ne_top (L i v) s c
  refine le_trans ?_ (uvPlaneCorrectionVertex_reservedMass_le_of_pinnedChildren g G hκ hc a h
    S π pin site K N (by simpa only [hK, M] using hChild))
  apply ENNReal.tsum_le_tsum
  intro y
  apply Finset.sum_le_sum
  intro u _
  let len := physicalT3PlaneVertexSelectedLength (vertex u)
  have hlen : 0 ≤ len := vacuumPlanarContractionLength_nonneg _ _
    (fun _ _ => momentumNorm_nonneg _)
  by_cases hm : ∀ i, mask i (Prod.fst ∘ word y.val u i)
  · rw [ite_eq_left hm]
    let W := jetPositionWeight κ s (Prod.snd ∘ y.val)
    let J := s ^ jetWordOrder (Prod.fst ∘ y.val)
    let C := ‖physicalT3PlaneVertexFactor g.value (vertex u)‖ₑ
    let A := ENNReal.ofReal (Real.exp (c * Real.sqrt (s * len)) * W * J) * C
    let mass (i : Fin (r+1)) (j : (child y.val u i).Index) :=
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * L i (word y.val u i) j))) *
        ‖(child y.val u i).amplitude j‖ₑ
    have hprod (z : (i : Fin (r+1)) → (child y.val u i).Index) :
        ‖∏ i, (child y.val u i).amplitude (z i)‖ₑ =
          ∏ i, ‖(child y.val u i).amplitude (z i)‖ₑ := by
      simp only [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    calc
      _ ≤ ∑ z : (i : Fin (r+1)) → (child y.val u i).Index, A * ∏ i, mass i (z i) := by
        apply Finset.sum_le_sum
        intro z _
        have hw : 0 ≤ W := Real.exp_nonneg _
        have hj : 0 ≤ J := pow_nonneg G.scale_pos.le _
        have he := uvPlaneNested_lengthWeight_le (fun i => L i (word y.val u i) (z i))
          len (fun i => hL i _ _) hlen G.scale_pos.le hc
        have hb := ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hw) hj)
        rw [mul_right_comm _ (∏ i, _), mul_right_comm _ (∏ i, _),
          ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (c * Real.sqrt (s * len)) * W * J),
          ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)] at hb
        rw [enorm_mul, hprod]
        simp only [A, mass, Finset.prod_mul_distrib]
        exact (mul_le_mul' hb le_rfl).trans_eq (by dsimp only [C]; ac_rfl)
      _ = A * ∏ i, M i (word y.val u i) := by
        change (∑ z : (i : Fin (r+1)) → (child y.val u i).Index,
          A * ∏ i, mass i (z i)) = A *
            ∏ i, ∑ j : (child y.val u i).Index, mass i j
        rw [← Finset.mul_sum, Fintype.prod_sum]
      _ = _ := by simp only [hK]; rfl
  · rw [ite_eq_right hm]
    exact bot_le

end TiltedIsing.Impl.RG.Packet3
