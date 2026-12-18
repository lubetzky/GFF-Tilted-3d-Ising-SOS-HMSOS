-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionRootLimit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionDatumLimit
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The planar correction envelope at one total primitive order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge
open scoped Classical Topology

/-- Restricting the ordered child assignments to a fixed total primitive
order preserves the full positive history envelope. Each child is charged
by its sum of absolute primitive coefficients and the product of these
charges pays for the whole finite assignment box. -/
theorem physicalT3_nativeUVPlanarTaggedDatum_limit_of_childMass
    {I : Type*} {l : Filter I} {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (K : I → ℕ → Raw) (V : ℕ → Raw) (E : Raw) (k : ℕ)
    (hlim : ∀ j n a x, Tendsto (fun t => K t j n a x) l (𝓝 (V j n a x)))
    (hK : ∀ t n a x, ∑ j : Fin (k+1), ‖K t j.val n a x‖ ≤ ‖E n a x‖)
    (hV : ∀ j n a x, j ≤ k → ‖V j n a x‖ ≤ ‖E n a x‖)
    (a : Fin d.external → JetLeg) (x : Fin d.external → Pt)
    (hE : ∀ σ : Equiv.Perm (Fin d.external), Summable (fun i =>
      ‖correctionRetainedHistoryRow (q := d.pairs) (n := d.external) d.family g.value
        (sourceRGRawMaskedInput d.family d.mask (fun _ => E)) (a ∘ σ) (x ∘ σ) i‖)) :
    let B := Finset.univ.filter (fun z : Fin (r+1) → Fin (k+1) => ∑ j, (z j).val = k)
    let row (U : ℕ → Raw) := ∑ z ∈ B,
      sourceRGRawColorContraction g (r+1) d (fun j => U (z j).val) d.external a x
    (∀ t, ‖row (K t)‖ ≤ ‖vacuumPlanarCorrectionColorEnvelope g d (fun _ => E) d.external a x‖) ∧
      Tendsto (fun t => row (K t)) l (𝓝 (row V)) := by
  intro B row
  let mask := sourceRGRawMaskedInput d.family d.mask
  let J := Equiv.Perm (Fin d.external) × ((Fin (d.pairs + d.pairs) → JetLeg × Pt) ×
    JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
  let H (U : Fin (r+1) → Raw) (i : J) :=
    correctionAlternatingHistoryRow (q := d.pairs) (n := d.external) d.family g.value (mask U) a x i
  have hSector (F : (Fin d.external → JetLeg) → (Fin d.external → Pt) → ℂ) :
      sourceRGRawSector F d.external a x = F a x := by
    unfold sourceRGRawSector
    rw [dite_eq_left (rfl : d.external = d.external)]
  have hAbs : Summable (fun i => ‖H (fun _ => E) i‖) := by
    apply (summable_prod_of_nonneg (fun i : J => norm_nonneg _)).mpr
    refine ⟨fun σ => ?_, Summable.of_finite⟩
    refine ((hE σ).mul_left ‖(d.external.factorial : ℂ)⁻¹ * (Equiv.Perm.sign σ : ℂ)‖).congr ?_
    intro v
    simp only [H, mask, correctionAlternatingHistoryRow, norm_mul]
  have hChild (t) n α y (z : Fin (k+1)) :
      ‖K t z.val n α y‖ ≤ ‖E n α y‖ :=
    (Finset.single_le_sum (fun w _ => norm_nonneg (K t w.val n α y))
      (Finset.mem_univ z)).trans (hK t n α y)
  have hPoint (z : Fin (r+1) → Fin (k+1)) :=
    vacuumPlanarCorrectionColor_limit_of_histories g d (fun t j => K t (z j).val)
      (fun j => V (z j).val) (fun _ => E) (fun j => hlim (z j).val)
      (fun t j n α y => hChild t n α y (z j))
      (fun j n α y => hV (z j).val n α y (Nat.le_of_lt_succ (z j).isLt)) a x hE
  constructor
  swap
  · exact tendsto_finsetSum B (fun z _ => (hPoint z).2)
  intro t
  have hHistory (i : J) : ∑ z ∈ B, ‖H (fun j => K t (z j).val) i‖ ≤ ‖H (fun _ => E) i‖ := by
    let y := jetKernelOneStepOccurrences i.2.1 (a ∘ i.1) (x ∘ i.1)
    let α (j : Fin (r+1)) (v : Fin (d.family.words j).length) := (y ((d.family.words j).get v)).1
    let pos (j : Fin (r+1)) (v : Fin (d.family.words j).length) := (y ((d.family.words j).get v)).2
    let m (j : Fin (r+1)) (u : Fin (k+1)) :=
      ‖mask (fun _ => K t u.val) j (α j) (pos j)‖
    let e (j : Fin (r+1)) := ‖mask (fun _ => E) j (α j) (pos j)‖
    have hprod : ∑ z ∈ B, ∏ j, m j (z j) ≤ ∏ j, e j := by
      calc
        _ ≤ ∑ z : Fin (r+1) → Fin (k+1), ∏ j, m j (z j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by
            unfold m; positivity)
        _ = ∏ j, ∑ u, m j u := (Fintype.prod_sum m).symm
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
          fun j _ => by
            unfold m e mask sourceRGRawMaskedInput
            by_cases hj : d.mask j (α j)
            · simpa only [ite_eq_left hj] using hK t _ (α j) (pos j)
            · simp only [ite_eq_right hj, norm_zero, Finset.sum_const_zero, le_refl]
    let c := ‖(d.external.factorial : ℂ)⁻¹ * (Equiv.Perm.sign i.1 : ℂ)‖ *
      ‖jetKernelOneStepDatumNormalization d.family‖ *
      ‖renormalizedVertexBBFChannel d.family (jetKernelOneStepCovariance g.value i.2.1)
        i.2.2.1.val i.2.2.2.val‖
    have hFactor (U : Fin (r+1) → Raw) :
        ‖H U i‖ = c * ∏ j, ‖mask U j (α j) (pos j)‖ := by
      simp only [H, correctionAlternatingHistoryRow, correctionRetainedHistoryRow,
        jetKernelOneStepInputProduct, norm_mul, norm_prod, c, α, pos, y, ← mul_assoc]
      exact mul_right_comm _ _ _
    simp_rw [hFactor, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hprod (by unfold c; positivity)
  have hRet (z : Fin (r+1) → Fin (k+1)) (σ : Equiv.Perm (Fin d.external)) :
      Summable (fun i => ‖correctionRetainedHistoryRow (q := d.pairs) (n := d.external)
        d.family g.value (mask (fun j => K t (z j).val)) (a ∘ σ) (x ∘ σ) i‖) := by
    apply (hE σ).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    apply correctionRetainedHistoryRow_norm_le_of_inputs
    intro j α y
    unfold mask sourceRGRawMaskedInput
    split_ifs
    · exact hChild t _ _ _ (z j)
    · exact le_rfl
  have hEach (z : Fin (r+1) → Fin (k+1)) :
      Summable (fun i => ‖H (fun j => K t (z j).val) i‖) := by
    apply (summable_prod_of_nonneg (fun i : J => norm_nonneg _)).mpr
    refine ⟨fun σ => ?_, Summable.of_finite⟩
    refine ((hRet z σ).mul_left ‖(d.external.factorial : ℂ)⁻¹ * (Equiv.Perm.sign σ : ℂ)‖).congr ?_
    intro v
    simp only [H, correctionAlternatingHistoryRow, norm_mul]
  have hEval (z : Fin (r+1) → Fin (k+1)) :
      sourceRGRawColorContraction g (r+1) d (fun j => K t (z j).val) d.external a x =
        ∑' i, H (fun j => K t (z j).val) i := by
    let F := jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external)
      d.family g.value (mask (fun j => K t (z j).val))
    have hF : sourceRGRawColorContraction g (r+1) d (fun j => K t (z j).val) d.external a x =
        F a x := hSector F
    exact hF.trans (correctionAlternatingHistoryRows_hasSum_of_summable
      (q := d.pairs) (n := d.external) d.family (fun j => (d.length j).symm ▸ d.even j)
      g.value (mask (fun j => K t (z j).val)) a x (hRet z)).tsum_eq.symm
  unfold row
  calc
    _ ≤ ∑ z ∈ B, ∑' i, ‖H (fun j => K t (z j).val) i‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [hEval z]
      exact norm_tsum_le_tsum_norm (hEach z)
    _ = ∑' i, ∑ z ∈ B, ‖H (fun j => K t (z j).val) i‖ :=
      (Summable.tsum_finsetSum (fun z _ => hEach z)).symm
    _ ≤ ∑' i, ‖H (fun _ => E) i‖ := by
      have hJoint := hAbs.of_nonneg_of_le
        (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hHistory
      exact hJoint.tsum_le_tsum hHistory hAbs
    _ = _ := by
      let F (u : Fin d.external → JetLeg) (v : Fin d.external → Pt) : ℂ :=
        vacuumPlanarCorrectionDatumEnvelope (q := d.pairs) (n := d.external)
          d.family g.value (mask (fun _ => E)) u v
      have hF : vacuumPlanarCorrectionColorEnvelope g d (fun _ => E) d.external a x = F a x :=
        hSector F
      rw [hF]
      change _ = ‖((∑' (i : J), ‖H (fun _ => E) i‖ : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]

end TiltedIsing.Impl.RG.Packet3
