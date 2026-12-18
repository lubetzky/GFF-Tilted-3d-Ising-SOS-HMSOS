-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarHistoryIncomingReserve
import TiltedIsing.Impl.RG.ReferencePlanarWindingReserve
import TiltedIsing.Impl.RG.ReferencePlanarHistoryLineProduct

/-! # Paying the whole winding reserve on the unfolded planar chart -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

/-- A tested history on the unfolded chart absorbs the winding reserve
into its incoming Steiner weights and its actual planar selected lines. -/
theorem referencePlanar_historyTest_weight_absorb
    {b q n : ℕ} (a : GaussianOccurrenceFamily (Fin (b+1)) (q+q+n))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (b+1)) (f g : Fin (b+1) → ℕ)
    (pick : Fin (q+q+n) ≃ Σ i, Fin (f i)) (owner_place : ∀ k, a.owner k = (pick k).1)
    (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) (hf : ∀ i, 0 < f i + g i)
    (z : Fin (b+1) → ℝ × ℝ) (L : ℝ) [Fact (0 < L)] (κ c : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (j : Fin n ⊕ Fin 0) (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (K : ℝ) (hK : 0 ≤ K)
    (hF : ∀ x, ‖F x‖ₑ ≤ ENNReal.ofReal K * referenceUV_torusSteinerWeight L κ x) :
    let S := H.1.val
    let field (k : Fin (q+q+n)) := v (pick k).1 (.inl (pick k).2)
    let p k := field k + z (a.owner k)
    let x (i : Fin q) := p (Fin.castAdd n (Fin.castAdd q i))
    let y (i : Fin q) := p (Fin.castAdd n (Fin.natAdd q i))
    let d (k : Fin S.toList.length) :=
      x (jetKernelOneStepHistoryBlackEmbedding H.2.val k) -
        y (jetKernelOneStepHistoryWhiteEmbedding H.2.val k)
    let out : (Fin n ⊕ Fin 0) → ℝ × ℝ := Sum.elim (fun i : Fin n => p (Fin.natAdd (q+q) i)) Fin.elim0
    let blocks (i : Fin (b+1)) := √(Metric.diam (Set.range (fun k => p ((a.words i).get k))))
    let len := (∑ i, blocks i) + ∑ k, √‖d k‖
    ‖referenceUV_liftSign (referenceUV_wrapImages L j out) * F (referenceUV_wrapReanchor L j out)‖ *
      Real.exp (c*len) ≤ (K * ∏ i, referenceUV_steinerWeight (κ+c/2) (Finset.univ.image (v i))) *
        ∏ k, referenceUV_steinerEdgeWeight (κ+c/2) (d k) 0 := by
  classical
  intro S field p x y d out blocks len
  letI : Fact (0 < (1 : ℝ) * L) := ⟨by simpa only [one_mul] using (inferInstance : Fact (0 < L)).out⟩
  have hF₁ (x : (Fin n ⊕ Fin 0) → ℝ × ℝ) :
      ‖F x‖ₑ ≤ ENNReal.ofReal K * referenceUV_torusSteinerWeight (1*L) κ (fun i => (1 : ℝ) • x i) := by
    simpa only [one_mul, one_smul] using hF x
  have htest := referencePlanar_historyTest_weight_le_placedTree a H root f g pick owner_place
    (Fin.elim0 : Fin 0 → Σ i, Fin (g i)) v z L 1 κ hκ j F K hK hF₁
  let I := {i : Fin (b+1) // i ≠ root}
  let e := jetKernelOneStepParentLineIndex S H.1.property root
  let W (i : Fin (b+1)) (κ' : ℝ) := referenceUV_steinerWeight κ' (Finset.univ.image (v i))
  let E (κ' : ℝ) := ∏ k, referenceUV_steinerEdgeWeight κ' (d k) (0 : ℝ × ℝ)
  have htest' : ‖referenceUV_liftSign (referenceUV_wrapImages L j out) *
      F (referenceUV_wrapReanchor L j out)‖ ≤ (K * ∏ i, W i κ) * E κ := by
    have hprod : (∏ i : I, referenceUV_steinerEdgeWeight κ (d (e i)) (0 : ℝ × ℝ)) = E κ :=
      Fintype.prod_equiv e _ _ (fun _ => rfl)
    have hpoint (i : I) := referencePlanar_historyLine_displacement a H root field z i
    dsimp only at htest
    simp only [one_smul] at htest
    have ho : Sum.elim (fun i : Fin n => p (Fin.natAdd (q+q) i))
          (fun i : Fin 0 => v (Fin.elim0 i : Σ a, Fin (g a)).1
            (.inr (Fin.elim0 i : Σ a, Fin (g a)).2) + z (Fin.elim0 i : Σ a, Fin (g a)).1) = out := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact Fin.elim0 i
    have hout :
        Sum.elim (fun i : Fin n => field (Fin.natAdd (q+q) i) + z (a.owner (Fin.natAdd (q+q) i)))
          (fun i : Fin 0 => v (Fin.elim0 i : Σ a, Fin (g a)).1
            (.inr (Fin.elim0 i : Σ a, Fin (g a)).2) + z (Fin.elim0 i : Σ a, Fin (g a)).1) = out := ho
    simp only [field] at hout
    rw [hout] at htest
    convert htest using 1
    rw [← hprod]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    exact hpoint i
  have hblocks : (∏ i, W i κ) * Real.exp (c * ∑ i, blocks i) ≤ ∏ i, W i (κ+c/2) := by
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => by unfold W referenceUV_steinerWeight; positivity)
      (fun i _ => referencePlanar_historyWordWeight_absorb a f g pick owner_place v hf z κ c hc i)
  have hE : E κ * Real.exp (c * ∑ k, √‖d k‖) = E (κ+c/2) := by
    have he := referencePlanar_winding_edgeWeight_absorb 1 κ c zero_le_one d 0
    simpa only [one_mul, one_smul, zero_add, mul_zero, Real.exp_zero, mul_one, E, mul_comm] using he
  calc
    _ ≤ ((K * ∏ i, W i κ) * E κ) * Real.exp (c*len) :=
      mul_le_mul_of_nonneg_right htest' (Real.exp_nonneg _)
    _ = K * ((∏ i, W i κ) * Real.exp (c * ∑ i, blocks i)) * E (κ+c/2) := by
      unfold len
      rw [mul_add, Real.exp_add, ← hE]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hblocks hK)
      (by unfold E referenceUV_steinerEdgeWeight; positivity)

end TiltedIsing.Impl.RG
