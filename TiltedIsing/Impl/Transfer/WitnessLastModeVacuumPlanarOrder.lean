-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumPlanarColourBound
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumDegreeTail
import TiltedIsing.Impl.RG.JetKernelTreeInfiniteExpansion
import Mathlib.Tactic

/-! # The full planar vacuum coefficient and its finite-degree approximation -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

/-- The pinned planar vacuum at one tuple of complete input degrees.
The indices are shifted by two to match the concrete jet kernel. -/
@[expose] noncomputable def witnessLastModePlanarVacuumDegrees
    (D : AdaptedInfraredCutoffData) (g : Fin 2 → ℝ × ℝ → ℂ) (ρ s cGram : ℝ)
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (degree : Fin (r + 1) → ℕ)
    (bulk : JetKernel p) : ℂ :=
  if ∀ i, Even (degree i + 2) then
    ∑ col : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool,
      witnessLastModePlanarVacuumColour D g ρ s cGram degree col (fun _ => bulk)
  else 0

/-- The complete bulk density at one logarithmic order, before the
shell sum in the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
@[expose] noncomputable def witnessLastModePlanarVacuumOrder
    (D : AdaptedInfraredCutoffData) (g : Fin 2 → ℝ × ℝ → ℂ) (ρ s cGram : ℝ)
    {p : Fin 2 → ℝ × ℝ} (r : ℕ) (bulk : JetKernel p) : ℂ :=
  ∑' degree : Fin (r + 1) → ℕ, witnessLastModePlanarVacuumDegrees D g ρ s cGram degree bulk

/-- The full planar order is absolutely convergent. Its norm costs the
physical scale factor and the logarithmic branching factor. A larger
field radius bounds the part beyond the torus degree box. -/
theorem witnessLastMode_planarVacuumOrder_bound_and_tail
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ κ' ρ ρ' c₁ cΓ cGram Λ : ℝ)
    (g : Fin 2 → ℝ × ℝ → ℂ) (hg : SourceRGShellBounds D k κ c₁ cΓ g) (hcost : cΓ ≤ cGram)
    (hκ' : 0 ≤ κ') (hρ : 0 < ρ) (hr : ρ ≤ ρ') (hΛ : 0 ≤ Λ)
    (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1)
    {p : Fin 2 → ℝ × ℝ} (r d : ℕ) (bulk : JetKernel p) :
    let s := infraredScale D.shell k
    let G := jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value
    bulk.FiniteAt κ' ρ s → bulk.FiniteAt κ' ρ' s →
    (∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ' s z)) →
    (∀ l m, (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ' s z) ≤ Λ / s ^ 2) →
    let cost := s ^ 2 * witnessLastModeVacuumBranching Λ r
    let M := (bulk.normAt κ' ρ s).toReal
    let M' := (bulk.normAt κ' ρ' s).toReal
    Summable (fun degree : Fin (r + 1) → ℕ =>
      ‖witnessLastModePlanarVacuumDegrees D g ρ s cGram degree bulk‖) ∧
    ‖witnessLastModePlanarVacuumOrder D g ρ s cGram r bulk‖ ≤ cost * M ^ (r + 1) ∧
    ‖witnessLastModePlanarVacuumOrder D g ρ s cGram r bulk -
      witnessLastModePlanarVacuumOrderTruncated D g ρ s cGram d r bulk‖ ≤
        (ρ / ρ') ^ (2 * d + 2) * cost * M' ^ (r + 1) := by
  intro s G hbulk hbulk' hsum hline cost M M'
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hρ' := hρ.trans_le hr
  have hbr : 0 ≤ witnessLastModeVacuumBranching Λ r := by
    unfold witnessLastModeVacuumBranching
    split_ifs <;> positivity
  have hcost₀ : 0 ≤ cost := mul_nonneg (sq_nonneg s) hbr
  let F (degree : Fin (r + 1) → ℕ) :=
    witnessLastModePlanarVacuumDegrees D g ρ s cGram degree bulk
  let W (t : ℝ) (f : ℕ) := bulk.oneStepInputDegreeMass κ' t s (f + 2)
  have hW (t : ℝ) (f : ℕ) : 0 ≤ W t f :=
    bulk.oneStepInputDegreeMass_nonneg κ' t s _
  have hpoint (degree : Fin (r + 1) → ℕ) : ‖F degree‖ ≤ cost * ∏ i, W ρ (degree i) := by
    by_cases he : ∀ i, Even (degree i + 2)
    · simp only [F, witnessLastModePlanarVacuumDegrees, ite_eq_left he]
      let mass (col : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool) (i : Fin (r + 1)) :=
        (ρ ^ (degree i + 2) * s ^ (((degree i + 2 : ℕ) : ℝ) / 2 - 2)) *
          (bulk.maskedDegreeNorm κ' s (degree i) (jetKernelOneStepWordColorMask (col i))).toReal
      calc
        _ ≤ ∑ col, ‖witnessLastModePlanarVacuumColour D g ρ s cGram degree col (fun _ => bulk)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ col, cost * ∏ i, mass col i := Finset.sum_le_sum fun col _ => by
          have h := witnessLastMode_planarVacuumColour_le D k κ κ' ρ c₁ cΓ cGram Λ g hg hcost
            hκ' hρ hΛ hreserve degree he col (fun _ => bulk) (fun _ => hbulk) hsum hline
          change ‖witnessLastModePlanarVacuumColour D g ρ s cGram degree col (fun _ => bulk)‖ ≤
            (s ^ 2 * witnessLastModeVacuumBranching Λ r) * ∏ i, mass col i
          rw [mul_right_comm]
          exact h
        _ = _ := by
          rw [← Finset.mul_sum]
          exact congrArg (cost * ·) (witnessLastMode_sum_vacuumColourMass (fun _ => bulk)
            κ' ρ s hρ hs (fun _ => hbulk) degree)
    · simp only [F, witnessLastModePlanarVacuumDegrees, ite_eq_right he, norm_zero]
      exact mul_nonneg hcost₀ (Finset.prod_nonneg fun i _ => hW ρ (degree i))
  have hprod (t : ℝ) (ht : bulk.FiniteAt κ' t s) :
      Summable (fun degree : Fin (r + 1) → ℕ => ∏ i, W t (degree i)) ∧
      (∑' degree : Fin (r + 1) → ℕ, ∏ i, W t (degree i)) =
        (bulk.normAt κ' t s).toReal ^ (r + 1) := by
    have hWsum : Summable (W t) := (summable_nat_add_iff 2).mpr ht.oneStepInputDegreeMass_summable
    have hWtotal : ∑' f, W t f = (bulk.normAt κ' t s).toReal := by
      have hzero : (∑ f ∈ Finset.range 2, bulk.oneStepInputDegreeMass κ' t s f) = 0 := by
        apply Finset.sum_eq_zero
        intro f hf
        have hf' := Finset.mem_range.mp hf
        simp [JetKernel.oneStepInputDegreeMass, show ¬ 2 ≤ f by omega]
      have hsplit := ht.oneStepInputDegreeMass_summable.sum_add_tsum_nat_add 2
      simpa only [hzero, zero_add, ht.tsum_oneStepInputDegreeMass] using hsplit
    have h := jetKernelTree_finPi_product_hasSum (r + 1) (fun _ => ℕ)
      (fun _ f => (W t f : ℂ)) (fun _ => by
        simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW t _)] using hWsum)
    have hnorm (f : Fin (r + 1) → ℕ) : ‖∏ i, (W t (f i) : ℂ)‖ = ∏ i, W t (f i) := by
      simp only [norm_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW t _)]
    refine ⟨h.1.congr hnorm, ?_⟩
    have heq := Complex.reCLM.hasSum h.2
    have hcast : (∑' f, (W t f : ℂ)) = (∑' f, W t f : ℝ) :=
      (Complex.ofRealCLM.hasSum hWsum.hasSum).tsum_eq
    simpa only [Function.comp_def, ← Complex.ofReal_prod, Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.ofReal_re,
      hcast, hWtotal, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using heq.tsum_eq
  have hmajor := (hprod ρ hbulk).1.mul_left cost
  have hF : Summable (fun f => ‖F f‖) :=
    hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  refine ⟨hF, ?_, ?_⟩
  · change ‖∑' f, F f‖ ≤ _
    refine (norm_tsum_le_tsum_norm hF).trans ((hF.tsum_le_tsum hpoint hmajor).trans_eq ?_)
    rw [tsum_mul_left, (hprod ρ hbulk).2]
  · let e : (Fin (r + 1) → Fin (2 * d)) ↪ (Fin (r + 1) → ℕ) :=
      ⟨fun f i => (f i).val, fun _ _ h => funext fun i => Fin.ext (congrFun h i)⟩
    let box := (Finset.univ : Finset (Fin (r + 1) → Fin (2 * d))).map e
    have hbox (f : Fin (r + 1) → ℕ) (hf : f ∉ box) :
        ∃ i, 2 * d ≤ f i := by
      by_contra! he
      exact hf (Finset.mem_map.mpr ⟨fun i => ⟨f i, he i⟩, Finset.mem_univ _, rfl⟩)
    have htrunc :
        witnessLastModePlanarVacuumOrderTruncated D g ρ s cGram d r bulk = ∑ f ∈ box, F f := by
      rw [Finset.sum_map]
      rfl
    let t := ρ / ρ'
    have ht : 0 ≤ t := div_nonneg hρ.le hρ'.le
    have ht₁ : t ≤ 1 := (div_le_one hρ').mpr hr
    let A (f : Fin (r + 1) → ℕ) := (t ^ (2 * d + 2) * cost) * ∏ i, W ρ' (f i)
    have hA : Summable A := (hprod ρ' hbulk').1.mul_left _
    have hout (f : {f // f ∉ box}) : ‖F f.val‖ ≤ A f.val := by
      obtain ⟨i, hi⟩ := hbox f.val f.property
      have hle : 2 * d + 2 ≤ ∑ j, (f.val j + 2) :=
        (Nat.add_le_add_right hi 2).trans
          (Finset.single_le_sum (fun j _ => Nat.zero_le (f.val j + 2)) (Finset.mem_univ i))
      refine (hpoint f.val).trans ?_
      have heq (j : Fin (r + 1)) : W ρ (f.val j) = t ^ (f.val j + 2) * W ρ' (f.val j) :=
        witnessLastMode_vacuumDegreeMass_change_radius bulk κ' ρ ρ' s hρ.le hρ' hs _
      change cost * (∏ j, W ρ (f.val j)) ≤ (t ^ (2 * d + 2) * cost) * ∏ j, W ρ' (f.val j)
      simp only [heq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [mul_comm (t ^ (2 * d + 2)) cost, mul_assoc cost]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht ht₁ hle)
          (Finset.prod_nonneg fun j _ => hW ρ' (f.val j))) hcost₀
    change ‖(∑' f, F f) - _‖ ≤ _
    rw [htrunc, ← hF.of_norm.sum_add_tsum_subtype_compl box, add_sub_cancel_left]
    have hsF : Summable (fun f : {f // f ∉ box} => ‖F f.val‖) :=
      hF.comp_injective Subtype.val_injective
    have hsA : Summable (fun f : {f // f ∉ box} => A f.val) :=
      hA.comp_injective Subtype.val_injective
    have htail : (∑' f : {f // f ∉ box}, ‖F f.val‖) ≤ ∑' f : {f // f ∉ box}, A f.val :=
      hsF.tsum_le_tsum hout hsA
    refine (norm_tsum_le_tsum_norm hsF).trans (htail.trans ?_)
    have hsub : (∑' f : {f // f ∉ box}, A f.val) ≤ ∑' f, A f := by
      rw [← hA.sum_add_tsum_subtype_compl box]
      apply le_add_of_nonneg_left
      exact Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (pow_nonneg ht _) hcost₀)
        (Finset.prod_nonneg fun i _ => hW ρ' (j i))
    exact hsub.trans_eq (by dsimp [A, M']; rw [tsum_mul_left, (hprod ρ' hbulk').2])

end TiltedIsing.Impl.Transfer
