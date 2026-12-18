-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.ActivitiesBudgetArrows

@[expose] public section

namespace TiltedIsing.Impl.Tetris

open scoped Classical

private theorem budgetSupport_connected (D : Finset Square) (hne : D.Nonempty)
    (hconn : SqStarConnected (D : Set Square)) :
    (sqStarGraph.induce (D : Set Square)).Connected := by
  haveI : Nonempty (D : Set Square) := Set.nonempty_coe_sort.mpr hne.to_set
  constructor
  intro a b
  apply (SimpleGraph.reachable_iff_reflTransGen _ _).mpr
  have hp := hconn a.2 b.2
  have liftPath : ∀ {x y : Square},
      Relation.ReflTransGen (fun x y => x ∈ D ∧ y ∈ D ∧ SqStarAdj x y) x y →
      ∀ (hx : x ∈ D) (hy : y ∈ D),
        Relation.ReflTransGen (sqStarGraph.induce (D : Set Square)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hp
    induction hp with
    | refl => intro hx hy; exact .refl
    | @tail y z hp hyz ih =>
      intro hx hz
      exact (ih hx hyz.1).tail hyz.2.2
  exact liftPath hp a.2 b.2

/-- The connected support carrier used by the rooted count contains every budget support. -/
theorem budgetSupport_mem_allowed (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) (D : Finset Square)
    (hD : IsBudgetSupport h W D) : D ∈ allowedDefectSupports h W D.card :=
  ⟨rfl, hD.1, budgetSupport_connected D hD.1 hD.2.1, budgetSupport_dot_mem h W D hD⟩

private theorem budgetSupport_card_le (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) (D : Finset Square)
    (hD : IsBudgetSupport h W D) : D.card ≤ W.card := by
  apply (Finset.card_le_card_of_injOn (sosReferenceDot h)
    (fun x hx => budgetSupport_dot_mem h W D hD x hx) ?_)
  intro x hx y hy heq
  exact congrArg referencePlaquetteSquare heq

/-- Grouping the finite support sum by cardinality embeds it in the rooted-support sum
of the proof of Proposition 2.14 [`prop:positive-budget`]. This statement keeps the summability needed for the real series explicit. -/
theorem budgetSupportWeightSum_le (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) (β : ℝ)
    (hsum : Summable (fun n : ℕ =>
      ((allowedDefectSupports h W (n + 1)).ncard : ℝ) *
        Real.exp (-β) ^ (n + 1))) :
    (∑ D ∈ budgetSupports h W, Real.exp (-β * (D.card : ℝ))) ≤
      defectSupportWeightSum h W β := by
  classical
  let S := budgetSupports h W
  let f : ℕ → ℝ := fun n =>
    ((allowedDefectSupports h W (n + 1)).ncard : ℝ) * Real.exp (-β) ^ (n + 1)
  have hmaps (D : Finset Square) (hD : D ∈ S) : D.card - 1 ∈ Finset.range W.card := by
    have ha := (mem_budgetSupports h W D).mp hD
    have hc := budgetSupport_card_le h W D ha
    have hn := Finset.card_pos.mpr ha.1
    exact Finset.mem_range.mpr (by omega)
  have hgroup := Finset.sum_fiberwise_of_maps_to hmaps
    (fun D : Finset Square => Real.exp (-β * (D.card : ℝ)))
  rw [← hgroup]
  apply (Finset.sum_le_sum ?_).trans
    (hsum.sum_le_tsum (Finset.range W.card) (fun _ _ => by positivity))
  intro n hn
  have hsub : (↑(S.filter fun D => D.card - 1 = n) : Set (Finset Square)) ⊆
      allowedDefectSupports h W (n + 1) := by
    intro D hD
    obtain ⟨hD, hc⟩ := Finset.mem_filter.mp hD
    have ha := (mem_budgetSupports h W D).mp hD
    have hpos := Finset.card_pos.mpr ha.1
    have hcard : D.card = n + 1 := by omega
    simpa [hcard] using budgetSupport_mem_allowed h W D ha
  have hfinite : (allowedDefectSupports h W (n + 1)).Finite := by
    apply (W.image referencePlaquetteSquare).powerset.finite_toSet.subset
    intro D hD
    apply Finset.mem_powerset.mpr
    intro x hx
    exact Finset.mem_image.mpr ⟨sosReferenceDot h x, hD.2.2.2 x hx, rfl⟩
  have hcard : ((S.filter fun D => D.card - 1 = n).card : ℝ) ≤
      ((allowedDefectSupports h W (n + 1)).ncard : ℝ) := by
    have hn := Set.ncard_le_ncard hsub hfinite
    rw [Set.ncard_coe_finset] at hn
    exact_mod_cast hn
  have heq : (∑ D ∈ S.filter (fun D => D.card - 1 = n),
      Real.exp (-β * (D.card : ℝ))) =
      (S.filter fun D => D.card - 1 = n).card * Real.exp (-β) ^ (n + 1) := by
    have hterm (D : Finset Square) (hD : D ∈ S.filter fun D => D.card - 1 = n) :
        Real.exp (-β * (D.card : ℝ)) = Real.exp (-β) ^ (n + 1) := by
      obtain ⟨hD, hc⟩ := Finset.mem_filter.mp hD
      have hp := Finset.card_pos.mpr ((mem_budgetSupports h W D).mp hD).1
      have hcard : D.card = n + 1 := by omega
      rw [hcard, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [Finset.sum_congr rfl hterm]
    simp
  rw [heq]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- The finite support-energy sum is exponentially small, with absolute constants, by the
rooted-support estimate (the proof of Proposition 2.14 [`prop:positive-budget`]). -/
theorem budgetSupportWeight_bound :
    ∃ C β₀ : ℝ, 0 < C ∧ ∀ (h : Square → ℤ)
      (W : Finset (ReferencePlaquette (sosSpin h))) (β : ℝ), β₀ ≤ β →
      2 * (∑ D ∈ budgetSupports h W, Real.exp (-β * (D.card : ℝ))) ≤
        C * Real.exp (-β) * W.card := by
  obtain ⟨C, β₀, hC, hcount, hbound⟩ := supportCount
  refine ⟨C, max β₀ 128, hC, ?_⟩
  intro h W β hβ
  have hβ128 : 128 ≤ β := (le_max_right _ _).trans hβ
  have hexp : Real.exp (-β) < (64 : ℝ)⁻¹ := by
    calc
      Real.exp (-β) ≤ Real.exp (-128) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 128)⁻¹ := Real.exp_neg _
      _ < (64 : ℝ)⁻¹ := by
        apply (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr
        nlinarith [Real.add_one_le_exp (128 : ℝ)]
  have hr : 64 * Real.exp (-β) < 1 := by linarith
  have hgeom : Summable (fun n : ℕ => (W.card : ℝ) *
      (64 * Real.exp (-β)) ^ (n + 1)) := by
    have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ 64 * Real.exp (-β)) hr
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
      hg.mul_left ((W.card : ℝ) * (64 * Real.exp (-β)))
  have hs : Summable (fun n : ℕ =>
      ((allowedDefectSupports h W (n + 1)).ncard : ℝ) * Real.exp (-β) ^ (n + 1)) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) ?_ hgeom
    intro n
    have hc : ((allowedDefectSupports h W (n + 1)).ncard : ℝ) ≤
        W.card * (64 : ℝ) ^ (n + 1) := by exact_mod_cast hcount h W (n + 1)
    calc
      _ ≤ (W.card * (64 : ℝ) ^ (n + 1)) * Real.exp (-β) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by rw [mul_pow]; ring
  exact (mul_le_mul_of_nonneg_left (budgetSupportWeightSum_le h W β hs) (by norm_num)).trans
    (hbound h W β ((le_max_left _ _).trans hβ))

end TiltedIsing.Impl.Tetris

end
