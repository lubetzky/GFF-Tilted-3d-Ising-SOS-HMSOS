-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ClusterExpansionInterface

/-!
# Finite polymer deletion bounds

The one-site recursion and the Kotecký–Preiss deletion estimate on the closed unit disc.
-/

public section

noncomputable section

namespace TiltedIsing.Impl.ClusterExpansion

open RGExternalDraft

private theorem compatibleFamily_insert_iff {P : Type} [DecidableEq P]
    {I : PolymerRel P} (hI : HardCore I) {x : P} {S : Finset P} (hx : x ∉ S) :
    compatibleFamily I (insert x S) ↔ compatibleFamily I S ∧ ∀ y ∈ S, ¬ I y x := by
  constructor
  · intro h
    refine ⟨fun y hy z hz hyz => h y (Finset.mem_insert_of_mem hy) z
      (Finset.mem_insert_of_mem hz) hyz, fun y hy => ?_⟩
    exact h y (Finset.mem_insert_of_mem hy) x (Finset.mem_insert_self x S)
      (fun hxy => hx (hxy ▸ hy))
  · rintro ⟨h, hS⟩ y hy z hz hyz
    rcases Finset.mem_insert.mp hy with rfl | hyS
    · rcases Finset.mem_insert.mp hz with rfl | hzS
      · exact (hyz rfl).elim
      · exact fun hz' => hS z hzS (hI.2 _ _ hz')
    · rcases Finset.mem_insert.mp hz with rfl | hzS
      · exact hS y hyS
      · exact h y hyS z hzS hyz

/-- Adding one polymer splits the partition function into contributions without and with it. -/
theorem finitePolymerPartition_insert {P : Type} [DecidableEq P] {I : PolymerRel P}
    [DecidableRel I] (hI : HardCore I) (v : P → ℂ) {x : P} {S : Finset P} (hx : x ∉ S) :
    finitePolymerPartition I v (insert x S) = finitePolymerPartition I v S +
      v x * finitePolymerPartition I v (S.filter fun y => ¬ I y x) := by
  classical
  simp only [finitePolymerPartition]
  rw [Finset.powerset_insert, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image, Finset.mul_sum]
    · refine (Finset.sum_subset (Finset.powerset_mono.mpr (Finset.filter_subset (fun y => ¬ I y x) S))
          (f := fun T => if compatibleFamily I (insert x T) then ∏ y ∈ insert x T, v y else 0)
          ?_).symm.trans ?_
      · intro T hT hT'
        rw [Finset.mem_powerset] at hT hT'
        have hxT : x ∉ T := fun h => hx (hT h)
        rw [ite_eq_right]
        intro h
        exact (hT' fun y hy => Finset.mem_filter.mpr
          ⟨hT hy, (compatibleFamily_insert_iff hI hxT).mp h |>.2 y hy⟩).elim
      · refine Finset.sum_congr rfl fun T hT => ?_
        have hsub := Finset.mem_powerset.mp hT
        have hxT : x ∉ T := fun h => hx (Finset.mem_filter.mp (hsub h)).1
        rw [compatibleFamily_insert_iff hI hxT,
          and_iff_left (fun y hy => (Finset.mem_filter.mp (hsub hy)).2)]
        split_ifs
        · rw [Finset.prod_insert hxT]
        · rw [mul_zero]
    · intro A hA B hB h
      have ha := Finset.notMem_of_mem_powerset_of_notMem hA hx
      have hb := Finset.notMem_of_mem_powerset_of_notMem hB hx
      simpa [ha, hb] using congrArg (fun T : Finset P => T.erase x) h
  · refine Finset.disjoint_left.mpr fun T hT => ?_
    rintro h
    obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp h
    exact Finset.notMem_of_mem_powerset_of_notMem hT hx (Finset.mem_insert_self _ _)

private theorem oneSiteMargin (u : ℝ) : u * Real.exp (-u) ≤ 1 - Real.exp (-u) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) (Real.exp_pos (-u)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith

private theorem oneSiteRatio {q d c : ℂ} {b a : ℝ} (hq : q ≠ 0) (hc : ‖c‖ ≤ b)
    (hd : ‖d / q‖ ≤ Real.exp (a - b * Real.exp a)) :
    q + c * d ≠ 0 ∧ ‖q / (q + c * d)‖ ≤ Real.exp (b * Real.exp a) := by
  let μ := b * Real.exp a
  have hcorr : ‖c * (d / q)‖ ≤ 1 - Real.exp (-μ) := calc
    ‖c * (d / q)‖ = ‖c‖ * ‖d / q‖ := norm_mul _ _
    _ ≤ b * Real.exp (a - μ) :=
      mul_le_mul hc hd (norm_nonneg _) ((norm_nonneg c).trans hc)
    _ = μ * Real.exp (-μ) := by rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
    _ ≤ _ := oneSiteMargin μ
  have hlow : Real.exp (-μ) ≤ ‖1 + c * (d / q)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-(c * (d / q)))
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith
  have hr : (q + c * d) / q = 1 + c * (d / q) := by
    rw [add_div, div_self hq, mul_div_assoc]
  have hp : 0 < ‖(q + c * d) / q‖ := by
    rw [hr]
    exact (Real.exp_pos _).trans_le hlow
  have hne : q + c * d ≠ 0 := fun h => by simp [h] at hp
  refine ⟨hne, ?_⟩
  change ‖q / (q + c * d)‖ ≤ Real.exp μ
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hne), mul_comm (Real.exp μ),
    ← div_le_iff₀ (Real.exp_pos μ), div_eq_mul_inv, ← Real.exp_neg,
    mul_comm ‖q‖, ← le_div_iff₀ (norm_pos_iff.mpr hq), ← norm_div, hr]
  exact hlow

private theorem sum_neighbours_le {P : Type} [Fintype P] {I : PolymerRel P}
    [DecidableRel I] {w : P → ℂ} {a : P → ℝ} (hKP : rootedKPCondition I w a)
    (x : P) :
    ∑ y ∈ Finset.univ.filter (fun y => I y x), ‖w y‖ * Real.exp (a y) ≤ a x := by
  rw [Finset.sum_filter]
  have h := hKP x
  rw [tsum_fintype] at h
  convert h using 1
  exact Finset.sum_congr rfl fun y _ => by by_cases hy : I y x <;> simp [hy]

/-- Under the rooted KP inequality, the partition is nonzero and the ratio for deleting any
finite subset is bounded by the exponential of the sum of its KP weights. -/
theorem finitePolymerPartition_deletion_bound {P : Type} [Fintype P] [DecidableEq P]
    {I : PolymerRel P} (hI : HardCore I) [DecidableRel I] {w : P → ℂ} {a : P → ℝ}
    (hKP : rootedKPCondition I w a) {v : P → ℂ} (hv : ∀ x, ‖v x‖ ≤ ‖w x‖)
    (S : Finset P) :
    finitePolymerPartition I v S ≠ 0 ∧
      ∀ T ⊆ S, ‖finitePolymerPartition I v T / finitePolymerPartition I v S‖ ≤
        Real.exp (∑ x ∈ S \ T, ‖w x‖ * Real.exp (a x)) := by
  classical
  let Q := finitePolymerPartition I v
  let μ := fun x => ‖w x‖ * Real.exp (a x)
  have hμ : ∀ x, 0 ≤ μ x := fun x => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  change Q S ≠ 0 ∧ ∀ T ⊆ S, ‖Q T / Q S‖ ≤ Real.exp (∑ x ∈ S \ T, μ x)
  induction S using Finset.strongInduction with
  | H S ih =>
    have hstep (x : P) (hx : x ∈ S) : Q S ≠ 0 ∧ ‖Q (S.erase x) / Q S‖ ≤ Real.exp (μ x) := by
      let U := S.erase x
      let V := U.filter (fun y => ¬ I y x)
      let N := Finset.univ.filter (fun y => I y x)
      have hU : U ⊂ S := Finset.erase_ssubset hx
      have hV : V ⊆ U := Finset.filter_subset _ _
      have hxN : x ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI.1 x⟩
      have hsub : U \ V ⊆ N.erase x := by
        intro y hy
        obtain ⟨hyU, hyV⟩ := Finset.mem_sdiff.mp hy
        refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyU).1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_⟩⟩
        by_contra hn
        exact hyV (Finset.mem_filter.mpr ⟨hyU, hn⟩)
      have hmass := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hμ y)
      have hN : ∑ y ∈ N, μ y ≤ a x := sum_neighbours_le hKP x
      rw [← Finset.sum_erase_add _ _ hxN] at hN
      have hq : ‖Q V / Q U‖ ≤ Real.exp (a x - μ x) :=
        (ih U hU).2 V hV |>.trans (Real.exp_le_exp.mpr (by linarith))
      have heq : Q S = Q U + v x * Q V := by
        simpa only [Q, U, V, Finset.insert_erase hx] using
          finitePolymerPartition_insert hI v (Finset.notMem_erase x S)
      rw [heq]
      exact oneSiteRatio (ih U hU).1 (hv x) hq
    have hS : Q S ≠ 0 := by
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp [Q, finitePolymerPartition, compatibleFamily]
      · exact (hstep x hx).1
    refine ⟨hS, fun T hT => ?_⟩
    by_cases hEq : T = S
    · subst T
      simp [hS]
    · obtain ⟨x, hxS, hxT⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hT hEq)
      have hTU : T ⊆ S.erase x := fun y hy =>
        Finset.mem_erase.mpr ⟨fun e => hxT (e ▸ hy), hT hy⟩
      obtain ⟨hU, hfirst⟩ := ih (S.erase x) (Finset.erase_ssubset hxS)
      have heq : Q T / Q S = (Q T / Q (S.erase x)) * (Q (S.erase x) / Q S) := by
        field_simp
      have hs : (S \ T).erase x = S.erase x \ T := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        tauto
      rw [heq, norm_mul, ← Finset.sum_erase_add _ _ (Finset.mem_sdiff.mpr ⟨hxS, hxT⟩),
        hs, Real.exp_add]
      exact mul_le_mul (hfirst T hTU) (hstep x hxS).2 (norm_nonneg _) (Real.exp_pos _).le

/-- Deleting the root's whole incompatible neighborhood costs at most the root's KP budget. -/
theorem finitePolymerPartition_neighbourhood_bound {P : Type} [Fintype P]
    {I : PolymerRel P} [DecidableRel I] (hI : HardCore I) {w : P → ℂ} {a : P → ℝ}
    (hKP : rootedKPCondition I w a) {v : P → ℂ} (hv : ∀ x, ‖v x‖ ≤ ‖w x‖) (r : P) :
    ‖finitePolymerPartition I v (Finset.univ.filter fun x => ¬ I x r) /
      finitePolymerPartition I v Finset.univ‖ ≤ Real.exp (a r) := by
  classical
  let T := Finset.univ.filter fun x => ¬ I x r
  have hT : Finset.univ \ T = Finset.univ.filter (fun x => I x r) := by
    ext x
    simp [T]
  apply ((finitePolymerPartition_deletion_bound hI hKP hv Finset.univ).2 T
    (Finset.subset_univ T)).trans
  rw [hT, Real.exp_le_exp]
  exact sum_neighbours_le hKP r

open Classical in
private theorem marked_derivative_sum {P : Type} [Fintype P] [DecidableEq P]
    {I : PolymerRel P} [DecidableRel I] (hI : HardCore I) (w : P → ℂ) (z : ℂ) (r : P) :
    (∑ T ∈ (Finset.univ : Finset P).powerset,
      if compatibleFamily I T ∧ r ∈ T then (∏ y ∈ T.erase r, z * w y) * w r else 0) =
      w r * finitePolymerPartition I (fun y => z * w y) (Finset.univ.filter fun y => ¬ I y r) := by
  classical
  rw [← Finset.sum_filter, finitePolymerPartition, Finset.mul_sum]
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  symm
  have hrestr {T : Finset P}
      (hT : T ∈ ((Finset.univ.filter fun y => ¬ I y r).powerset).filter (compatibleFamily I)) :
      (∀ y ∈ T, ¬ I y r) ∧ r ∉ T := by
    have h (y : P) (hy : y ∈ T) : ¬ I y r := (Finset.mem_filter.mp
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hy)).2
    exact ⟨h, fun hr => h r hr (hI.1 r)⟩
  refine Finset.sum_bij (fun T _ => insert r T) (fun T hT => ?_) (fun T hT U hU he => ?_)
    (fun T hT => ?_) (fun T hT => ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      (compatibleFamily_insert_iff hI (hrestr hT).2).mpr
        ⟨(Finset.mem_filter.mp hT).2, (hrestr hT).1⟩, Finset.mem_insert_self _ _⟩
  · simpa [(hrestr hT).2, (hrestr hU).2] using congrArg (fun S : Finset P => S.erase r) he
  · obtain ⟨hTcompat, hr⟩ := (Finset.mem_filter.mp hT).2
    have ha := (compatibleFamily_insert_iff hI (Finset.notMem_erase r T)).mp
      (show compatibleFamily I (insert r (T.erase r)) by rwa [Finset.insert_erase hr])
    exact ⟨T.erase r, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2 y hy⟩), ha.1⟩,
      Finset.insert_erase hr⟩
  · rw [Finset.erase_insert (hrestr hT).2, mul_comm]

/-- Differentiation in the common activity multiplier marks a polymer and deletes its
incompatible neighbors from the remaining partition. -/
theorem hasDerivAt_finitePolymerPartition {P : Type} [Fintype P] {I : PolymerRel P}
    [DecidableRel I] (hI : HardCore I) (w : P → ℂ) (z : ℂ) :
    HasDerivAt (fun t => finitePolymerPartition I (fun y => t * w y) Finset.univ)
      (∑ r : P, w r * finitePolymerPartition I (fun y => z * w y)
        (Finset.univ.filter fun y => ¬ I y r)) z := by
  classical
  let F := fun (r : P) (T : Finset P) =>
    if compatibleFamily I T ∧ r ∈ T then (∏ y ∈ T.erase r, z * w y) * w r else 0
  have hD (T : Finset P) :
      HasDerivAt (fun t => if compatibleFamily I T then ∏ y ∈ T, t * w y else 0)
        (∑ r : P, F r T) z := by
    by_cases hT : compatibleFamily I T
    · have h := HasDerivAt.fun_finsetProd (u := T) (fun y _ =>
        (hasDerivAt_id z).mul_const (w y))
      have hs : (∑ r ∈ T, (∏ y ∈ T.erase r, z * w y) * w r) = ∑ r : P, F r T := by
        simp only [F, hT, true_and, ← Finset.sum_filter]
        simp
      simpa [hT, smul_eq_mul, hs] using h
    · simpa [F, hT] using (hasDerivAt_const z (0 : ℂ))
  have hs : (∑ T ∈ (Finset.univ : Finset P).powerset, ∑ r : P, F r T) =
      ∑ r : P, w r * finitePolymerPartition I (fun y => z * w y)
        (Finset.univ.filter fun y => ¬ I y r) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => marked_derivative_sum hI w z r
  simpa only [finitePolymerPartition, hs] using
    (HasDerivAt.fun_sum (u := (Finset.univ : Finset P).powerset) fun T _ => hD T)

end TiltedIsing.Impl.ClusterExpansion
