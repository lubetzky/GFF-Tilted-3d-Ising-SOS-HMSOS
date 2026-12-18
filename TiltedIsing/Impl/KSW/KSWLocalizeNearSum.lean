-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWLocalizeCellMean
public import TiltedIsing.Impl.KSW.KSWGridInvQuartic

/-! # KSW Lemma 6.3: the near-node sum (abstract form)

For a node, the lattice points `Q` of the model square and an admissible subset `V`: the sum of the
Simpson-minus-mean errors of `f = log P_skew` over `Q` differs from that of `g = log P̃` over `V` by at
most `36 Kc h²/μ² + 36 Kt μ³/h²`, given the cell estimates away from the node (`Kc`), the Taylor
comparison (`Kt`) and the cell-mean comparison (`Kt`) of the previous modules. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Set
open scoped Classical

noncomputable section

/-- Number of points of the model grid in a square of sup-radius `μ`. -/
theorem ksw_grid_card_le (T : Finset (ℝ × ℝ)) {h φ ψ μ : ℝ} (hh : 0 < h) (hμ : 0 ≤ μ)
    (hgrid : ∀ p ∈ T, ∃ i j : ℤ, p = (h * ((i : ℝ) + φ), h * ((j : ℝ) + ψ)))
    (hT : ∀ p ∈ T, |p.1| ≤ μ ∧ |p.2| ≤ μ) :
    (T.card : ℝ) ≤ (2 * (μ / h) + 1) ^ 2 := by
  choose! I J hIJ using hgrid
  have hinj : Set.InjOn (fun p : ℝ × ℝ => (I p, J p)) (T : Set (ℝ × ℝ)) := by
    intro p hp q hq hpq
    have h1 := hIJ p hp
    have h2 := hIJ q hq
    have := Prod.mk.inj hpq
    rw [h1, h2, this.1, this.2]
  have ha : 0 ≤ μ / h := by positivity
  have hsub : T.image (fun p => (I p, J p)) ⊆
      Finset.Icc ⌈-(μ / h) - φ⌉ ⌊μ / h - φ⌋ ×ˢ Finset.Icc ⌈-(μ / h) - ψ⌉ ⌊μ / h - ψ⌋ := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b1, b2⟩ := hT p hp
    have e := hIJ p hp
    rw [e] at b1 b2
    simp only at b1 b2
    have c1 : |(I p : ℝ) + φ| ≤ μ / h := by
      rw [le_div_iff₀ hh]
      rw [abs_mul, abs_of_pos hh] at b1
      linarith
    have c2 : |(J p : ℝ) + ψ| ≤ μ / h := by
      rw [le_div_iff₀ hh]
      rw [abs_mul, abs_of_pos hh] at b2
      linarith
    obtain ⟨c1a, c1b⟩ := abs_le.1 c1
    obtain ⟨c2a, c2b⟩ := abs_le.1 c2
    refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩
    · exact Int.ceil_le.2 (by simp only; linarith)
    · exact Int.le_floor.2 (by simp only; linarith)
    · exact Int.ceil_le.2 (by simp only; linarith)
    · exact Int.le_floor.2 (by simp only; linarith)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_product] at hc
  have k1 := ksw_card_abs_le φ (μ / h) ha
  have k2 := ksw_card_abs_le ψ (μ / h) ha
  calc (T.card : ℝ) ≤ ((((Finset.Icc ⌈-(μ / h) - φ⌉ ⌊μ / h - φ⌋).card *
        (Finset.Icc ⌈-(μ / h) - ψ⌉ ⌊μ / h - ψ⌋).card : ℕ)) : ℝ) := by exact_mod_cast hc
    _ ≤ (2 * (μ / h) + 1) * (2 * (μ / h) + 1) := by
        push_cast; exact mul_le_mul k1 k2 (by positivity) (by positivity)
    _ = _ := by ring

/-- Simpson stencils of two functions that differ by at most `M` at the nine stencil points. -/
theorem ksw_simp2_sub_le {f g : ℝ → ℝ → ℝ} {x y h M : ℝ}
    (hM : ∀ a b : ℝ, (a = -h ∨ a = 0 ∨ a = h) → (b = -h ∨ b = 0 ∨ b = h) →
      |f (x + a) (y + b) - g (x + a) (y + b)| ≤ M) :
    |kswSimp2 f x y h - kswSimp2 g x y h| ≤ M := by
  rw [ksw_simp2_expand, ksw_simp2_expand]
  have k := fun a b ha hb => abs_le.1 (hM a b ha hb)
  have k1 := k (-h) (-h) (Or.inl rfl) (Or.inl rfl)
  have k2 := k (-h) 0 (Or.inl rfl) (Or.inr (Or.inl rfl))
  have k3 := k (-h) h (Or.inl rfl) (Or.inr (Or.inr rfl))
  have k4 := k 0 (-h) (Or.inr (Or.inl rfl)) (Or.inl rfl)
  have k5 := k 0 0 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  have k6 := k 0 h (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  have k7 := k h (-h) (Or.inr (Or.inr rfl)) (Or.inl rfl)
  have k8 := k h 0 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
  have k9 := k h h (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
  simp only [add_zero, ← sub_eq_add_neg] at k1 k2 k3 k4 k5 k6 k7 k8 k9
  rw [abs_le]
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2, k5.1, k5.2, k6.1, k6.2,
    k7.1, k7.2, k8.1, k8.2, k9.1, k9.2]

/-- Per-node estimate: lattice points `Q` of the model square `[-1/2,1/2]²`, admissible `V`. -/
theorem ksw_near_node_sum {f g : ℝ → ℝ → ℝ} {Kc Kt h φ ψ μ : ℝ} (hh : 0 < h) (h4μ : 4 * h ≤ μ)
    (hμ : μ ≤ 1 / 4) (hKc : 0 ≤ Kc) (hKt : 0 ≤ Kt)
    (hcf : ∀ x y : ℝ, 4 * h ≤ max |x| |y| → max |x| |y| ≤ 1 / 2 →
      |kswCellAvg2 f x y h - kswSimp2 f x y h| ≤ Kc * h ^ 4 / max |x| |y| ^ 4)
    (hcg : ∀ x y : ℝ, 4 * h ≤ max |x| |y| → max |x| |y| ≤ 1 / 2 →
      |kswCellAvg2 g x y h - kswSimp2 g x y h| ≤ Kc * h ^ 4 / max |x| |y| ^ 4)
    (hS4 : ∀ x y : ℝ, max |x| |y| ≤ 3 / 4 → |f x y - g x y| ≤ Kt * max |x| |y|)
    (hcm : ∀ x y : ℝ, max |x| |y| + h ≤ 3 / 4 →
      |kswCellAvg2 f x y h - kswCellAvg2 g x y h| ≤ Kt * (max |x| |y| + h))
    (Q V : Finset (ℝ × ℝ))
    (hQ : ∀ w ∈ Q, (∃ i j : ℤ, w = (h * ((i : ℝ) + φ), h * ((j : ℝ) + ψ))) ∧
      |w.1| ≤ 1 / 2 ∧ |w.2| ≤ 1 / 2)
    (hVQ : V ⊆ Q) (hadm : ∀ w ∈ Q, |w.1| ≤ μ → |w.2| ≤ μ → w ∈ V) :
    |∑ w ∈ Q, (kswSimp2 f w.1 w.2 h - kswCellAvg2 f w.1 w.2 h) -
        ∑ w ∈ V, (kswSimp2 g w.1 w.2 h - kswCellAvg2 g w.1 w.2 h)| ≤
      36 * Kc * h ^ 2 / μ ^ 2 + 36 * Kt * μ ^ 3 / h ^ 2 := by
  have hμ0 : 0 < μ := by linarith
  set ef : ℝ × ℝ → ℝ := fun w => kswSimp2 f w.1 w.2 h - kswCellAvg2 f w.1 w.2 h with hef
  set eg : ℝ × ℝ → ℝ := fun w => kswSimp2 g w.1 w.2 h - kswCellAvg2 g w.1 w.2 h with heg
  set tt : ℝ × ℝ → ℝ := fun w => max |w.1| |w.2| with htt
  set S := Q.filter (fun w => μ < tt w) with hSdef
  set T := Q.filter (fun w => ¬ μ < tt w) with hTdef
  have hTV : T ⊆ V := by
    intro w hw
    obtain ⟨hwQ, hwt⟩ := Finset.mem_filter.1 hw
    have hwt' : tt w ≤ μ := not_lt.1 hwt
    exact hadm w hwQ ((le_max_left _ _).trans hwt') ((le_max_right _ _).trans hwt')
  have hVfilt : V.filter (fun w => ¬ μ < tt w) = T := by
    ext w
    simp only [Finset.mem_filter, hTdef]
    constructor
    · rintro ⟨a, b⟩; exact ⟨hVQ a, b⟩
    · rintro ⟨a, b⟩; exact ⟨hTV (Finset.mem_filter.2 ⟨a, b⟩), b⟩
  have hsplitQ : ∑ w ∈ Q, ef w = ∑ w ∈ S, ef w + ∑ w ∈ T, ef w :=
    (Finset.sum_filter_add_sum_filter_not Q _ ef).symm
  have hsplitV : ∑ w ∈ V, eg w = ∑ w ∈ V.filter (fun w => μ < tt w), eg w + ∑ w ∈ T, eg w := by
    rw [← hVfilt]; exact (Finset.sum_filter_add_sum_filter_not V _ eg).symm
  have hVS : V.filter (fun w => μ < tt w) ⊆ S := by
    intro w hw
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hw
    exact Finset.mem_filter.2 ⟨hVQ a, b⟩
  -- far part
  have hfar : ∀ w ∈ S, |ef w| ≤ Kc * h ^ 4 / tt w ^ 4 ∧ |eg w| ≤ Kc * h ^ 4 / tt w ^ 4 := by
    intro w hw
    obtain ⟨hwQ, hwt⟩ := Finset.mem_filter.1 hw
    obtain ⟨-, h1, h2⟩ := hQ w hwQ
    have ht1 : 4 * h ≤ max |w.1| |w.2| := by simp only [htt] at hwt; linarith
    have ht2 : max |w.1| |w.2| ≤ 1 / 2 := max_le h1 h2
    refine ⟨?_, ?_⟩
    · simp only [hef, htt]; rw [abs_sub_comm]; exact hcf w.1 w.2 ht1 ht2
    · simp only [heg, htt]; rw [abs_sub_comm]; exact hcg w.1 w.2 ht1 ht2
  have hsumS : ∑ w ∈ S, Kc * h ^ 4 / tt w ^ 4 ≤ 18 * Kc * h ^ 2 / μ ^ 2 := by
    have key := ksw_grid_inv_quartic_points S h φ ψ μ hh (by linarith)
      (fun w hw => (hQ w (Finset.mem_filter.1 hw).1).1) (fun w hw => (Finset.mem_filter.1 hw).2.le)
    have e : ∑ w ∈ S, Kc * h ^ 4 / tt w ^ 4 = Kc * h ^ 4 * ∑ w ∈ S, (tt w ^ 4)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_; rw [div_eq_mul_inv]
    rw [e]
    calc Kc * h ^ 4 * ∑ w ∈ S, (tt w ^ 4)⁻¹ ≤ Kc * h ^ 4 * (18 * (h ^ 2)⁻¹ * (μ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 18 * Kc * h ^ 2 / μ ^ 2 := by field_simp
  have hfarS : |∑ w ∈ S, ef w - ∑ w ∈ V.filter (fun w => μ < tt w), eg w| ≤
      36 * Kc * h ^ 2 / μ ^ 2 := by
    refine (abs_sub _ _).trans ?_
    have a1 : |∑ w ∈ S, ef w| ≤ ∑ w ∈ S, Kc * h ^ 4 / tt w ^ 4 :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw => (hfar w hw).1)
    have a2 : |∑ w ∈ V.filter (fun w => μ < tt w), eg w| ≤ ∑ w ∈ S, Kc * h ^ 4 / tt w ^ 4 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun w hw => (hfar w (hVS hw)).2).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg hVS fun w hw _ => ?_
      have : 0 ≤ tt w := (abs_nonneg _).trans (le_max_left _ _)
      positivity
    have e36 : 36 * Kc * h ^ 2 / μ ^ 2 = 2 * (18 * Kc * h ^ 2 / μ ^ 2) := by ring
    linarith
  -- near part
  have hnear : ∀ w ∈ T, |ef w - eg w| ≤ 4 * Kt * μ := by
    intro w hw
    obtain ⟨hwQ, hwt⟩ := Finset.mem_filter.1 hw
    have hwt' : max |w.1| |w.2| ≤ μ := not_lt.1 hwt
    have hbd : ∀ a b : ℝ, (a = -h ∨ a = 0 ∨ a = h) → (b = -h ∨ b = 0 ∨ b = h) →
        max |w.1 + a| |w.2 + b| ≤ max |w.1| |w.2| + h := by
      intro a b ha hb
      have ha' : |a| ≤ h := by rcases ha with rfl | rfl | rfl <;> simp [abs_of_pos hh, hh.le]
      have hb' : |b| ≤ h := by rcases hb with rfl | rfl | rfl <;> simp [abs_of_pos hh, hh.le]
      refine max_le ?_ ?_
      · exact (abs_add_le _ _).trans (by linarith [le_max_left |w.1| |w.2|])
      · exact (abs_add_le _ _).trans (by linarith [le_max_right |w.1| |w.2|])
    have hsimp : |kswSimp2 f w.1 w.2 h - kswSimp2 g w.1 w.2 h| ≤ 2 * Kt * μ := by
      refine ksw_simp2_sub_le fun a b ha hb => ?_
      refine (hS4 _ _ (by linarith [hbd a b ha hb])).trans ?_
      have := hbd a b ha hb
      nlinarith
    have hav : |kswCellAvg2 f w.1 w.2 h - kswCellAvg2 g w.1 w.2 h| ≤ 2 * Kt * μ := by
      refine (hcm _ _ (by linarith)).trans ?_
      nlinarith
    have : ef w - eg w = (kswSimp2 f w.1 w.2 h - kswSimp2 g w.1 w.2 h) -
        (kswCellAvg2 f w.1 w.2 h - kswCellAvg2 g w.1 w.2 h) := by simp only [hef, heg]; ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    linarith
  have hcardT : (T.card : ℝ) ≤ 9 * μ ^ 2 / h ^ 2 := by
    have := ksw_grid_card_le T (φ := φ) (ψ := ψ) hh hμ0.le
      (fun w hw => (hQ w (Finset.mem_filter.1 hw).1).1) (fun w hw => by
        have := not_lt.1 (Finset.mem_filter.1 hw).2
        exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩)
    refine this.trans ?_
    have hμh : 1 ≤ μ / h := by rw [le_div_iff₀ hh]; linarith
    have : 2 * (μ / h) + 1 ≤ 3 * (μ / h) := by linarith
    calc (2 * (μ / h) + 1) ^ 2 ≤ (3 * (μ / h)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) this 2
      _ = 9 * μ ^ 2 / h ^ 2 := by field_simp; norm_num
  have hnearS : |∑ w ∈ T, ef w - ∑ w ∈ T, eg w| ≤ 36 * Kt * μ ^ 3 / h ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hnear).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (T.card : ℝ) * (4 * Kt * μ) ≤ 9 * μ ^ 2 / h ^ 2 * (4 * Kt * μ) :=
          mul_le_mul_of_nonneg_right hcardT (by positivity)
      _ = 36 * Kt * μ ^ 3 / h ^ 2 := by ring
  rw [hsplitQ, hsplitV]
  have e : ∑ w ∈ S, ef w + ∑ w ∈ T, ef w -
      (∑ w ∈ V.filter (fun w => μ < tt w), eg w + ∑ w ∈ T, eg w) =
      (∑ w ∈ S, ef w - ∑ w ∈ V.filter (fun w => μ < tt w), eg w) +
        (∑ w ∈ T, ef w - ∑ w ∈ T, eg w) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add hfarS hnearS)

section Concrete

variable {P : TorusPoint → ℝ} {m : ℕ} {zeros : Fin (m + 1) → TorusPoint}
  {H : Fin (m + 1) → Hessian}

/-- Arithmetic of `h = 1/n`, `μ = n^{-4/5}`: `36 Kc h²/μ² + 36 Kt μ³/h² = 36 (Kc+Kt) n^{-2/5}`
and `4h ≤ μ ≤ 1/4` for `n ≥ 1024`. -/
theorem ksw_scale_arith {n : ℕ} (hn : 1024 ≤ n) :
    4 * (1 / (n : ℝ)) ≤ (n : ℝ) ^ (-(4 / 5) : ℝ) ∧ (n : ℝ) ^ (-(4 / 5) : ℝ) ≤ 1 / 4 ∧
      ∀ Kc Kt : ℝ, 36 * Kc * (1 / (n : ℝ)) ^ 2 / ((n : ℝ) ^ (-(4 / 5) : ℝ)) ^ 2 +
        36 * Kt * ((n : ℝ) ^ (-(4 / 5) : ℝ)) ^ 3 / (1 / (n : ℝ)) ^ 2 =
          36 * (Kc + Kt) / (n : ℝ) ^ (2 / 5 : ℝ) := by
  have hn0 : (0 : ℝ) < n := by
    have : (1024 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set q : ℝ := (n : ℝ) ^ ((1 : ℝ) / 5) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hn0 _
  have hnq : (n : ℝ) = q ^ 5 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hμq : (n : ℝ) ^ (-(4 / 5) : ℝ) = (q ^ 4)⁻¹ := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_neg hn0.le]; norm_num
  have h2q : (n : ℝ) ^ (2 / 5 : ℝ) = q ^ 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hq4 : 4 ≤ q := by
    by_contra hlt
    rw [not_le] at hlt
    have : q ^ 5 < 4 ^ 5 := pow_lt_pow_left₀ hlt hq0.le (by norm_num)
    have h1024 : (1024 : ℝ) ≤ n := by exact_mod_cast hn
    rw [← hnq] at this
    norm_num at this
    linarith
  rw [hμq, h2q, hnq]
  refine ⟨?_, ?_, fun Kc Kt => ?_⟩
  · rw [show 4 * (1 / q ^ 5) = (q ^ 4)⁻¹ * (4 / q) by field_simp]
    have : 4 / q ≤ 1 := by rw [div_le_one hq0]; exact hq4
    have h0 : 0 < (q ^ 4)⁻¹ := by positivity
    nlinarith
  · have : (4 : ℝ) ^ 4 ≤ q ^ 4 := pow_le_pow_left₀ (by norm_num) hq4 4
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num at this ⊢
    linarith
  · field_simp

/-- The near-node estimate for `log P_skew` versus the model sum. -/
theorem ksw_near_node_concrete (hS : KSWHyp P zeros H) (C : ℝ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ c₁ → ∃ A D : ℝ, 0 < A ∧ 0 < D ∧
      ∀ E : PeriodMatrix, wellShaped C E → D ≤ (E.det : ℝ) → ∀ (j : Fin (m + 1)) (φ ψ : ℝ)
        (Q V : Finset (ℝ × ℝ)),
        (∀ w ∈ Q, (∃ i k : ℤ, w = (1 / (kswScale c₀ E : ℝ) * ((i : ℝ) + φ),
            1 / (kswScale c₀ E : ℝ) * ((k : ℝ) + ψ))) ∧ |w.1| ≤ 1 / 2 ∧ |w.2| ≤ 1 / 2) →
        V ⊆ Q → (∀ w ∈ Q, |w.1| ≤ (kswScale c₀ E : ℝ) ^ (-(4 / 5) : ℝ) →
          |w.2| ≤ (kswScale c₀ E : ℝ) ^ (-(4 / 5) : ℝ) → w ∈ V) →
        |∑ w ∈ Q, (kswSimp2 (fun r s => kswPskew P E (kswScale c₀ E) (zeros j) (r, s)) w.1 w.2
              (1 / (kswScale c₀ E : ℝ)) -
            kswCellAvg2 (fun r s => kswPskew P E (kswScale c₀ E) (zeros j) (r, s)) w.1 w.2
              (1 / (kswScale c₀ E : ℝ))) -
          kswPiV (1 / (kswScale c₀ E : ℝ)) (((kswScale c₀ E : ℕ) : ℝ) ^ 2 • transformed E (H j)) V| ≤
        A / (kswScale c₀ E : ℝ) ^ (2 / 5 : ℝ) := by
  set C' := max C 1 with hC'
  have hC1 : 1 ≤ C' := le_max_right _ _
  obtain ⟨c1a, hc1a, hCell⟩ := ksw_cell_pskew hS C
  obtain ⟨c1b, hc1b, hTay⟩ := ksw_loc_taylor hS C
  obtain ⟨c1c, hc1c, hCm⟩ := ksw_cellmean_compare hS C
  obtain ⟨cH, BH, hcH, hBH, hA⟩ := ksw_A_mem hS C'
  refine ⟨min (min c1a c1b) (min c1c 1), lt_min (lt_min hc1a hc1b) (lt_min hc1c one_pos),
    fun c₀ hc₀ hc₀₁ => ?_⟩
  have e1 : c₀ ≤ c1a := (hc₀₁.trans (min_le_left _ _)).trans (min_le_left _ _)
  have e2 : c₀ ≤ c1b := (hc₀₁.trans (min_le_left _ _)).trans (min_le_right _ _)
  have e3 : c₀ ≤ c1c := (hc₀₁.trans (min_le_right _ _)).trans (min_le_left _ _)
  have e4 : c₀ ≤ 1 := (hc₀₁.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨K1, D1, hK1, hD1, hCell'⟩ := hCell c₀ hc₀ e1
  obtain ⟨K2, D2, hK2, hD2, hTay'⟩ := hTay c₀ hc₀ e2
  obtain ⟨K3, D3, hK3, hD3, hCm'⟩ := hCm c₀ hc₀ e3
  have hcc : 0 < c₀ ^ 2 * cH / 4 := by positivity
  obtain ⟨K4, hK4, hPrect⟩ := ksw_cell_prect (cc := c₀ ^ 2 * cH / 4) (B := BH) hcc
  set Kc := max K1 K4 with hKc
  set Kt := max K2 K3 with hKt
  have hKc0 : 0 ≤ Kc := hK1.trans (le_max_left _ _)
  have hKt0 : 0 ≤ Kt := hK2.le.trans (le_max_left _ _)
  refine ⟨36 * (Kc + Kt) + 1, max (max D1 (max D2 D3)) (max (4 / c₀ ^ 2) ((2048 / c₀) ^ 2)),
    by positivity, lt_of_lt_of_le hD1 ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro E hw hdet0 j φ ψ Q V hQ hVQ hadm
  simp only [max_le_iff] at hdet0
  obtain ⟨⟨hdD1, hdD2, hdD3⟩, hdD4, hdD5⟩ := hdet0
  have hw' : wellShaped C' E := kswWellShaped_mono (le_max_left _ _) hw
  obtain ⟨hs2, hn1, hn2⟩ := ksw_scale_bounds hc₀ hdD4
  have hdpos : (0 : ℝ) < E.det := by exact_mod_cast hw.1
  have hn1024 : 1024 ≤ kswScale c₀ E := by
    have hsq : 2048 / c₀ ≤ Real.sqrt (E.det : ℝ) := Real.le_sqrt_of_sq_le hdD5
    have : 1024 ≤ c₀ * Real.sqrt (E.det : ℝ) / 2 := by
      have := mul_le_mul_of_nonneg_left hsq hc₀.le
      rw [mul_div_cancel₀ _ hc₀.ne'] at this
      linarith
    have h2 : (1024 : ℝ) ≤ (kswScale c₀ E : ℝ) := this.trans hn2
    exact_mod_cast h2
  obtain ⟨a1, a2, a3⟩ := ksw_scale_arith hn1024
  have hnpos : (0 : ℝ) < (kswScale c₀ E : ℝ) := by
    have : (1024 : ℝ) ≤ kswScale c₀ E := by exact_mod_cast hn1024
    linarith
  have hh : (0 : ℝ) < 1 / (kswScale c₀ E : ℝ) := by positivity
  have hAm := hA c₀ hc₀ e4 E hw' hdD4 j
  have hmain := ksw_near_node_sum (f := fun r s => kswPskew P E (kswScale c₀ E) (zeros j) (r, s))
    (g := kswPrect (((kswScale c₀ E : ℕ) : ℝ) ^ 2 • transformed E (H j))) (Kc := Kc) (Kt := Kt)
    (φ := φ) (ψ := ψ) hh a1 a2 hKc0 hKt0 ?_ ?_ ?_ ?_ Q V hQ hVQ hadm
  · refine hmain.trans ?_
    rw [a3 Kc Kt]
    have hp : 0 < (kswScale c₀ E : ℝ) ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hnpos _
    exact div_le_div_of_nonneg_right (by linarith) hp.le
  · intro x y h4t ht2
    refine (hCell' E hw hdD1 j x y _ hh h4t ht2).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (by have : 0 < max |x| |y| := by linarith
                           positivity)
  · intro x y h4t ht2
    refine (hPrect _ hAm x y _ hh h4t ht2).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)) (by have : 0 < max |x| |y| := by linarith
                           positivity)
  · intro x y hxy
    by_cases h0 : max |x| |y| = 0
    · have hx0 : x = 0 := abs_eq_zero.1 (le_antisymm (h0 ▸ le_max_left _ _) (abs_nonneg _))
      have hy0 : y = 0 := abs_eq_zero.1 (le_antisymm (h0 ▸ le_max_right _ _) (abs_nonneg _))
      subst hx0 hy0
      simp only [ksw_pskew_zero hS, ksw_prect_zero, sub_zero, abs_zero]
      simp
    · have hpos : 0 < max |x| |y| := lt_of_le_of_ne ((abs_nonneg _).trans (le_max_left _ _))
        (Ne.symm h0)
      refine (hTay' E hw hdD2 j (x, y) hpos hxy).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le
  · intro x y hxy
    refine (hCm' E hw hdD3 j x y _ hh hxy).trans ?_
    have : 0 ≤ max |x| |y| + 1 / (kswScale c₀ E : ℝ) := by
      have := (abs_nonneg x).trans (le_max_left |x| |y|)
      positivity
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) this

end Concrete

end

end TiltedIsing.KSWDraft

