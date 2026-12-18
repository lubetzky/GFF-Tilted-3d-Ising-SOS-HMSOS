-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelLimit

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

/-! # Uniform exhaustion on an interior complex ball -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Metric Set
open scoped Topology

variable {I A X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Cauchy's first derivative bound with the distance to the outer ball as
the radius. Centering the function costs at most twice its value bound. -/
theorem norm_fderiv_le_of_ball_bound {f : X → Y} {c x : X} {r R M : ℝ}
    (hr : r < R) (hx : x ∈ ball c r) (hf : DifferentiableOn ℂ f (ball c R))
    (hM : ∀ y ∈ ball c R, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ 2 * M / (R - r) := by
  have hsub : ball x (R - r) ⊆ ball c R := by
    intro y hy
    rw [mem_ball] at hx hy ⊢
    exact (dist_triangle y x c).trans_lt (by linarith)
  have hx' : x ∈ ball c R := ball_subset_ball hr.le hx
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball (hf.mono hsub) _ (sub_pos.mpr hr)
  intro y hy
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [hM y (hsub hy), hM x hx'])

/-- Uniform value exhaustion on the outer ball implies uniform first
Fréchet derivative exhaustion on any strictly smaller concentric ball. -/
theorem tendstoUniformlyOn_fderiv_ball_of_values {l : Filter A}
    {F : A → X → Y} {f : X → Y} {c : X} {r R : ℝ}
    (hr : r < R) (hF : ∀ n, DifferentiableOn ℂ (F n) (ball c R))
    (hf : DifferentiableOn ℂ f (ball c R))
    (h : TendstoUniformlyOn F f l (ball c R)) :
    TendstoUniformlyOn (fun n => fderiv ℂ (F n)) (fderiv ℂ f) l (ball c r) := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  have hgap := sub_pos.mpr hr
  filter_upwards [h (ε * (R - r) / 4) (by positivity)] with n hn x hx
  have hx' : ball c R ∈ 𝓝 x := isOpen_ball.mem_nhds (ball_subset_ball hr.le hx)
  have hdiff := norm_fderiv_le_of_ball_bound hr hx (hf.sub (hF n))
    (fun y hy => (show ‖f y - F n y‖ < _ from by simpa only [dist_eq_norm] using hn y hy).le)
  rw [fderiv_sub (hf.differentiableAt hx') ((hF n).differentiableAt hx')] at hdiff
  rw [dist_eq_norm]
  refine hdiff.trans_lt ?_
  calc
    2 * (ε * (R - r) / 4) / (R - r) = ε / 2 := by
      field_simp
      norm_num
    _ < ε := by linarith

/-- The two clauses of uniform exhaustion follow from the value estimate
on the wider ball. -/
theorem UniformExhaustion.of_wide_ball_values
    {F : ℕ → X → Y} {f : X → Y} {c : X} {r R : ℝ}
    (hr : r < R) (hF : ∀ n, DifferentiableOn ℂ (F n) (ball c R))
    (hf : DifferentiableOn ℂ f (ball c R))
    (h : TendstoUniformlyOn F f atTop (ball c R)) :
    UniformExhaustion (ball c r) F f :=
  ⟨h.mono (ball_subset_ball hr.le), tendstoUniformlyOn_fderiv_ball_of_values hr hF hf h⟩

variable [CompleteSpace Y]

/-- The same summable envelope controls every cutoff. Uniform convergence
of each retained row then gives uniform convergence of the full sums. -/
theorem tendstoUniformlyOn_tsum_of_row_bounds {s : Set X} {l : Filter A}
    {F : A → I → X → Y} {f : I → X → Y} {b : I → ℝ}
    (hb : Summable b) (hF : ∀ n i x, x ∈ s → ‖F n i x‖ ≤ b i)
    (hf : ∀ i x, x ∈ s → ‖f i x‖ ≤ b i)
    (h : ∀ i, TendstoUniformlyOn (fun n => F n i) (f i) l s) :
    TendstoUniformlyOn (fun n x => ∑' i, F n i x) (fun x => ∑' i, f i x) l s := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero b)).2 (ε / 3) (by positivity))
  have hrow := (Filter.eventually_all_finset t).2
    (fun i _ => Metric.tendstoUniformlyOn_iff.1 (h i) (ε / 3 / (t.card + 1)) (by positivity))
  filter_upwards [hrow] with n hn x hx
  have htail (g : I → Y) (hg : ∀ i, ‖g i‖ ≤ b i) :
      dist (∑' i, g i) (∑ i ∈ t, g i) < ε / 3 := by
    have hsum := Summable.of_nonneg_of_le (fun i => norm_nonneg (g i)) hg hb
    rw [dist_eq_norm, ← hsum.of_norm.sum_add_tsum_subtype_compl t, add_sub_cancel_left]
    exact ((norm_tsum_le_tsum_norm (hsum.subtype _)).trans
      ((hsum.subtype _).tsum_le_tsum (fun i => hg i) (hb.subtype _))).trans_lt (ht t le_rfl)
  have hhead : dist (∑ i ∈ t, f i x) (∑ i ∈ t, F n i x) ≤ ε / 3 := by
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ t, ε / 3 / (t.card + 1) := Finset.sum_le_sum
        (fun i hi => (by simpa only [dist_eq_norm] using (hn i hi x hx).le))
      _ = (t.card : ℝ) * (ε / 3 / (t.card + 1)) := by simp
      _ ≤ ε / 3 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (t.card : ℝ) + 1)]
        nlinarith
  have hleft := htail (fun i => f i x) (fun i => hf i x hx)
  have hright := htail (fun i => F n i x) (fun i => hF n i x hx)
  exact (dist_triangle4 _ (∑ i ∈ t, f i x) (∑ i ∈ t, F n i x) _).trans_lt
    (by rw [dist_comm (∑ i ∈ t, F n i x)]; linarith)

/-- Remove a row approximation and the finite tree cutoff in the same
directed limit. The outer value estimate pays the first derivatives on
the interior ball as well. -/
theorem tendstoUniformlyOn_finsetSum_and_fderiv_of_row_bounds {l : Filter A}
    {F : A → I → X → Y} {f : I → X → Y} {b : I → ℝ}
    {c : X} {r R : ℝ} (hr : r < R) (hb : Summable b)
    (hF : ∀ n i, DifferentiableOn ℂ (F n i) (ball c R))
    (hf : DifferentiableOn ℂ (fun x => ∑' i, f i x) (ball c R))
    (hFval : ∀ n i x, x ∈ ball c R → ‖F n i x‖ ≤ b i)
    (hfval : ∀ i x, x ∈ ball c R → ‖f i x‖ ≤ b i)
    (hrow : ∀ i, TendstoUniformlyOn (fun n => F n i) (f i) l (ball c R)) :
    let L := l ×ˢ (atTop : Filter (Finset I))
    let G (t : A × Finset I) (x : X) := ∑ i ∈ t.2, F t.1 i x
    let K (x : X) := ∑' i, f i x
    TendstoUniformlyOn G K L (ball c r) ∧
      TendstoUniformlyOn (fun t => fderiv ℂ (G t)) (fderiv ℂ K) L (ball c r) := by
  classical
  intro L G K
  let M (t : A × Finset I) (i : I) (x : X) := if i ∈ t.2 then F t.1 i x else 0
  have hM (t : A × Finset I) (i : I) (x : X) (hx : x ∈ ball c R) : ‖M t i x‖ ≤ b i := by
    by_cases hi : i ∈ t.2
    · simpa [M, hi] using hFval t.1 i x hx
    · simpa [M, hi] using (norm_nonneg (f i x)).trans (hfval i x hx)
  have hh (i : I) : TendstoUniformlyOn (fun t => M t i) (f i) L (ball c R) := by
    have hin : ∀ᶠ t : A × Finset I in L, i ∈ t.2 :=
      tendsto_snd.eventually ((eventually_ge_atTop ({i} : Finset I)).mono
        (fun s hs => Finset.singleton_subset_iff.mp hs))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have he : ∀ᶠ t : A × Finset I in L,
        ∀ x ∈ ball c R, dist (f i x) (F t.1 i x) < ε :=
      tendsto_fst.eventually (Metric.tendstoUniformlyOn_iff.1 (hrow i) ε hε)
    filter_upwards [hin, he] with t ht hz x hx
    simpa [M, ht] using hz x hx
  have hv := tendstoUniformlyOn_tsum_of_row_bounds hb hM hfval hh
  have he (t : A × Finset I) (x : X) : (∑' i, M t i x) = G t x := by
    rw [tsum_eq_sum (s := t.2) (fun i hi => by simp [M, hi])]
    exact Finset.sum_congr rfl (fun i hi => by simp [M, G, hi])
  simp_rw [he] at hv
  have hG (t : A × Finset I) : DifferentiableOn ℂ (G t) (ball c R) :=
    DifferentiableOn.fun_sum (fun i _ => hF t.1 i)
  exact ⟨hv.mono (ball_subset_ball hr.le),
    tendstoUniformlyOn_fderiv_ball_of_values hr hG hf hv⟩

end TiltedIsing.Impl.RG.Packet3
