-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksWordSymmetry
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSourceWordSeries
import TiltedIsing.Impl.RG.CommonSignedTreeMarksSourceWordMonomial
import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletMarkedTaylor

/-! # Absolute Taylor reconstruction of the based ultraviolet scalar -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3 Lozenge
open scoped Classical BigOperators ENNReal NNReal

variable {F : Weak51.Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}

private theorem outerUV_order_hasSum
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c : Pos) (R : ℝ≥0)
    (hR : 0 < R) (hW : firstBulkSourceMarkedNorm T.bulk a c R < ⊤)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (hA : ‖A‖ < (R : ℝ)) :
    HasSum (fun m : ℕ => coefficientRgSourceTaylorSum (m+1)
      (fun e => T.bulk ∅ (counts (Subtype.val ∘ e)) * sourceWordFactor (Subtype.val ∘ e)) A)
      (coefficientRgFirstStepUltravioletSource T.bulk E A) := by
  let u (μ : FirstBulkSourceMultiIndex) := if μ = 0 then 0 else T.bulk ∅ μ
  have hcoef : Summable (fun μ : FirstBulkSourceMultiIndex =>
      if μ.support ⊆ E then ‖u μ‖ * (R : ℝ)^μ.sum (fun _ k => k) else 0) := by
    refine (coefficientRgUltraviolet_summable_of_markedNorm T.bulk a c R hW E).congr fun μ => ?_
    have hlen : μ.toMultiset.toList.length = μ.sum (fun _ k => k) := by
      rw [Multiset.length_toList, Finsupp.card_toMultiset]
      rfl
    by_cases hμ : μ = 0 <;> by_cases hE : μ.support ⊆ E <;> simp [u, hμ, hE, hlen]
  have hp := sourceWords_hasFPowerSeriesOnBall_of_weightedCoefficients E u (by simp [u])
    (show 0 < (R : ℝ) from hR) hcoef
  have h := hp.hasSum (y := A) (by simpa [Metric.mem_eball, edist_lt_ofReal, dist_zero_right] using hA)
  have hzero : (sourceWordsMultilinear u : ContinuousMultilinearMap ℂ
      (fun _ : Fin 0 => CoefficientRgFiniteSource E) ℂ) (fun _ => A) = 0 := by
    rw [sourceWordsMultilinear_diag]
    have hcounts (e : Fin 0 → CoefficientRgEdge) : counts e = 0 := by simp [counts]
    simp [hcounts, u]
  have hc : coefficientRgFirstStepUltravioletSource (fun _ => u) E A =
      coefficientRgFirstStepUltravioletSource T.bulk E A := by
    unfold coefficientRgFirstStepUltravioletSource coefficientRgFirstStepSourcePart
    apply tsum_congr
    intro μ
    by_cases hμ : μ = 0 <;> simp [u, hμ]
  rw [zero_add, hc] at h
  rw [← h.tsum_eq]
  have hs := h.summable
  rw [← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one, hzero, zero_add]
  have hshift : Function.Injective (fun m : ℕ => m + 1) := fun _ _ he => Nat.add_right_cancel he
  apply (hs.comp_injective hshift).hasSum.congr_fun
  intro m
  simp only [Function.comp_apply, sourceWordsMultilinear_diag, coefficientRgSourceTaylorSum]
  apply Finset.sum_congr rfl
  intro e _
  have he : counts (Subtype.val ∘ e) ≠ 0 := by
    have hd := counts_degree (Subtype.val ∘ e)
    intro h
    simp [h] at hd
  simp [u, he]

/-- Finite joint anchored mass yields absolute summation of the individual
based scalar monomials. For each word the first edge gives a root in
the finite support of the source amplitude. -/
theorem uvTerms_summable_of_finite_mass
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c : Pos) (r : ℝ≥0)
    (hM : mass T a c r < ⊤) (E : Finset CoefficientRgEdge)
    (A : CoefficientRgFiniteSource E) (hA : ‖A‖ ≤ (r : ℝ)) :
    Summable (fun v : Σ m : ℕ, Fin (m+1) → E =>
      ‖uv T (Subtype.val ∘ v.2) * ∏ i, A (v.2 i)‖) := by
  let Y := Σ m : ℕ, Fin (m+1) → E
  let B := Σ m : ℕ, Fin m → CoefficientRgEdge
  let j (v : Y) : B := ⟨v.1+1, Subtype.val ∘ v.2⟩
  have hj : Function.Injective j := by
    rintro ⟨m, e⟩ ⟨n, f⟩ h
    have hmn : m = n := Nat.add_right_cancel (congrArg Sigma.fst h)
    subst n
    change (⟨m+1, Subtype.val ∘ e⟩ : B) = ⟨m+1, Subtype.val ∘ f⟩ at h
    have he : Subtype.val ∘ e = Subtype.val ∘ f := eq_of_heq (Sigma.mk.inj h).2
    exact congrArg (Sigma.mk m) (funext fun i => Subtype.ext (congrFun he i))
  let u (e : E) := firstTreePlanarOccurrence (blackVertex e.val.1)
  let S (b : B) := firstBulkSourceMarkedSupport ∅ (counts b.2)
  let V (e : E) (b : B) :=
    if u e ∈ S b then ENNReal.ofReal
      (‖uv T b.2‖ * (r : ℝ)^b.1 * Real.exp (a.val * anchoredTreeLength (S b))) else 0
  have hrow (e : E) : (∑' b : B, V e b) ≤ mass T a c r := by
    rw [ENNReal.tsum_sigma']
    unfold mass
    refine le_trans ?_ (le_iSup (fun root : FieldOccurrence => _) (u e))
    refine le_trans ?_ (ENNReal.le_tsum (f := _) 0)
    refine ENNReal.tsum_le_tsum fun m => le_trans ?_
      (ENNReal.le_tsum (f := _) (fun i : Fin 0 => i.elim0))
    refine ENNReal.tsum_le_tsum fun v => ?_
    simp [V, S]
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  have htop : (∑ _ : E, mass T a c r) ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun _ _ => hM.ne)
  refine ne_top_of_le_ne_top htop ?_
  calc
    _ ≤ ∑' v : Y, ∑ e : E, V e (j v) := by
      refine ENNReal.tsum_le_tsum fun v => ?_
      have hu : u (v.2 0) ∈ S (j v) := by
        refine (mem_firstBulkSourceMarkedSupport _ _ _).mpr (Or.inr ⟨(v.2 0).val, ?_, ?_⟩)
        · exact Finsupp.mem_support_iff.mp (mem_counts_support (j v).2 0)
        · simp [u, firstBulkSourceEdgeOccurrences]
      refine le_trans ?_ (Finset.single_le_sum (f := fun e => V e (j v))
        (fun _ _ => bot_le) (Finset.mem_univ (v.2 0)))
      rw [← ofReal_norm]
      dsimp only [V]
      rw [if_pos hu]
      apply ENNReal.ofReal_le_ofReal
      have hlen : 0 ≤ anchoredTreeLength (S (j v)) := by
        obtain ⟨t, _, ht, _⟩ := anchoredTreeLength_attains_minimum _ ⟨_, hu⟩
        rw [ht, supportTreeCost]
        refine Finset.sum_nonneg fun e _ => ?_
        induction e using Sym2.inductionOn with
        | hf x y => exact Real.sqrt_nonneg _
      rw [norm_mul, norm_prod]
      refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg a.property.le hlen)))
      calc
        _ ≤ ∏ _ : Fin (v.1+1), (r : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
            (norm_le_pi_norm A (v.2 i)).trans hA
        _ = _ := by simp [j]
    _ ≤ _ := by
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      refine Finset.sum_le_sum fun e _ => ?_
      exact (ENNReal.tsum_comp_le_tsum_of_injective hj (V e)).trans (hrow e)

/-- Reconstruct the full based scalar on the given support by grouping
the absolute ordered sum into Taylor orders. The outer monomial
series and the connected correction give its two stipulated parts. -/
theorem uv_taylor_of_finite_mass
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c a₀ c₀ : Pos) (r R : ℝ≥0)
    (hR : 0 < R) (hr : r ≤ R) (hW : firstBulkSourceMarkedNorm T.bulk a₀ c₀ R < ⊤)
    (hM : mass T a c r < ⊤) :
    Taylor r (fun _ e => uv T e) (fun _ A => T.uvSource A) := by
  refine ⟨fun _ e σ => uv_comp_perm T a₀ c₀ R hR hW e σ, ?_⟩
  intro E A hA
  let Y := Σ m : ℕ, Fin (m+1) → E
  let term (v : Y) := uv T (Subtype.val ∘ v.2) * ∏ i, A (v.2 i)
  let O (m : ℕ) := coefficientRgSourceTaylorSum (m+1)
    (fun e => T.bulk ∅ (counts (Subtype.val ∘ e)) * sourceWordFactor (Subtype.val ∘ e)) A
  let L (m : ℕ) := coefficientRgSourceTaylorSum (m+1)
    (fun e => connectedScalar (pairing T) (input T) (List.ofFn (Subtype.val ∘ e))) A
  have hs : Summable (fun v : Y => ‖term v‖) :=
    uvTerms_summable_of_finite_mass T a c r hM E A hA.le
  have ht := hs.of_norm
  refine ⟨hs, ?_⟩
  change HasSum term (T.uvSource A)
  have group (m : ℕ) : (∑' e, term ⟨m, e⟩) = O m + L m := by
    rw [tsum_fintype]
    simp only [term, uv, Nat.add_one_ne_zero, if_false, O, L, coefficientRgSourceTaylorSum,
      sourceWordFactor, add_mul, Finset.sum_add_distrib]
  have hO : HasSum O (coefficientRgFirstStepUltravioletSource T.bulk E A) :=
    outerUV_order_hasSum T a₀ c₀ R hR hW E A (hA.trans_le (show (r : ℝ) ≤ (R : ℝ) from hr))
  have hL : Summable L := by
    have hgroup : Summable (fun m => O m + L m) := ht.sigma.congr group
    exact (hgroup.sub hO.summable).congr (fun m => by ring)
  have hsum : (∑' v, term v) = T.uvSource A := by
    rw [ht.tsum_sigma' (fun m => ht.sigma_factor m)]
    simp_rw [group]
    rw [hO.summable.tsum_add hL, hO.tsum_eq]
    rfl
  rw [← hsum]
  exact ht.hasSum

end TiltedIsing.Impl.RG.P188
