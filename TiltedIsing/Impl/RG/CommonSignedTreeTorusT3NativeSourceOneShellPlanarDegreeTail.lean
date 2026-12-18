-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarDegreeReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedConnectedSum
import Mathlib.Tactic

/-! # Absolute degree convergence from the finite selection majorants -/

public section

namespace TiltedIsing.Impl.RG

private theorem norm_degree_sum_sub_tsum_le
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {r m : ℕ}
    (F : (Fin r → ℕ) → E) (M : (Fin r → ℕ) → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hM : Summable M) (hm : ∀ f, 0 ≤ M f)
    (hF : ∀ f, ‖F f‖ ≤ q ^ (∑ i, (f i + 2)) * M f) :
    ‖(∑ f : Fin r → Fin m, F (fun i => (f i).val)) - ∑' f, F f‖ ≤
      q ^ (m + 2) * ∑' f, M f := by
  classical
  let e : (Fin r → Fin m) ↪ (Fin r → ℕ) :=
    ⟨fun f i => (f i).val, fun f f' h => funext fun k => Fin.ext (congrFun h k)⟩
  let S := Finset.univ.map e
  have hn : Summable (fun f => ‖F f‖) := hM.of_nonneg_of_le (fun _ => norm_nonneg _) fun f =>
    (hF f).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hq hq₁) (hm f))
  have hsum := hn.of_norm.sum_add_tsum_subtype_compl S
  change ‖(∑ f, F (e f)) - ∑' f, F f‖ ≤ _
  rw [← Finset.sum_map Finset.univ e F]
  change ‖(∑ f ∈ S, F f) - ∑' f, F f‖ ≤ _
  rw [← hsum, sub_add_cancel_left, norm_neg]
  have htail : Summable (fun f : {f // f ∉ S} => ‖F f.val‖) := hn.subtype _
  apply (norm_tsum_le_tsum_norm htail).trans
  have hdom (f : {f // f ∉ S}) : ‖F f.val‖ ≤ q ^ (m + 2) * M f.val := by
    have hex : ∃ i, m ≤ f.val i := by
      by_contra! h
      exact f.property (Finset.mem_map.mpr ⟨fun i => ⟨f.val i, h i⟩, Finset.mem_univ _, rfl⟩)
    obtain ⟨i, hi⟩ := hex
    have hdeg : m + 2 ≤ ∑ j, (f.val j + 2) :=
      (Nat.add_le_add_right hi 2).trans (Finset.single_le_sum (fun j _ => Nat.zero_le (f.val j + 2))
        (Finset.mem_univ i))
    exact (hF f.val).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hq₁ hdeg) (hm _))
  have hMtail : Summable (fun f : {f // f ∉ S} => M f.val) := hM.subtype _
  refine (htail.tsum_le_tsum hdom (hMtail.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (Summable.tsum_subtype_le M {f | f ∉ S} hm hM) (pow_nonneg hq _)

/-- Summing the degree reserve over a full connected series. The input is
the same per-allocation count used for the finite connected series. -/
theorem sourcedPlanarConnected_tail_le_of_allocations
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (A B Λ P U V : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) (hP : 0 ≤ P)
    (hV : 0 ≤ V) (hreserve : (5 / 4 : ℝ) * A + 4 * ((5 / 4 : ℝ) * B) ≤ 1)
    (u v : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (huCap : ∀ cap : ℕ, (∑ i : Fin cap, u i.val) ≤ U)
    (hvCap : ∀ cap : ℕ, (∑ i : Fin cap, v i.val) ≤ V)
    (hsmall : Λ * U + P * V ≤ 1)
    (f : (r : ℕ) → (Fin (r + 1) → ℕ) → (Fin (r + 1) → Bool) → E)
    (hbound : ∀ r d a (root : Fin (r + 1)), a root = true →
      ‖f r d a‖ ≤ jetKernelOneStepCountedBranching (fun i => d i + 2) A B 1 *
        (v (d root) * ∏ j : {j : Fin (r + 1) // j ≠ root},
          if a j.val then P * v (d j.val) else Λ * u (d j.val))) :
    let F (r : ℕ) (d : Fin (r + 1) → ℕ) :=
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false), f r d a
    let capped (cap r : ℕ) := ∑ d : Fin (r + 1) → Fin cap, F r (fun i => (d i).val)
    let full (r : ℕ) := ∑' d, F r d
    (∀ r, Summable (fun d => ‖F r d‖)) ∧
    Summable (fun r => ‖full r‖) ∧
    ∀ cap, Summable (fun r => ‖capped cap r - full r‖) ∧
      ‖(∑' r, capped cap r) - ∑' r, full r‖ ≤ (4 / 5 : ℝ) ^ (cap + 2) * (6 * V) := by
  classical
  intro F capped full
  let q : ℝ := 4 / 5
  let power (r : ℕ) (d : Fin (r + 1) → ℕ) := q ^ (∑ i, (d i + 2))
  let M (r : ℕ) (d : Fin (r + 1) → ℕ) :=
    ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false), (power r d)⁻¹ * ‖f r d a‖
  have hp (r d) : 0 < power r d := by dsimp only [power, q]; positivity
  have hM (r d) : 0 ≤ M r d := Finset.sum_nonneg fun _ _ => by positivity
  have hF (r d) : ‖F r d‖ ≤ power r d * M r d := by
    unfold F M
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [← mul_assoc, mul_inv_cancel₀ (hp r d).ne', one_mul]
  have hBox (cap : ℕ) :
      let S (r : ℕ) := ∑ d : Fin (r + 1) → Fin cap, M r (fun i => (d i).val)
      Summable S ∧ ∑' r, S r ≤ 6 * V := by
    let mass (r : ℕ) (d : Fin (r + 1) → Fin cap) (a : Fin (r + 1) → Bool) :=
      (power r (fun i => (d i).val))⁻¹ * ‖f r (fun i => (d i).val) a‖
    have hpos (r d a) : 0 ≤ mass r d a := by dsimp only [mass]; positivity
    have hsmall' : Λ * (∑ i : Fin cap, u i.val) + P * (∑ i : Fin cap, v i.val) ≤ 1 :=
      (add_le_add (mul_le_mul_of_nonneg_left (huCap cap) hΛ)
        (mul_le_mul_of_nonneg_left (hvCap cap) hP)).trans hsmall
    obtain ⟨hS, hTotal⟩ := sourcedMixedPinned_connected_series_le_of_selected
      ((5 / 4) * A) ((5 / 4) * B) Λ P 1 (by positivity) (by positivity) hΛ hP
      zero_lt_one hreserve (fun i => u i.val) (fun i => v i.val)
      (fun i => hu i.val) (fun i => hv i.val) hsmall' mass (by
        intro r d a root ha
        rw [Real.norm_of_nonneg (hpos r d a), one_mul]
        have h := hbound r (fun i => (d i).val) a root ha
        have he := jetKernelOneStepCountedBranching_scale_costs (fun i => (d i).val + 2)
          q ((5 / 4) * A) ((5 / 4) * B) 1
        rw [show q * (5 / 4 * A) = A by dsimp [q]; ring,
          show q * (5 / 4 * B) = B by dsimp [q]; ring] at he
        rw [he, mul_assoc] at h
        exact (inv_mul_le_iff₀ (hp r _)).2 h)
    have he (r : ℕ) : ‖∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        ∑ d, mass r d a‖ = ∑ d : Fin (r + 1) → Fin cap, M r (fun i => (d i).val) := by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => hpos ..))), Finset.sum_comm]
    simp_rw [he] at hS hTotal
    exact ⟨hS, hTotal.trans (by rw [mul_one]; gcongr; exact hvCap cap)⟩
  have hJoint : Summable (fun p : (r : ℕ) × (Fin (r + 1) → ℕ) => M p.1 p.2) ∧
      (∑' p : (r : ℕ) × (Fin (r + 1) → ℕ), M p.1 p.2) ≤ 6 * V := by
    let I := (r : ℕ) × (Fin (r + 1) → ℕ)
    have hPartial (S : Finset I) : ∑ p ∈ S, M p.1 p.2 ≤ 6 * V := by
      let cap := (S.sup fun p => Finset.univ.sup p.2) + 1
      let J := (r : ℕ) × (Fin (r + 1) → Fin cap)
      let emb : J ↪ I :=
        ⟨fun p => ⟨p.1, fun i => (p.2 i).val⟩, by
          intro ⟨r, d⟩ ⟨r', d'⟩ h
          have hr : r = r' := congrArg Sigma.fst h
          subst r'
          have hd := sigma_mk_injective h
          exact congrArg (Sigma.mk r) (funext fun i => Fin.ext (congrFun hd i))⟩
      have hsub : (↑S : Set I) ⊆ Set.range emb := by
        intro p hp'
        exact ⟨⟨p.1, fun i => ⟨p.2 i, Nat.lt_succ_of_le
          ((Finset.le_sup (f := p.2) (Finset.mem_univ i)).trans (Finset.le_sup (f := fun z : I => Finset.univ.sup z.2) hp'))⟩⟩, rfl⟩
      have hSigma : Summable (fun p : J => M (emb p).1 (emb p).2) :=
        (summable_sigma_of_nonneg (fun p : J => hM (emb p).1 (emb p).2)).2
          ⟨fun _ => (hasSum_fintype _).summable, by
            simp only [tsum_fintype]
            exact (hBox cap).1⟩
      let t := S.preimage emb emb.injective.injOn
      have he : t.map emb = S := by
        ext p
        simp only [t, Finset.mem_map, Finset.mem_preimage]
        exact ⟨fun ⟨j, hj, he⟩ => he ▸ hj, fun hp' => by
          obtain ⟨j, hj⟩ := hsub hp'
          exact ⟨j, hj.symm ▸ hp', hj⟩⟩
      rw [← he, Finset.sum_map]
      exact (hSigma.sum_le_tsum t (fun p _ => hM (emb p).1 (emb p).2)).trans
        (hSigma.tsum_sigma.trans_le (by
          simp only [tsum_fintype]
          exact (hBox cap).2))
    exact ⟨summable_of_sum_le (fun p => hM p.1 p.2) hPartial,
      Real.tsum_le_of_sum_le (fun p => hM p.1 p.2) hPartial⟩
  have hOrders := (summable_sigma_of_nonneg (fun p : (r : ℕ) × (Fin (r + 1) → ℕ) =>
    hM p.1 p.2)).1 hJoint.1
  have hpoint (r d) : ‖F r d‖ ≤ M r d :=
    (hF r d).trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num [q]) (by norm_num [q])) (hM r d))
  have hDegree (r : ℕ) : Summable (fun d => ‖F r d‖) :=
    (hOrders.1 r).of_nonneg_of_le (fun _ => norm_nonneg _) (hpoint r)
  have hFullNorm : Summable (fun r => ‖full r‖) :=
    hOrders.2.of_nonneg_of_le (fun _ => norm_nonneg _) fun r =>
      (norm_tsum_le_tsum_norm (hDegree r)).trans ((hDegree r).tsum_le_tsum (hpoint r) (hOrders.1 r))
  refine ⟨hDegree, hFullNorm, fun cap => ?_⟩
  have htail r : ‖capped cap r - full r‖ ≤ q ^ (cap + 2) * ∑' d, M r d :=
    norm_degree_sum_sub_tsum_le (F r) (M r) q (by norm_num [q]) (by norm_num [q])
      (hOrders.1 r) (hM r) (hF r)
  have hs := (hOrders.2.mul_left (q ^ (cap + 2))).of_nonneg_of_le (fun _ => norm_nonneg _) htail
  have hFull := hFullNorm.of_norm
  have hCapped : Summable (capped cap) := by
    simpa only [sub_add_cancel] using hs.of_norm.add hFull
  refine ⟨hs, ?_⟩
  rw [← hCapped.tsum_sub hFull]
  refine (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum htail (hOrders.2.mul_left _)).trans ?_)
  rw [tsum_mul_left, ← hJoint.1.tsum_sigma]
  exact mul_le_mul_of_nonneg_left hJoint.2 (by positivity)

end TiltedIsing.Impl.RG
