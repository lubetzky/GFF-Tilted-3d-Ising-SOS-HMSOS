-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4FirstBranchEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTags

/-! # Summing normal branching envelopes on the ordered root addresses

The datum sum retains its sibling factorial and is then summed over the
ordered child tuple and all branching arities. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- A common bound on each datum sum, with the counted arity factor,
sums over the actual ordered child tuples and all branching arities. -/
theorem item4_branchEnvelope_sum_of_tuple {I : Type}
    (A : I → ENNReal) (lam x : ℝ) (hlam : 0 ≤ lam) (hx : 0 ≤ x)
    (hsmall : lam * x ≤ 1) (hA : (∑' i, A i) ≤ ENNReal.ofReal x)
    (w : ((k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → I)) → ℝ)
    (hw : ∀ a, 0 ≤ w a)
    (hTuple : ∀ k (ch : Fin (k + 2) → I),
      (∑' d, ENNReal.ofReal (w ⟨k, d, ch⟩)) ≤
        ENNReal.ofReal (4 / (((k + 2 : ℕ) : ℝ) * (k + 1 : ℕ)) *
          lam ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 2)) * ∏ i, A (ch i)) :
    Summable w ∧ (∑' a, w a) ≤ 2 * lam * x ^ 2 := by
  have h :
      (∑' a, ENNReal.ofReal (w a)) ≤ ENNReal.ofReal (2 * lam * x ^ 2) := by
    rw [ENNReal.tsum_sigma']
    refine le_trans ?_ (jetBranchingSeries_le lam x hlam hx hsmall)
    apply ENNReal.tsum_le_tsum
    intro k
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    let C := ENNReal.ofReal (4 / (((k + 2 : ℕ) : ℝ) * (k + 1 : ℕ)) *
      lam ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 2))
    calc
      _ ≤ ∑' ch : Fin (k + 2) → I, C * ∏ i, A (ch i) :=
        ENNReal.tsum_le_tsum (hTuple k)
      _ = C * (∑' i, A i) ^ (k + 2) := by
        rw [ENNReal.tsum_mul_left, TiltedIsing.Impl.Tetris.ennreal_tsum_finPi_prod]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ C * (ENNReal.ofReal x) ^ (k + 2) := mul_le_mul_right (pow_le_pow_left' hA _) _
      _ = _ := by simp only [C, one_div, inv_pow]
  have hf := h.trans_lt ENNReal.ofReal_lt_top
  have hs : Summable w :=
    (ENNReal.summable_toReal hf.ne).congr (fun a => ENNReal.toReal_ofReal (hw a))
  rw [← ENNReal.ofReal_tsum_of_nonneg hw hs] at h
  exact ⟨hs, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h⟩

/-- At shell zero the three prepared child addresses have common inputs
to the complete-color estimate. The bound sums over their ordered
tuples, including every occurrence of a repeated child address. -/
theorem Item4Pencil.firstBranch_summableEnvelope_of_endpointBudget
    {D : KernelChart} (κ : {x : ℝ // 0 < x}) (b B c₁ cΓ : ℝ)
    (hb : 0 < b) (hB : 1 ≤ B) (hbb : 2 * b < B) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hreserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ r : ℝ),
      0 ≤ δ → 0 < r → 0 ≤ P.activity →
      κ.val ≤ Q.κ → B ≤ Q.ρ → Q.s = infraredScale D.shell 0 →
      wickJoinedNormAt P.V κ.val B (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
      (P.history 0).2 = 0 →
      let s := infraredScale D.shell 0
      let e (n : ℕ) := C * (δ + P.activity * r) * (2 * b / B) ^ (n + 2)
      let m := 3 * ∑' n, e n
      (c₁ / cΓ) * m ≤ 1 →
      ∀ (g : Item4EndpointCoordinates D.p Q J → JetKernelOneStepPairingData D.p),
      (∀ x ∈ ball 0 r, Nonempty
        (JetKernelTreeShellControl (g x) (κ.val * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)) →
      ∃ w : ((k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → Unit ⊕ Bool)) → ℝ,
        Summable w ∧ (∑' a, w a) ≤ 2 * (c₁ / cΓ) * m ^ 2 ∧
        ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Q J) r, ∀ a,
          let u := P.history + (x.pencil P.activity P.relativeActivity P.ratio).history
          let U := D.rootInput (j := 0) (fun i => u i.val)
            (D.initialRoots (P.V.add (x.endpoint.smul (P.activity : ℂ))))
          wickJoinedNormAt ((JetKernel.oneStepColorContraction (g x) (a.1 + 2) a.2.1
            (fun i => U.term (a.2.2 i))).smul ((a.1 + 2).factorial : ℂ)⁻¹) κ.val b (s / 2) ≤
            ENNReal.ofReal (w a) := by
  classical
  obtain ⟨C, hC, hBranch⟩ := Item4Pencil.firstBranch_nonnegativeEnvelope_of_endpointBudget
    (D := D) κ b B c₁ cΓ hb hB hbb hc₁ hcΓ hreserve
  refine ⟨C, hC, ?_⟩
  intro J Q P δ r hδ hr hact hκ hBQ hs hV hz s e m hsmall g hG
  let v := hBranch (J := J) P δ r hδ hr.le hact hκ hBQ hs hV hz
  choose w hw hw₀ hsum hval using fun k : ℕ => v (k + 1) (by omega : 2 ≤ k + 1 + 1)
  have he n : 0 ≤ e n := by dsimp only [e]; positivity
  have heq (n : ℕ) : (2 : ℝ) ^ (n + 2) * (C * (δ + P.activity * r) *
      (b / B) ^ (n + 2)) = e n := by
    dsimp only [e]
    rw [mul_div_assoc, mul_pow]
    ring
  simp only [heq] at hsum
  let A : Unit ⊕ Bool → ENNReal := fun _ => ENNReal.ofReal (∑' n, e n)
  have hmass : (∑' i, A i) = ENNReal.ofReal m := by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : Fintype.card (Unit ⊕ Bool) = 3 := by decide
    rw [hc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
    rfl
  let W : ((k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → Unit ⊕ Bool)) → ℝ :=
    fun a => w a.1 a.2.1
  have hW (a : (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → Unit ⊕ Bool)) :
      0 ≤ W a := hw₀ a.1 a.2.1
  obtain ⟨hWS, hWmass⟩ := item4_branchEnvelope_sum_of_tuple A (c₁ / cΓ) m
    (div_nonneg hc₁ hcΓ.le) (mul_nonneg (by norm_num) (tsum_nonneg he)) hsmall
    hmass.le W hW (fun k ch => by
      have hpow : (∏ _i : Fin (k + 2), A (ch _i)) = ENNReal.ofReal ((∑' n, e n) ^ (k + 2)) := by
        simp only [A, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.ofReal_pow (tsum_nonneg he)]
      rw [hpow, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_tsum_of_nonneg
        (fun d => hW ⟨k, d, ch⟩) (hw k)]
      exact ENNReal.ofReal_le_ofReal (hsum k))
  exact ⟨W, hWS, hWmass, fun x hx a => hval a.1 x hx (g x) (hG x hx).some a.2.2 a.2.1⟩

end TiltedIsing.Impl.RG.Packet3
