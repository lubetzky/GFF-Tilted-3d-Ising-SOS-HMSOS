-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialCount

/-! # Shell-zero vacuum cutoffs and the signed production sum -/

public section

open Classical Filter Topology
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The one-sided shell-zero vacuum mass is uniformly finite over the
actual common cutoffs. The ordinary smallness guard does not depend on
the source order. The quantitative sum includes both Taylor factorials
and all complete Wick colours, even on the sine chart at shell zero. -/
theorem Item5PrimitivePrefix.exists_vacuumCutoffMass_zero_le_of_endpointMass
    {D : KernelChart} (B : Item5PrimitivePrefix D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1)) (hz : (B.history 0).2 = 0)
    (e : PosWord) {κ b ρ c₁ cΓ δ : ℝ} (hb : 0 < b) (hρ : 0 < ρ)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hsmall : c₁ / cΓ * δ ≤ 1)
    (S : JetKernelTreeShellControl (B.paired 0) κ (infraredScale D.shell 0) c₁ cΓ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 1 / 2)
    {C : ENNReal} (hC : C < ⊤)
    (hO : wickJoinedNormAt B.ordinary κ b (infraredScale D.shell 0) ≤ ENNReal.ofReal δ)
    (hMass : item5EndpointMass (Item5Expansion.positiveWords B.initial) κ b
      (infraredScale D.shell 0) ρ ≤ C) :
    ∃ K : ENNReal, K < ⊤ ∧ ∀ F : Item5Cutoff,
      (B.addressVacuumRows 0 e).cutoffMass F (fun _ _ _ => 1) ≤ K := by
  let f : SourceWord := e.1 :: e.2
  let s := infraredScale D.shell 0
  let W := ENNReal.ofReal (s ^ ((f.length : ℝ) - 2))
  let G := max 1 C * max 1 (ENNReal.ofReal ρ)⁻¹
  let lam := c₁ / cΓ
  let sequence (r : ℕ) := ENNReal.ofReal (((r : ℝ) + 1) ^ f.length * (1 / 2 : ℝ) ^ r)
  let K := G ^ f.length * ENNReal.ofReal ((max 1 lam) ^ f.length) * ∑' r, sequence r
  have hW : 0 < W := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos S.scale_pos _)
  have hG : G < ⊤ := by
    unfold G
    refine ENNReal.mul_lt_top (max_lt ENNReal.one_lt_top hC) (max_lt ENNReal.one_lt_top ?_)
    exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hρ)
  have hK : K < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top hG) ENNReal.ofReal_lt_top)
    (item5_vacuumAllocation_constant_lt_top f.length)
  have hsum :
      W * (∑' d : Item5VacuumColor, ∑' a, B.vacuumInitialLabelMass e d a) ≤ K := by
    rw [ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum fun r =>
      B.vacuumInitial_countedArity_of_endpointMass hz e r hb hρ S hdegree hC
        (hO.trans_lt ENNReal.ofReal_lt_top) hMass).trans ?_
    let T {r : ℕ} (owner : Fin f.length → Fin (r + 1)) :=
      ENNReal.ofReal ((f.length.factorial : ℝ)⁻¹ * ∏ i, ((subword f owner i).length.factorial : ℝ))
    let P {r : ℕ} (owner : Fin f.length → Fin (r + 1)) :=
      T owner * ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r)
    let A (w : SourceWord) :=
      wickSineLabelActivity b s (fun n l => s ^ w.length * B.vacuumInitialLabelBudget κ s w n l)
    change (∑' r : ℕ, ∑ owner : Fin f.length → Fin (r + 1),
      P owner * ∏ i, A (subword f owner i)) ≤ K
    let cap (w : SourceWord) := (if w = [] then ENNReal.ofReal δ else 1) * G ^ w.length
    have hA (w : SourceWord) : A w ≤ cap w :=
      B.vacuumInitialLabelActivity_le_of_endpointMass w
        S.kappa_nonneg hb hρ ENNReal.ofReal_lt_top hO hMass
    calc
      _ ≤ ∑' r : ℕ, ∑ owner : Fin f.length → Fin (r + 1),
          P owner * ∏ i, cap (subword f owner i) :=
        ENNReal.tsum_le_tsum fun r => Finset.sum_le_sum fun owner _ =>
          mul_le_mul_right (Finset.prod_le_prod fun i _ => hA (subword f owner i)) (P owner)
      _ ≤ K := by
        simpa only [P, T, cap, K, sequence, List.length_eq_zero_iff] using
          item5_vacuumAllocation_series_le_of_smallness f lam δ G
            (div_nonneg S.line_pos.le S.gram_pos.le) hδ hδ₁ hsmall
  refine ⟨K / W, ENNReal.div_lt_top hK.ne hW.ne', fun F => ?_⟩
  refine (B.addressVacuumRows_zero_cutoffMass_le hValid hz e F).trans ?_
  apply (ENNReal.le_div_iff_mul_le (Or.inl hW.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  exact hsum

/-- With the endpoint budgets at shell zero, the moving cutoffs converge
to the actual connected scalar. Its signed production colour series has
that same sum. -/
theorem Item5PrimitivePrefix.tendsto_scalar_zero_and_hasSum_of_endpointMass
    {D : KernelChart} (B : Item5PrimitivePrefix D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1)) (hz : (B.history 0).2 = 0)
    (e : PosWord) {κ b ρ c₁ cΓ δ : ℝ} (hb : 0 < b) (hρ : 0 < ρ)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hsmall : c₁ / cΓ * δ ≤ 1)
    (S : JetKernelTreeShellControl (B.paired 0) κ (infraredScale D.shell 0) c₁ cΓ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 1 / 2)
    {C : ENNReal} (hC : C < ⊤)
    (hO : wickJoinedNormAt B.ordinary κ b (infraredScale D.shell 0) ≤ ENNReal.ofReal δ)
    (hMass : item5EndpointMass (Item5Expansion.positiveWords B.initial) κ b
      (infraredScale D.shell 0) ρ ≤ C) :
    Tendsto (fun F : Item5Cutoff => B.centeredScalar F.1 0 e) Item5Cutoff.exhaustion
        (𝓝 (connectedScalar (B.paired 0) (B.sourcePrepared 0) (e.1 :: e.2))) ∧
      HasSum (fun d : Item5VacuumColor => d.productionCoefficient (B.paired 0) (B.sourcePrepared 0) e)
        (connectedScalar (B.paired 0) (B.sourcePrepared 0) (e.1 :: e.2)) := by
  obtain ⟨K, hK, hmass⟩ := B.exists_vacuumCutoffMass_zero_le_of_endpointMass hValid hz e hb hρ
    hδ hδ₁ hsmall S hdegree hC hO hMass
  exact B.tendsto_scalar_zero_and_hasSum_of_cutoffMass hValid e hK hmass

end TiltedIsing.Impl.RG.Packet3
