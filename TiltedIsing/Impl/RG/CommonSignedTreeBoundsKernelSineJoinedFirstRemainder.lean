-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedEndpointFlow

import Mathlib.Tactic

/-! # The initial joined remainder budget on the sine chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem wickJoinedHighMassAt_mono_rate {p} (K : JetKernel p) {κ θ : ℝ}
    (h : κ ≤ θ) (b s : ℝ) (hs : 0 ≤ s) :
    wickJoinedHighMassAt K κ b s ≤ wickJoinedHighMassAt K θ b s := by
  unfold wickJoinedHighMassAt
  apply ENNReal.tsum_le_tsum
  intro n
  split_ifs
  · apply mul_le_mul_right
    apply ENNReal.tsum_le_tsum
    intro a
    apply ENNReal.tsum_le_tsum
    intro z
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    have hL : 0 ≤ wickSpatialLength (wickSpatialSites s z.val) :=
      (Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hL)) (pow_nonneg hs _)
  · exact le_rfl

/-- The actual remainder of the first sine shell seeds the joined
incoming budget at the next shell. The initial-tagged subfamily has
the same bound with the first memory factor included in its constant. -/
theorem KernelChart.sineFirst_joinedRemainderMass_of_endpoint
    (D : KernelChart) (hD : D.loc = .sine)
    (A : AdaptedInfraredCutoffData) (hS : D.sampler = jetF54SamplingKernel A)
    (hSh : D.shell = A.shell) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (κ : ℝ) (hκ : 0 < κ), κ ≤ cap →
      ∀ b c₁ cΓ : ℝ, 1 ≤ b →
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
      let θ : {x : ℝ // 0 < x} :=
        ⟨Real.sqrt 2 * κ, mul_pos (Real.sqrt_pos.2 (by norm_num)) hκ⟩
      ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
        ∀ ε : ConditionalRGDegreeParameter, ε.val ≤ ε₀ →
          ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
            (δ : ℝ), 0 ≤ δ → δ ≤ ε.val →
            conditionalRGInfraredEndpointNorm ε D.shell.dStar θ W.kernel ≤ ENNReal.ofReal δ →
            ∀ h : ℕ → JetFlowLocalVector × ℂ, (h 0).2 = 0 →
              let H : Hist 0 := fun i => h i.val
              JetKernelTreeShellControl (D.pair H) θ.val (infraredScale D.shell 0) c₁ cΓ →
              let V : JetKernel D.p := hp ▸ W.toJetKernel
              let O := D.rootOut V h 0
              let R := O.map (D.rem 1)
              let t := infraredScale D.shell 1
              (∑' i, wickJoinedNormAt (R.term i) κ b t) ≤ ENNReal.ofReal (C * δ) ∧
                (∑' i : {i : R.Ix // R.initialR i = true},
                  wickJoinedNormAt (R.term i.val) κ b t) ≤ ENNReal.ofReal (C * δ * memory (3 / 4) 1 0) := by
  obtain ⟨cap, hcap, htrim⟩ := D.sineFirst_remainderMass_of_endpoint hD A hS hSh
  refine ⟨cap, hcap, ?_⟩
  intro κ hκ hκcap b c₁ cΓ hb hres θ
  obtain ⟨e₁, C₁, he₁, hC₁, htrim⟩ := htrim κ hκ hκcap b c₁ cΓ hb hres
  obtain ⟨e₂, C₂, he₂, hC₂, hcontract⟩ :=
    D.sineFirst_contracted_joinedHighMass_of_endpoint hD κ hκ b c₁ cΓ hb hres
  obtain ⟨C₃, hC₃, hcarry⟩ := D.sineFirst_carry_joinedHighMass_of_endpoint hD θ b hb
  let m := memory (3 / 4) 1 0
  have hm : 0 < m := Real.rpow_pos_of_pos (by norm_num) _
  have hm₁ : m ≤ 1 := by
    unfold m memory
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  let C := (C₁ + (C₃ + C₂)) / m
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨min e₁ (min e₂ b⁻¹), C, lt_min he₁ (lt_min he₂ (inv_pos.mpr (by linarith))),
    hC, ?_⟩
  intro ε hε W hp δ hδ hδε hW h hz H P V O R t
  have ht : 0 ≤ t := (div_pos D.shell.dStar.property (by positivity)).le
  have hbε : b ≤ ε.val⁻¹ := (le_inv_comm₀ (by linarith) ε.property.1).mpr
    ((hε.trans (min_le_right _ _)).trans (min_le_right _ _))
  have hκθ : κ ≤ θ.val := by
    change κ ≤ Real.sqrt 2 * κ
    exact le_mul_of_one_le_left hκ.le (by norm_num)
  let U := D.rootInput H (D.initialRoots V)
  let I := JetKernelOneStepCanonicalSelfIndex × U.Ix
  let J := (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → U.Ix)
  obtain ⟨_, _, hR, _⟩ := htrim ε (hε.trans (min_le_left _ _)) W hp δ hδ hδε hW h hz P
  have hcar : (∑' i, wickJoinedHighMassAt (U.term i) κ b t) ≤ ENNReal.ofReal (C₃ * δ) :=
    (ENNReal.tsum_le_tsum (fun i => wickJoinedHighMassAt_mono_rate (U.term i) hκθ b t ht)).trans
      (hcarry ε hbε W hp δ hδ hW h hz)
  have hcon : (∑' i : I ⊕ J, wickJoinedHighMassAt (O.term (.inr i)) κ b t) ≤
      ENNReal.ofReal (C₂ * δ) :=
    hcontract ε ((hε.trans (min_le_right _ _)).trans (min_le_left _ _)) W hp δ hδ hδε hW h hz P
  have hhigh : (∑' i, wickJoinedHighMassAt (O.term i) κ b t) ≤
      ENNReal.ofReal ((C₃ + C₂) * δ) := by
    change (∑' i : U.Ix ⊕ I ⊕ J, wickJoinedHighMassAt (O.term i) κ b t) ≤ _
    have he : (fun i : U.Ix ⊕ I ⊕ J => wickJoinedHighMassAt (O.term i) κ b t) =
        Sum.elim (fun i => wickJoinedHighMassAt (U.term i) κ b t)
          (fun i => wickJoinedHighMassAt (O.term (.inr i)) κ b t) := by
      funext i
      cases i <;> rfl
    calc
      _ = tsum (Sum.elim (fun i : U.Ix => wickJoinedHighMassAt (U.term i) κ b t)
          (fun i : I ⊕ J => wickJoinedHighMassAt (O.term (.inr i)) κ b t)) := congrArg tsum he
      _ = (∑' i, wickJoinedHighMassAt (U.term i) κ b t) +
          ∑' i : I ⊕ J, wickJoinedHighMassAt (O.term (.inr i)) κ b t :=
        ENNReal.summable.tsum_sum ENNReal.summable
      _ ≤ ENNReal.ofReal ((C₃ + C₂) * δ) := by
        rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add hcar hcon

  have hmass : (∑' i, wickJoinedNormAt (R.term i) κ b t) ≤
      ENNReal.ofReal (C * δ * m) := by
    refine (D.sineRem_sum_joinedNormAt_le hD O.term 1 κ b t ht).trans
      ((add_le_add hR hhigh).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [C]
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hm.ne']
    ring
  exact ⟨hmass.trans (ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right (mul_nonneg hC.le hδ) hm₁)),
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans hmass⟩

end TiltedIsing.Impl.RG.Packet3
