-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTrimAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffCofinal
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidTrimCLM

import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsWindows
import TiltedIsing.Impl.RG.JetKernelTruncation
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Exhaustion through the fixed ordinary remainder trim -/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem tendsto_fullSpace_of_coefficientMass_domination
    {ι : Type*} {f : Filter ι} [f.NeBot] {p : Fin 2 → ℝ × ℝ}
    (Q : JetKernelTreeNormParameters) (U : ι → JetKernelTreeFullSpace p Q)
    (K : JetKernelTreeFullSpace p Q)
    (B : (Σ n : ℕ, (Fin (n + 2) → JetLeg) × RGAnchoredPositionTuple (n + 1)) → ENNReal)
    (hB : (∑' i, B i) < ⊤)
    (hU : ∀ t i, (U t).val.coefficientNormMass Q.κ Q.ρ Q.s i ≤ B i)
    (hlim : ∀ i : (Σ n : ℕ, (Fin (n + 2) → JetLeg) × RGAnchoredPositionTuple (n + 1)),
      Tendsto (fun t => (U t).val.value (i.1 + 2) i.2.1 i.2.2.val) f
        (𝓝 (K.val.value (i.1 + 2) i.2.1 i.2.2.val))) :
    Tendsto U f (𝓝 K) := by
  let J := Σ n : ℕ, (Fin (n + 2) → JetLeg) × RGAnchoredPositionTuple (n + 1)
  let w (i : J) := (Q.ρ ^ (i.1 + 2) * Q.s ^ ((i.1 + 2 : ℝ) / 2 - 2)) *
    ((i.1 + 2).factorial : ℝ)⁻¹ * (Q.s ^ jetWordOrder i.2.1 * jetPositionWeight Q.κ Q.s i.2.2.val)
  have hdegree (i : J) : 0 ≤ Q.ρ ^ (i.1 + 2) * Q.s ^ ((i.1 + 2 : ℝ) / 2 - 2) :=
    mul_nonneg (pow_nonneg Q.rho_pos.le _) (Real.rpow_nonneg Q.scale_pos.le _)
  have hspace (i : J) : 0 ≤ Q.s ^ jetWordOrder i.2.1 * jetPositionWeight Q.κ Q.s i.2.2.val :=
    mul_nonneg (pow_nonneg Q.scale_pos.le _) (Real.exp_nonneg _)
  have hw (i : J) : 0 ≤ w i :=
    mul_nonneg (mul_nonneg (hdegree i) (inv_nonneg.mpr (Nat.cast_nonneg _))) (hspace i)
  have hm (L : JetKernel p) (i : J) :
      (L.coefficientNormMass Q.κ Q.ρ Q.s i).toReal =
        w i * ‖L.value (i.1 + 2) i.2.1 i.2.2.val‖ := by
    simp only [JetKernel.coefficientNormMass, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (hdegree i),
      ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) (hspace i)),
      w]
    ring
  have hdom (t : ι) (i : J) :
      w i * ‖(U t).val.value (i.1 + 2) i.2.1 i.2.2.val‖ ≤ (B i).toReal := by
    rw [← hm]
    exact ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hB.ne i) (hU t i)
  have hK (i : J) : w i * ‖K.val.value (i.1 + 2) i.2.1 i.2.2.val‖ ≤ (B i).toReal :=
    le_of_tendsto (tendsto_const_nhds.mul (hlim i).norm)
      (Eventually.of_forall fun t => hdom t i)
  let V (t : ι) (i : J) := ((U t - K).val.coefficientNormMass Q.κ Q.ρ Q.s i).toReal
  have hv (t : ι) (i : J) : V t i =
      w i * ‖(U t).val.value (i.1 + 2) i.2.1 i.2.2.val -
        K.val.value (i.1 + 2) i.2.1 i.2.2.val‖ := by
    change ((U t - K).val.coefficientNormMass Q.κ Q.ρ Q.s i).toReal = _
    rw [hm]
    congr 1
    change ‖_ + -1 * _‖ = _
    rw [neg_one_mul, sub_eq_add_neg]
  have hV (i : J) : Tendsto (fun t => V t i) f (𝓝 0) := by
    simp_rw [hv]
    simpa only [sub_self, norm_zero, mul_zero] using
      (tendsto_const_nhds (x := w i)).mul
        (((hlim i).sub (tendsto_const_nhds (x := K.val.value (i.1 + 2) i.2.1 i.2.2.val))).norm)
  have hb (t : ι) (i : J) : ‖V t i‖ ≤ 2 * (B i).toReal := by
    have h : 0 ≤ V t i := ENNReal.toReal_nonneg
    rw [Real.norm_of_nonneg h, hv]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hw i)).trans ?_
    rw [mul_add, two_mul]
    exact add_le_add (hdom t i) (hK i)
  have hsum := tendsto_tsum_of_dominated_convergence
    ((ENNReal.summable_toReal hB.ne).mul_left 2) hV (Eventually.of_forall hb)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he (t : ι) : ‖U t - K‖ = ∑' i, V t i := by
    change ((U t - K).val.normAt Q.κ Q.ρ Q.s).toReal = _
    rw [JetKernel.normAt_eq_coefficientMass, ENNReal.tsum_toReal_eq]
    intro i
    refine ENNReal.ne_top_of_tsum_ne_top ?_ i
    rw [← JetKernel.normAt_eq_coefficientMass]
    exact (U t - K).property.ne
  simpa only [he, tsum_zero] using hsum

/-- The fixed trim on the moving ordinary masks converges coefficientwise
when the incoming field coefficients have a common summable weighted
majorant. The actual low window selects the columns and exhausts their
anchored tuples. The same proof uses either chart and a valid sampler. -/
theorem KernelChart.tendsto_item5FiniteOrdinaryTrim_of_coefficientMass
    (D : KernelChart) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
      ∀ j b, 1 ≤ b → ∀ (U : Item5Cutoff → JetKernel D.p) (K : JetKernel D.p),
      let s := infraredScale D.shell (j + 1)
      let θ := Real.sqrt 2 * κ
      (∀ n l x, Tendsto (fun F => (U F).value n l x) Item5Cutoff.exhaustion (𝓝 (K.value n l x))) →
      (∃ B : (Σ n : ℕ, (Fin (n + 2) → JetLeg) × RGAnchoredPositionTuple (n + 1)) → ENNReal,
        (∑' i, B i) < ⊤ ∧ ∀ F i, (U F).coefficientNormMass θ b s i ≤ B i) →
      ∀ n l x, Tendsto (fun F : Item5Cutoff => (D.item5FiniteOrdinaryTrim F.1 j (U F)).value n l x)
        Item5Cutoff.exhaustion (𝓝 ((D.rem (j + 1) K).value n l x)) := by
  obtain ⟨cap, hcap, hL⟩ := D.fixedRem_exists_clm_of_valid hValid
  refine ⟨cap, hcap, ?_⟩
  intro κ hκ hκcap j b hb U K s θ hlim ⟨B, hB, hdom⟩
  let cutoffNeBot := Item5Cutoff.exhaustion_neBot
  let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let Q : JetKernelTreeNormParameters := ⟨θ, b, s, zero_lt_one.trans_le hb, hs⟩
  let P : JetKernelTreeNormParameters := ⟨κ, b, s, zero_lt_one.trans_le hb, hs⟩
  obtain ⟨L, hL⟩ := hL hκ hκcap j hb
  let W (F : Item5Cutoff) := planeWindowMask (F.1.ordinary_closed j) (U F)
  have hW (F : Item5Cutoff) (i) : (W F).coefficientNormMass θ b s i ≤ B i := by
    simp only [JetKernel.coefficientNormMass, W, planeWindowMask]
    split
    · exact hdom F i
    · simp
  have hpoint (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      Tendsto (fun F => (W F).value n a x) Item5Cutoff.exhaustion (𝓝 (K.value n a x)) := by
    cases n with
    | zero =>
      have hz (A : JetKernel D.p) : A.value 0 a x = 0 := A.support 0 a (by omega) x
      simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ)))
    | succ n =>
      have hmem := (tendsto_atTop.mp (Item5Cutoff.tendsto_ordinary j n)) {anchorFields x}
      apply (hlim (n + 1) a x).congr'
      filter_upwards [hmem] with F hF
      have hx := hF (Finset.mem_singleton_self (anchorFields x))
      simp only [W, planeWindowMask, planeWindowContains, hx, ite_true]
  have hK (i) : K.coefficientNormMass θ b s i ≤ B i := by
    have h : Tendsto (fun F => (W F).coefficientNormMass θ b s i) Item5Cutoff.exhaustion
        (𝓝 (K.coefficientNormMass θ b s i)) := by
      let c := ENNReal.ofReal (b ^ (i.1 + 2) * s ^ ((i.1 + 2 : ℝ) / 2 - 2)) *
        ((i.1 + 2).factorial : ENNReal)⁻¹
      have hc : c ≠ ⊤ :=
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr (by positivity))).ne
      change Tendsto (fun F => c * ENNReal.ofReal
        (‖(W F).value (i.1 + 2) i.2.1 i.2.2.val‖ *
          (s ^ jetWordOrder i.2.1 * jetPositionWeight θ s i.2.2.val)))
        Item5Cutoff.exhaustion (𝓝 (K.coefficientNormMass θ b s i))
      exact ((ENNReal.continuous_const_mul hc).continuousAt.tendsto.comp
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((hpoint (i.1 + 2) i.2.1 i.2.2.val).norm.mul_const _)))
    exact le_of_tendsto h (Eventually.of_forall fun F => hW F i)
  have hfinite (A : JetKernel D.p) (hA : ∀ i, A.coefficientNormMass θ b s i ≤ B i) :
      A.FiniteAt θ b s := by
    change A.normAt θ b s < ⊤
    rw [JetKernel.normAt_eq_coefficientMass]
    exact (ENNReal.tsum_le_tsum hA).trans_lt hB
  let V (F : Item5Cutoff) : JetKernelTreeFullSpace D.p Q := ⟨W F, hfinite _ (hW F)⟩
  let T : JetKernelTreeFullSpace D.p Q := ⟨K, hfinite _ hK⟩
  have hV : Tendsto V Item5Cutoff.exhaustion (𝓝 T) :=
    tendsto_fullSpace_of_coefficientMass_domination Q V T B hB hW (fun i => hpoint _ _ _)
  intro n a x
  rcases n with _ | _ | n
  · have hz (A : JetKernel D.p) : A.value 0 a x = 0 := A.support 0 a (by omega) x
    simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ)))
  · have hz (A : JetKernel D.p) : A.value 1 a x = 0 := A.support 1 a (by omega) x
    simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ)))
  · have ht := ((jetKernelTreeFullCoefficientCLM P n a x).continuous.tendsto (L T)).comp
        ((L.continuous.tendsto T).comp hV)
    have ht' : Tendsto (fun F => (D.rem (j + 1) (W F)).value (n + 2) a x)
        Item5Cutoff.exhaustion (𝓝 ((D.rem (j + 1) K).value (n + 2) a x)) := by
      change Tendsto (fun F => (L (V F)).val.value (n + 2) a x) Item5Cutoff.exhaustion
        (𝓝 ((L T).val.value (n + 2) a x)) at ht
      simp only [hL, V, T] at ht
      exact ht
    have hcarry (A : Item5Cutoff → JetKernel D.p)
        (h : Tendsto (fun F => (A F).value (n + 2) a x) Item5Cutoff.exhaustion
          (𝓝 (K.value (n + 2) a x))) :
        Tendsto (fun F => (A F).retainIrrelevant.value (n + 2) a x) Item5Cutoff.exhaustion
          (𝓝 (K.retainIrrelevant.value (n + 2) a x)) := by
      by_cases ha : jetIrrelevantWord a
      · simpa only [JetKernel.retainIrrelevant, ite_eq_left ha] using h
      · simpa only [JetKernel.retainIrrelevant, ite_eq_right ha] using tendsto_const_nhds (x := (0 : ℂ))
    convert ((hcarry U (hlim _ _ _)).add (ht'.sub (hcarry W (hpoint _ _ _)))) using 1
    · funext F
      unfold item5FiniteOrdinaryTrim
      simp only [W, JetKernel.add, JetKernel.smul]
      ring
    · congr 1
      ring

end TiltedIsing.Impl.RG.Packet3
