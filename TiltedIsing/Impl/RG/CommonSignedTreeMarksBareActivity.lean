-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlacement
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksOrdinaryActivity
import TiltedIsing.Impl.RG.JetKernelInitialEmbedding
import Mathlib.Tactic

/-! # The complete ordinary child at a physical root -/

public section

namespace TiltedIsing.Impl.RG.P188

open Lozenge Packet3 Weak51
open scoped BigOperators ENNReal

local instance bareActivityFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The ordered, zero-jet physical lift of a bare seed pays
the support weight and the two Fermi choices from the degree reserve. -/
theorem rootedBareInputMass_le_of_reserve
    (W : RenormalizedQuasiparticleInteraction) (seed : Finset FieldOccurrence → ℂ)
    (a c aWide cWide : Pos) {u : ℝ} (hu : 0 ≤ u)
    (ha : a.val ≤ aWide.val) (hc : 2 * c.val * Real.exp u ≤ cWide.val)
    (hW : ∀ n l x, W.kernel n l x =
      initialEndpoint_orderedSupport seed (initialEndpoint_originalTuple l (fun i => -x i)) *
        infraredFermiPhase W.fermiPoint l x) (root : FieldOccurrence) :
    (∑' (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt),
      let S := Finset.univ.image fun j => (correctionSite (l j, x j)).1
      if root ∈ S then
        ENNReal.ofReal (‖W.toJetKernel.value n l x‖ * (c.val^n / n.factorial) *
          Real.exp (a.val * anchoredTreeLength S)) * rootedTreeExpWeight (ENNReal.ofReal u) S
      else 0) ≤ anchoredKernelNorm seed aWide cWide := by
  classical
  have hc₀ : 0 < c.val := c.property
  let term (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) : ℝ≥0∞ :=
    let S := Finset.univ.image fun j => (correctionSite (l j, x j)).1
    if root ∈ S then
      ENNReal.ofReal (‖W.toJetKernel.value n l x‖ * (c.val^n / n.factorial) *
        Real.exp (a.val * anchoredTreeLength S)) * rootedTreeExpWeight (ENNReal.ofReal u) S
    else 0
  change (∑' n, ∑' l, ∑' x, term n l x) ≤ _
  calc
    _ ≤ ∑' (n : ℕ) (l : Fin n → Fin 4) (x : Fin n → Pt),
        let S := Finset.univ.image (initialEndpoint_originalTuple l (fun i => -x i))
        if root ∈ S then
          ENNReal.ofReal (‖initialEndpoint_orderedSupport seed
            (initialEndpoint_originalTuple l (fun i => -x i)) *
            infraredFermiPhase W.fermiPoint l x‖ *
            ((cWide.val / 2)^n / n.factorial) *
            Real.exp (aWide.val * anchoredTreeLength S))
        else 0 := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      have hder (l : Fin n → JetLeg) :
          (∑' x, term n l x) =
            if (∀ i, (l i).2 = JetMultiIndex.zero) then
              ∑' x, term n (fun i => ((l i).1, JetMultiIndex.zero)) x
            else 0 := by
        split_ifs with h
        · congr 1
          funext x
          exact congrArg (fun v => term n v x)
            (funext fun i => Prod.ext rfl (h i))
        · push Not at h
          simp [term, W.toJetKernel_derivative n l h]
      rw [tsum_fintype]
      rw [Finset.sum_congr rfl (fun l (_ : l ∈ Finset.univ) => hder l)]
      rw [jetWord_sum_prescribed_derivatives n (fun _ => JetMultiIndex.zero)
        (fun l => ∑' x, term n (fun j => (l j, JetMultiIndex.zero)) x), ← tsum_fintype (L := SummationFilter.unconditional (Fin n → Fin 4))]
      refine ENNReal.tsum_le_tsum fun l => ENNReal.tsum_le_tsum fun x => ?_
      let S := Finset.univ.image (initialEndpoint_originalTuple l (fun i => -x i))
      change (if root ∈ S then
        ENNReal.ofReal (‖W.toJetKernel.value n (fun j => (l j, JetMultiIndex.zero)) x‖ *
          (c.val^n / n.factorial) * Real.exp (a.val * anchoredTreeLength S)) *
          rootedTreeExpWeight (ENNReal.ofReal u) S else 0) ≤ _
      change _ ≤ if root ∈ S then _ else 0
      split_ifs with hr
      · by_cases hn : 2 ≤ n
        · rw [W.toJetKernel_zeroJets n hn, hW]
          change ENNReal.ofReal (‖initialEndpoint_orderedSupport seed
            (initialEndpoint_originalTuple l (fun i => -x i)) *
              infraredFermiPhase W.fermiPoint l x‖ * _ * _) * _ ≤ _
          rw [firstTreeExpWeight_ofReal u hu, ← ENNReal.ofReal_mul
            (by positivity : 0 ≤ ‖initialEndpoint_orderedSupport seed
              (initialEndpoint_originalTuple l (fun i => -x i)) *
                infraredFermiPhase W.fermiPoint l x‖ *
              (c.val^n / n.factorial) * Real.exp (a.val * anchoredTreeLength S))]
          apply ENNReal.ofReal_le_ofReal
          have hlen : 0 ≤ anchoredTreeLength S := by
            obtain ⟨G, _, hG, _⟩ := anchoredTreeLength_attains_minimum S ⟨root, hr⟩
            rw [hG]
            apply Finset.sum_nonneg
            intro e _
            induction e using Sym2.ind with
            | h v w => exact Real.sqrt_nonneg _
          have hcard : (S.card : ℝ) ≤ n := by
            have h := (Finset.card_image_le : S.card ≤ (Finset.univ : Finset (Fin n)).card)
            simpa using (show (S.card : ℝ) ≤ ((Finset.univ : Finset (Fin n)).card : ℝ)
              by exact_mod_cast h)
          rw [mul_right_comm]
          calc
            _ ≤ ‖initialEndpoint_orderedSupport seed
              (initialEndpoint_originalTuple l (fun i => -x i)) *
                infraredFermiPhase W.fermiPoint l x‖ *
              (c.val^n / n.factorial) * Real.exp (u * n) *
                Real.exp (aWide.val * anchoredTreeLength S) := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcard hu)) (by positivity))
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hlen))
                (Real.exp_nonneg _) (by positivity)
            _ ≤ _ := by
              rw [mul_comm u (n : ℝ), Real.exp_nat_mul]
              have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ c.val * Real.exp u)
                (show c.val * Real.exp u ≤ cWide.val / 2 by linarith) n
              rw [mul_pow] at hpow
              exact mul_le_mul_of_nonneg_right (by
                rw [mul_assoc, div_mul_eq_mul_div]
                exact mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hpow (by positivity)) (norm_nonneg _))
                (Real.exp_nonneg _)
        · have hz := W.toJetKernel.support n (fun j => (l j, JetMultiIndex.zero))
            (fun h => hn h.1) x
          simp [hz]
      · exact bot_le
    _ ≤ _ := orderedOrdinaryMass_le_anchoredNorm seed aWide cWide W.fermiPoint root

end TiltedIsing.Impl.RG.P188
