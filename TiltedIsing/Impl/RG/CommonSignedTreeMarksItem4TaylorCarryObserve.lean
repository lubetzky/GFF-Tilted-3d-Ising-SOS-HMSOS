-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PreparedUnary

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4LocalBirth
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorCarry
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4LocalReplacementEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedCarry
import Mathlib.Tactic

/-! # A quantitative observation of the Taylor carry -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The Taylor carry of the prescribed local coordinates has a uniform
raw bound. The fixed-trim input pays the other carries at the same
degree weight, using the dyadic scale gap. -/
theorem KernelChart.item4_taylorCarry_rawMass_of_trim (D : KernelChart) (hD : D.loc = .taylor)
    (κ b : ℝ) (hκ : 0 < κ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
      (ε m : ℝ), 0 ≤ ε → ε ≤ 1 → 0 ≤ m →
      ‖(H (Fin.last (j + 1))).1‖ ≤ ε → ‖KernelChart.z H‖ ≤ ε →
      ‖KernelChart.z H‖ ≤ 1 / 96 →
      (∀ i, (R.term i).IsIrrelevant) →
      let s := infraredScale D.shell (j + 1)
      let t := infraredScale D.shell (j + 2)
      (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal m →
      let U := D.rootInput H (R.insert (D.oldLocal H))
      (∑' i, (U.term i).normAt κ b t) ≤ ENNReal.ofReal (C * ε + m) := by
  obtain ⟨L, hL, hLocal⟩ := D.item4_unaryLocalEnvelope κ b hb
  refine ⟨24 * L, by positivity, ?_⟩
  intro j H R ε m hε hε₁ hm hLoc hz hz₀ hI s t hMass U
  let ζ := 1 + KernelChart.z H
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have ht' : t = s / 2 := infraredScale_succ D.shell (j + 1)
  have hb' := zero_lt_one.trans_le hb
  have hz' : ‖ζ - 1‖ ≤ 1 / 96 := by simpa only [ζ, add_sub_cancel_left]
  have hζlo : (1 / 2 : ℝ) ≤ ‖ζ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ζ
    rw [norm_one, norm_sub_rev] at h
    linarith only [h, hz']
  have hζ : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hζlo)
  have hU : U = (D.taylorMarkInput H R).map (JetKernel.normalize ζ) :=
    (D.rootInput_eq_oldUnitMap H _ hζ).trans
      (congrArg (fun U => U.map (JetKernel.normalize ζ)) (D.taylorMarkInput_eq H R).symm)
  let F (K : JetKernel D.p) := (K.normalize ζ).normAt κ b t
  have hLocalForm (K : JetKernel D.p)
      (hDeg : ∀ n : ℕ, 4 < n → ∀ a x, K.value n a x = 0)
      (hK : wickJoinedNormAt K κ b s ≤ ENNReal.ofReal (L * ε)) :
      F K ≤ ENNReal.ofReal (8 * (L * ε)) := by
    dsimp only [F]
    rw [ht', ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_ofNat]
    refine (wickNormAt_le_joinedNormAt _ _ _ _ hκ.le (half_pos hs).le).trans
      ((wickJoinedNormAt_half_le_reweight_pretrim _ _ _ _ hκ.le hs).trans ?_)
    exact (item4_normalize_joinedPretrim_le_of_degree_four K hb' hs ζ hζlo hDeg).trans
      (mul_le_mul_right hK _)
  let Q := (jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize ζ⁻¹
  let V := (D.kin (j + 1) (KernelChart.z H)).smul (-1)
  let W := D.oldLocal H
  have hQ (n : ℕ) (hn : 4 < n) (a : Fin n → JetLeg) (x : Fin n → Pt) : Q.value n a x = 0 := by
    have h := show n ≠ 4 by omega
    simp [Q, JetKernel.normalize, jetLocalQuartic, JetKernel.onsite, h]
  have hV (n : ℕ) (hn : 4 < n) (a : Fin n → JetLeg) (x : Fin n → Pt) : V.value n a x = 0 := by
    simp only [V, KernelChart.kin, JetKernel.smul, item4_embed_le_four D _ _ n hn, mul_zero]
  have hW (n : ℕ) (hn : 4 < n) (a : Fin n → JetLeg) (x : Fin n → Pt) : W.value n a x = 0 := by
    simp only [W, KernelChart.oldLocal, KernelChart.kin, JetKernel.add, item4_embed_le_four D _ _ n hn, add_zero]
  have hD' : D.loc ≠ .sine := hD.trans_ne (fun h => Loc.noConfusion h)
  have hQmass : F Q ≤ ENNReal.ofReal (8 * (L * ε)) :=
    hLocalForm Q hQ (hLocal j H ε hε hε₁ hLoc hz (.inl ()))
  have hVmass : F V ≤ ENNReal.ofReal (8 * (L * ε)) := by
    apply hLocalForm V hV
    simpa only [KernelChart.item4UnaryInput, hD', ite_false, KernelRoots.insert,
      Sum.elim_inr, Sum.elim_inl, V] using hLocal j H ε hε hε₁ hLoc hz (.inr (.inl ()))
  have hWmass : F W ≤ ENNReal.ofReal (8 * (L * ε)) := by
    apply hLocalForm W hW
    simpa only [KernelChart.item4UnaryInput, hD', ite_false, KernelRoots.insert,
      Sum.elim_inr, Sum.elim_inl, W] using hLocal j H ε hε hε₁ hLoc hz (.inr (.inr (.inl ())))
  have hnorm (i : R.Ix) : F (R.term i) ≤ wickJoinedNormAt (R.term i) κ b s := by
    have hc : ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
    refine (wickNormAt_le_joinedNormAt _ _ _ _ hκ.le ht.le).trans ?_
    rw [ht']
    exact (wickJoinedNormAt_irrelevant_carry_bound (hI i) ζ hz' κ b s hκ.le hb'.le hs).trans
      ((mul_le_mul_left hc _).trans_eq (one_mul _))
  have hRest : (∑' i, F (R.term i)) ≤ ENNReal.ofReal m := (ENNReal.tsum_le_tsum hnorm).trans hMass
  rw [hU]
  change (∑' i, F ((D.taylorMarkInput H R).term i)) ≤ _
  simp only [KernelChart.taylorMarkInput, insert_weight_sum]
  refine (add_le_add hQmass (add_le_add hVmass (add_le_add hWmass hRest))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) hm, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact congrArg ENNReal.ofReal (by ring)

end TiltedIsing.Impl.RG.Packet3
