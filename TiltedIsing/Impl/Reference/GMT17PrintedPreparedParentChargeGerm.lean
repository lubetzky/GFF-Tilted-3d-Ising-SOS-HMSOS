-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeTest
import all TiltedIsing.Impl.Reference.GMT17PrintedMomentum
import all TiltedIsing.Impl.Reference.GMT17PrintedTopAnchoring
import all TiltedIsing.Impl.Reference.GMT17PrintedCarryJets
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-! # The conserving density of the charge-rotated printed packets -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native Filter MeasureTheory Metric Set
open scoped Topology

/-- Each reciprocal Majorana sector contributes its inverse change of
basis and its white-site shift on the physical conserving surface. -/
@[expose] noncomputable def preparedParentChargeDensity {n : ℕ}
    (α : Fin (n + 1) → Fin 4)
    (F : (Fin (n + 1) → Fin 4) → (Fin (n + 1) → Momentum) → ℂ)
    (k : Fin (n + 1) → Momentum) : ℂ :=
  ∑ γ : Fin (n + 1) → Fin 4,
    if ∃ m : Position, ∑ i, fermiPoint (γ i) = momentumShift m then
      F γ k * ∏ i, (chartMajoranaInverseEntry (γ i) (α i) * positionCharacter (k i) (chartCellSite (α i) 0))
    else 0

private theorem continuous_positionCharacter_site (x : Position) :
    Continuous (fun k : Momentum => positionCharacter k x) := by
  unfold positionCharacter
  fun_prop

private theorem reciprocal_of_axis_characters (A : Momentum)
    (hx : positionCharacter A e₁ = 1) (hy : positionCharacter A e₂ = 1) :
    ∃ m : Position, A = momentumShift m := by
  have hx' : Complex.exp ((A.1 : ℂ) * Complex.I) = 1 := by simpa [positionCharacter, e₁] using hx
  have hy' : Complex.exp ((A.2 : ℂ) * Complex.I) = 1 := by simpa [positionCharacter, e₂] using hy
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hx'
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hy'
  refine ⟨(m,n), Prod.ext ?_ ?_⟩
  · simpa [momentumShift, Complex.mul_im, mul_comm] using congrArg Complex.im hm
  · simpa [momentumShift, Complex.mul_im, mul_comm] using congrArg Complex.im hn

private theorem torusConserving_sum_character {n : ℕ} (γ : Fin (n + 1) → Fin 4)
    (p : FreeMomenta n) (x : Position) :
    positionCharacter (∑ i, torusConservingMomenta γ p i) x =
      positionCharacter (∑ i, fermiPoint (γ i)) x := by
  let A := ∑ i, fermiPoint (γ i)
  let P := A - ∑ i, p i
  have hsum : (∑ i, torusConservingMomenta γ p i) = wrapMomentum P + ∑ i, p i := by
    rw [Fin.sum_univ_succ]
    rfl
  obtain ⟨m, hm⟩ := wrapMomentum_residual P
  have hA : A = (∑ i, torusConservingMomenta γ p i) + momentumShift m := by
    rw [hsum, ← show P - wrapMomentum P = momentumShift m from hm]
    dsimp only [P]
    abel
  change _ = positionCharacter A x
  conv_rhs => rw [hA, positionCharacter_add_momentum,
    show positionCharacter (momentumShift m) x = 1 from positionCharacter_reciprocal m x, mul_one]

private theorem nonreciprocal_torus_leaves_ball {n : ℕ} (γ : Fin (n + 1) → Fin 4)
    (hγ : ¬ ∃ m : Position, ∑ i, fermiPoint (γ i) = momentumShift m) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : FreeMomenta n, ∃ i, torusConservingMomenta γ p i ∉ ball 0 r := by
  let A := ∑ i, fermiPoint (γ i)
  have h : ∃ x : Position, positionCharacter A x ≠ 1 := by
    by_contra! H
    exact hγ (reciprocal_of_axis_characters A (H e₁) (H e₂))
  obtain ⟨x, hx⟩ := h
  let f (k : Fin (n + 1) → Momentum) := positionCharacter (∑ i, k i) x
  have hf : Continuous f := (continuous_positionCharacter_site x).comp (by fun_prop)
  have ho : IsOpen {k | f k ≠ positionCharacter A x} := isOpen_ne_fun hf continuous_const
  have h0 : (0 : Fin (n + 1) → Momentum) ∈ {k | f k ≠ positionCharacter A x} := by
    simpa [f, positionCharacter] using Ne.symm hx
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h0)
  refine ⟨r, hr, fun p => ?_⟩
  by_contra! hp
  have hk : torusConservingMomenta γ p ∈ ball 0 r := by rw [ball_pi _ hr]; exact fun i _ => hp i
  exact (hsub hk) (torusConserving_sum_character γ p x)

/-- After restricting packets to the outgoing conserving germ, only
reciprocal Majorana sectors remain. The rotation is performed on each
original field occurrence before the test integral. -/
theorem preparedParent_charge_hasConservingGerm {j n : ℕ}
    (α : Fin (n + 1) → Fin 4)
    (F : (Fin (n + 1) → Fin 4) → (Fin (n + 1) → Momentum) → ℂ)
    (hF : ∀ γ, Continuous (F γ)) :
    HasConservingGerm
      (fun q : Probe j (n + 1) => ∑ γ : Fin (n + 1) → Fin 4,
        torusPairing (preparedParentChargeProbe q γ) (F γ))
      α (preparedParentChargeDensity α F ∘ conservingMomenta) := by
  let I := Fin (n + 1) → Fin 4
  let V (γ : I) (k : Fin (n + 1) → Momentum) :=
    if ∃ m : Position, ∑ i, fermiPoint (γ i) = momentumShift m then
      F γ k * ∏ i, (chartMajoranaInverseEntry (γ i) (α i) * positionCharacter (k i) (chartCellSite (α i) 0))
    else 0
  have hc (γ : I) : Continuous (V γ) := by
    unfold V
    split_ifs
    · apply (hF γ).mul
      exact continuous_finsetProd _ fun i _ =>
        ((continuous_positionCharacter_site _).comp (continuous_apply i)).const_mul _
    · exact continuous_const
  have heach (γ : I) : ∃ r : ℝ, 0 < r ∧ ∀ (q : Probe j (n + 1)), q.color = α →
      (∀ i, tsupport (q.packet i).density ⊆ ball 0 r) →
      torusPairing (preparedParentChargeProbe q γ) (F γ) = conservingPairing q (V γ ∘ conservingMomenta) := by
    by_cases hγ : ∃ m : Position, ∑ i, fermiPoint (γ i) = momentumShift m
    · obtain ⟨m, hm⟩ := hγ
      have hRec : ∃ m : Position, ∑ i, fermiPoint (γ i) = momentumShift m := ⟨m, hm⟩
      have hmem : {p : FreeMomenta n | conservingMomenta p 0 ∈ centralCell} ∈ 𝓝 0 := by
        apply ((continuous_conservingMomenta (0 : Fin (n + 1))).continuousAt).preimage_mem_nhds
        simpa only [conservingMomenta_zero, Pi.zero_apply] using centralCell_mem_nhds_zero
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hmem
      refine ⟨r, hr, fun q hq hs => ?_⟩
      unfold torusPairing conservingPairing
      congr 1
      apply integral_congr_ae
      apply Eventually.of_forall
      intro p
      have hk : (preparedParentChargeProbe q γ).color = γ := rfl
      rw [hk]
      dsimp only
      by_cases hp : p ∈ ball 0 r
      · rw [torusConservingMomenta_eq_of_mem hm (hsub hp)]
        simp only [preparedParentChargeProbe, preparedParentChargePacket, Function.comp_apply,
          conservingWeight, V, hRec, ite_true, hq]
        simp_rw [← mul_assoc]
        rw [Finset.prod_mul_distrib]
        ring
      · have hn : ¬ ‖p‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hp
        obtain ⟨i, hi⟩ := not_forall.mp (fun h => hn ((pi_norm_lt_iff hr).mpr h))
        have hzero : (q.packet i.succ).density (p i) = 0 := by
          by_contra hz
          exact hi (by simpa [Metric.mem_ball, dist_zero_right] using hs i.succ (subset_closure hz))
        have hw : (∏ l, ((preparedParentChargeProbe q γ).packet l).density
            (torusConservingMomenta γ p l)) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i.succ)
          simp [preparedParentChargeProbe, preparedParentChargePacket, torusConservingMomenta, hzero]
        rw [hw, conservingWeight_eq_zero_of_not_mem_ball q hr hs hp, mul_zero, mul_zero]
    · obtain ⟨r, hr, hball⟩ := nonreciprocal_torus_leaves_ball γ hγ
      refine ⟨r, hr, fun q _ hs => ?_⟩
      have hw (p : FreeMomenta n) : (∏ l, ((preparedParentChargeProbe q γ).packet l).density
          (torusConservingMomenta γ p l)) = 0 := by
        obtain ⟨i, hi⟩ := hball p
        have hz : (q.packet i).density (torusConservingMomenta γ p i) = 0 := by
          by_contra h
          exact hi (hs i (subset_closure h))
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [preparedParentChargeProbe, preparedParentChargePacket, hz]
      simp only [V, hγ, ite_false, torusPairing, conservingPairing, Function.comp_apply,
        show (preparedParentChargeProbe q γ).color = γ from rfl, hw, mul_zero, zero_mul, integral_zero]
  choose r hr hq using heach
  obtain ⟨γ₀, _, hmin⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  refine ⟨r γ₀, hr γ₀, ?_, fun q hα hs => ?_⟩
  · exact ((continuous_finsetSum _ fun γ _ => hc γ).comp continuous_conservingTuple).continuousOn
  · have ht (γ : I) := hq γ q hα (fun i => (hs i).trans (ball_subset_ball (hmin γ (Finset.mem_univ γ))))
    simp_rw [ht]
    unfold conservingPairing
    rw [← Finset.mul_sum, ← integral_finsetSum]
    · simp only [Function.comp_apply, preparedParentChargeDensity, Finset.sum_mul, V]
    · intro γ _
      exact integrable_conservingTest_of_continuousOn q (hr γ₀)
        ((hc γ).comp continuous_conservingTuple).continuousOn hs

end TiltedIsing.Impl.Reference.GMT17Printed
