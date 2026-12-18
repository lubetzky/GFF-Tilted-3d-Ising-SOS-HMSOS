-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTotalMass

/-! # Spatially weighted readout mass from the rooted Taylor norm

A nonempty monomial can be charged to a pinned generator. The number
of pin sites is proportional to the number of grid cells, so the
cell-area factor in the pinned norm cancels in the volume-normalized
readout used in GMT20 Appendix B.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

/-- Combining the pinned bounds and cancelling the cell area yields a
bound on any linear readout whose kernel spends the input diameter weight. -/
theorem taylorJet_totalReadout_le_of_spatialActivity
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (k : ℕ)
    {κ ρ δ K : ℝ} (hρ : 1 ≤ ρ) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (Y : Algebra (taylorJetDim N))
    (hY : ∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤
      ENNReal.ofReal (δ * (L/N)^2))
    (p : Algebra (taylorJetDim N) →ₗ[ℂ] ℂ)
    (hp0 : p (monomialBasis (taylorJetDim N) ∅) = 0)
    (hp : ∀ S : Finset (Fin (2 * taylorJetDim N)), S.Nonempty →
      (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 →
      let s := ((2 : ℝ)^k)⁻¹
      ‖p (monomialBasis (taylorJetDim N) S)‖ ≤
        K / L^2 * (s ^ ((S.card : ℝ) / 2 - 2) *
          s ^ (∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) *
          (taylorJetDiameterWeight L N k κ S).toReal)) :
    ‖p Y‖ ≤ K * Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) * δ := by
  classical
  let G := Fin (2 * taylorJetDim N)
  let b := monomialBasis (taylorJetDim N)
  let s := ((2 : ℝ)^k)⁻¹
  let f (S : Finset G) := ‖b.repr Y S‖ * (s ^ ((S.card : ℝ) / 2 - 2) *
    s ^ (∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2)) *
    (taylorJetDiameterWeight L N k κ S).toReal
  have hf (S : Finset G) : 0 ≤ f S := by
    dsimp only [f, s]
    positivity
  have hpin (g : G) : (∑ S ∈ Finset.univ.filter (fun S : Finset G => g ∈ S), f S) ≤
      δ * (L/N)^2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hδ (sq_nonneg _))).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => hf S)]
    refine le_trans ?_ (hY g)
    unfold taylorJetDiameterPhysicalActivity rootedJetActivity
    refine Finset.sum_le_sum fun S _ => ?_
    let w := taylorJetDiameterWeight L N k κ S
    let a := ‖b.repr Y S‖ * (s ^ ((S.card : ℝ) / 2 - 2) *
      s ^ (∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2))
    have hw : w ≠ ⊤ := by unfold w taylorJetDiameterWeight; exact ENNReal.ofReal_ne_top
    have ha : 0 ≤ a := by dsimp [a,s]; positivity
    change ENNReal.ofReal (a * w.toReal) ≤
      ENNReal.ofReal a * (ENNReal.ofReal (ρ^S.card) * w)
    rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_toReal hw]
    have hbase : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (ρ^S.card) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hρ)
    exact mul_le_mul' le_rfl (le_mul_of_one_le_left' hbase)
  have hmass : (∑ S : Finset G, if S.Nonempty then f S else 0) ≤
      (Fintype.card G : ℝ) * (δ * (L/N)^2) := by
    calc
      _ ≤ ∑ S : Finset G, ∑ g : G, if g ∈ S then f S else 0 := by
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases he : S.Nonempty
        · obtain ⟨g, hg⟩ := he
          rw [ite_eq_left ⟨g, hg⟩]
          exact (ite_eq_left hg).ge.trans
            (Finset.single_le_sum (f := fun g : G => if g ∈ S then f S else 0)
              (fun _ _ => by split_ifs <;> simp [hf]) (Finset.mem_univ g))
        · rw [ite_eq_right he]
          exact Finset.sum_nonneg fun g _ => by split_ifs <;> simp [hf]
      _ = ∑ g : G, ∑ S ∈ Finset.univ.filter (fun S : Finset G => g ∈ S), f S := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_filter]
      _ ≤ ∑ _g : G, δ * (L/N)^2 := Finset.sum_le_sum fun g _ => hpin g
      _ = _ := by simp [nsmul_eq_mul]
  have hread : ‖p Y‖ ≤ (K / L^2) * ∑ S : Finset G, if S.Nonempty then f S else 0 := by
    conv_lhs => rw [← b.sum_repr Y, map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [map_smul, smul_eq_mul, norm_mul]
    by_cases he : S.Nonempty
    · rw [ite_eq_left he]
      by_cases hS : b.repr Y S = 0
      · simp [f, hS]
      · have h := mul_le_mul_of_nonneg_left (hp S he hS) (norm_nonneg (b.repr Y S))
        let a := ‖b.repr Y S‖
        let u := s ^ ((S.card : ℝ) / 2 - 2) *
          s ^ (∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2)
        let w := (taylorJetDiameterWeight L N k κ S).toReal
        change a * ‖p (b S)‖ ≤ (K / L^2) * (a * u * w)
        change a * ‖p (b S)‖ ≤ a * ((K / L^2) * (u * w)) at h
        exact h.trans_eq (by ac_rfl)
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, hp0, norm_zero, mul_zero]
      simp
  refine (hread.trans (mul_le_mul_of_nonneg_left hmass (by positivity))).trans_eq ?_
  dsimp only [G]
  rw [taylorJetGenerator_card, Nat.cast_mul, Nat.cast_pow]
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp <;> ring

end TiltedIsing.Impl.Reference.GMT20Parameters
