-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTotalMass
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRootedComparison
import Mathlib.Tactic

/-! # Volume normalization of the rooted Taylor comparison

Summing a rooted bound charges each nonzero term to an occupied
generator in its first endpoint. The number of generators per unit
area cancels the cell area in the pinned estimate.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- The volume-normalized order bound. A positive tuple mass can
be charged to the first endpoint and the cell area cancels exactly. -/
theorem taylorTupleMass_div_volume_le_of_pinned
    {N : ℕ} (hN : 0 < N) {ℓ : ℝ} (hℓ : 0 < ℓ) {r : ℕ}
    (F : (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) → ℝ≥0∞)
    (hF : ∀ U, U 0 = ∅ → F U = 0)
    (A : ℝ≥0∞)
    (hpin : ∀ g, (∑ U, if g ∈ U 0 then F U else 0) ≤
      ENNReal.ofReal (ℓ/N)^2 * A) :
    (∑ U, F U) / ENNReal.ofReal ℓ ^ 2 ≤
      Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) * A := by
  classical
  let G := Fin (2*taylorJetDim N)
  have hsum : (∑ U, F U) ≤ ∑ g : G, ∑ U, if g ∈ U 0 then F U else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun U _ => ?_
    by_cases hempty : U 0 = ∅
    · rw [hF U hempty]
      exact bot_le
    · obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      simpa only [hg, if_true] using
        (Finset.single_le_sum (f := fun i : G => if i ∈ U 0 then F U else 0)
          (fun _ _ => bot_le) (Finset.mem_univ g))
  have hpinSum := Finset.sum_le_sum (fun g (_ : g ∈ (Finset.univ : Finset G)) => hpin g)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hpinSum
  have harea : (Fintype.card G : ℝ≥0∞) * ENNReal.ofReal (ℓ/N)^2 =
      ENNReal.ofReal ℓ ^ 2 * Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) := by
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [G, taylorJetGenerator_card, Nat.cast_mul, Nat.cast_pow, ← ENNReal.ofReal_pow (by positivity : 0 ≤ ℓ / N),
      ← ENNReal.ofReal_pow hℓ.le]
    have he : (N : ℝ≥0∞)^2 * ENNReal.ofReal ((ℓ/N)^2) = ENNReal.ofReal (ℓ^2) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg N),
        ← ENNReal.ofReal_mul (sq_nonneg (N : ℝ))]
      congr 1
      field_simp
    rw [mul_right_comm, he]
  calc
    _ ≤ (Fintype.card G * (ENNReal.ofReal (ℓ/N)^2 * A)) / ENNReal.ofReal ℓ ^ 2 :=
      mul_le_mul' (hsum.trans hpinSum) le_rfl
    _ = _ := by
      rw [← mul_assoc, harea, div_eq_mul_inv]
      calc
        _ = ((ENNReal.ofReal ℓ ^ 2)⁻¹ * ENNReal.ofReal ℓ ^ 2) *
            (Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) * A) := by ac_rfl
        _ = _ := by
          rw [← ENNReal.ofReal_pow hℓ.le,
            ENNReal.inv_mul_cancel (by simp [ENNReal.ofReal_eq_zero, hℓ.ne'])
              ENNReal.ofReal_ne_top, one_mul]

/-- Perturbative factorials and cell masses cancel together. The
remaining geometric sum preserves any volume-independent factor in
the rooted bound, including the inverse-square finite-size factor. -/
theorem taylorTupleMass_series_le_of_pinned
    {N : ℕ} (hN : 0 < N) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (F : (r : ℕ) → (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) → ℝ≥0∞)
    (hF : ∀ r U, U 0 = ∅ → F r U = 0)
    (A x : ℝ≥0∞)
    (hpin : ∀ r g, (∑ U, if g ∈ U 0 then F r U else 0) ≤
      ENNReal.ofReal (ℓ/N)^2 * (((r+1).factorial : ℝ≥0∞) * (A * x^r))) :
    (∑' r, ((r+1).factorial : ℝ≥0∞)⁻¹ * ((∑ U, F r U) / ENNReal.ofReal ℓ ^ 2)) ≤
      (Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) * A) * (1 - x)⁻¹ := by
  classical
  calc
    _ ≤ ∑' r, (Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) * A) * x^r := by
      refine ENNReal.tsum_le_tsum fun r => ?_
      refine (mul_le_mul' le_rfl
        (taylorTupleMass_div_volume_le_of_pinned hN hℓ (F r) (hF r) _ (hpin r))).trans_eq ?_
      calc
        _ = (((r+1).factorial : ℝ≥0∞)⁻¹ * ((r+1).factorial : ℝ≥0∞)) *
            ((Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) * A) * x^r) := by ac_rfl
        _ = _ := by
          rw [ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

open Classical in
/-- Summing the absolute comparison over rooted supports and all
perturbative orders preserves the inverse-square period factor. -/
theorem taylorTupleLiftDefect_series_le_of_activity
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {cap : ℝ} (hcap : 0 < cap)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ b K D : ℝ, 0 < b ∧ b ≤ cap ∧ 0 < K ∧ 0 < D ∧
      ∀ {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (k : ℕ) {z : ℂ},
        ‖z‖ ≤ 1/2 → 1 ≤ L / (2 : ℝ)^k → (L / (2 : ℝ)^k) / N ≤ H →
        ∀ (w : Finset (Fin (2*taylorJetDim N)) → ℝ≥0∞)
        (p : Algebra (taylorJetDim N) →ₗ[ℂ] ℂ) {B a η δ : ℝ},
        0 ≤ B → 0 < a → 0 < η → 0 ≤ δ →
        let ℓ := L / (2 : ℝ)^k
        let X := fun g : Fin (2*taylorJetDim N) =>
          (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position
        let mass S := w S *
          ENNReal.ofReal ((2 * max 1 ((taylorLiftGramBound P c0)^2))^S.card *
            Real.exp (2*b * Real.sqrt (Metric.diam
              (↑(S.image (taylorTorusPoint ℓ ∘ X)) : Set (AddCircle ℓ × AddCircle ℓ)))))
        (∀ g, (∑' S : {S : Finset (Fin (2*taylorJetDim N)) // g ∈ S},
          (mass S.1 * ENNReal.ofReal (Real.exp (η * S.1.card))) *
            rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ ENNReal.ofReal (δ*(ℓ/N)^2)) →
        (∀ (r : ℕ) (U : Fin (r+1) → Finset (Fin (2*taylorJetDim N)))
          (E : BalancedWickChoice (genBlack ∘ tupleGen U)),
          let role := firstTreeChoiceRole (genBlack ∘ tupleGen U) E.val
          let e := fun o => (Pi.single (tupleGen U o) 1 : GeneratorSpace (taylorJetDim N))
          ‖p (ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external)
            (e ∘ firstTreeRoleExternalSlot role E.property))‖ ≤ B) →
        ∀ (anchor : (r : ℕ) → (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) → Fin (r+1) → ℝ × ℝ),
        let F := fun r U =>
          if ∀ i, (U i).Nonempty ∧ Even (U i).card ∧ anchor r U i ∈ (U i).image X then
            (∏ i, w (U i)) * ENNReal.ofReal ‖p (P.taylorTupleLiftDefect c0 L N k z U (anchor r U))‖
          else 0
        (∑' r, ((r+1).factorial : ℝ≥0∞)⁻¹ * ((∑ U, F r U) / ENNReal.ofReal ℓ ^ 2)) ≤
          Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) *
            (ENNReal.ofReal (1 + η⁻¹ + 2/η^2) * (ENNReal.ofReal (B*K) / ENNReal.ofReal ℓ ^ 2) *
              ENNReal.ofReal δ) *
            (1 - 4 * (ENNReal.ofReal (D*δ) / ENNReal.ofReal a))⁻¹ := by
  obtain ⟨b,K,D,hb,hbc,hK,hD,hroot⟩ := P.rootedTaylorTupleLiftDefect_gridOrder_le_of_activity
    c0 hc hcap hH
  refine ⟨b,K,D,hb,hbc,hK,hD,?_⟩
  classical
  intro L hL N hN k z hz hℓ hm w p B a η δ hB ha hη hδ ℓ X mass hmass hp anchor F
  have hℓpos : 0 < ℓ := zero_lt_one.trans_le hℓ
  let A := ENNReal.ofReal (1 + η⁻¹ + 2/η^2) *
    (ENNReal.ofReal (B*K) / ENNReal.ofReal ℓ ^ 2) * ENNReal.ofReal δ
  let x := (4 : ℝ≥0∞) * (ENNReal.ofReal (D*δ) / ENNReal.ofReal a)
  refine taylorTupleMass_series_le_of_pinned hN hℓpos F (fun r U he => ?_) A x (fun r g => ?_)
  ·
    have hn : ¬ ∀ i, (U i).Nonempty ∧ Even (U i).card ∧ anchor r U i ∈ (U i).image X := by
      intro h
      exact (Finset.nonempty_iff_ne_empty.mp (h 0).1) he
    exact ite_eq_right hn
  · refine (hroot hL hN k hz hℓ hm w p hB ha hη hδ hmass (hp r) (anchor r) g).trans ?_
    rw [ENNReal.ofReal_mul hδ, ENNReal.ofReal_pow (by positivity : 0 ≤ (L / (2 : ℝ)^k) / N)]
    have hfactorial : (r.factorial : ℝ≥0∞) ≤ ((r+1).factorial : ℝ≥0∞) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ r)
    change _ ≤ ENNReal.ofReal (ℓ/N)^2 * (((r+1).factorial : ℝ≥0∞) * (A * x^r))
    calc
      _ ≤ (ENNReal.ofReal (1 + η⁻¹ + 2/η^2) *
          (ENNReal.ofReal (B*K) / ENNReal.ofReal ℓ ^ 2)) *
          (((r+1).factorial : ℝ≥0∞) * ((ENNReal.ofReal δ * ENNReal.ofReal (ℓ/N)^2) * x^r)) :=
        mul_le_mul' le_rfl (mul_le_mul' hfactorial le_rfl)
      _ = ENNReal.ofReal (ℓ/N)^2 * (((r+1).factorial : ℝ≥0∞) * (A * x^r)) := by
        dsimp only [A]
        ac_rfl

end TiltedIsing.Impl.Reference.GMT20Parameters
