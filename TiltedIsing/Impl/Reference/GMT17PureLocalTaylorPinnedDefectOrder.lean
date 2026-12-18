-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPinnedDefectRooting
import Mathlib.Tactic

/-! # Rooted ordered shell defect with a pinned output

The root cell survives the positive sum. Each other vertex pays
its grid cell through a tree line, while the inverse-square
finite-period prefactor stays intact.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

private theorem factorial_div_pinnedMajorant (r : ℕ) (a b : ℝ≥0∞) :
    (a * ((r.factorial : ℝ≥0∞) * b)) / (r.factorial : ℝ≥0∞) = a*b := by
  have hf : (r.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero r)
  rw [div_eq_mul_inv]
  calc
    _ = a*b * ((r.factorial : ℝ≥0∞) * (r.factorial : ℝ≥0∞)⁻¹) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel hf (ENNReal.natCast_ne_top _), mul_one]

open Classical in
/-- At every order the pinned shell defect has a uniform geometric
majorant with the root cell area and an inverse-square period factor.
A sufficiently large incoming valence reserve pays the output sum. -/
theorem taylorTupleLiftDefect_pinnedOrder_le_of_activity
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {cap H : ℝ} (hcap : 0 < cap) (hH : 0 ≤ H) :
    ∃ b K D : ℝ, 0 < b ∧ b ≤ cap ∧ 0 < K ∧ 0 < D ∧
      ∀ {L : ℝ} (_hL : 0 < L) {N : ℕ} (_hN : 0 < N) (k : ℕ) {z : ℂ},
        ‖z‖ ≤ 1/2 → 1 ≤ L / (2 : ℝ)^k → (L / (2 : ℝ)^k) / N ≤ H →
        ∀ (w : Finset (Fin (2*taylorJetDim N)) → ℝ≥0∞) {ρ a η δ : ℝ},
        1 ≤ ρ → 0 < a → 0 < η → 0 ≤ δ →
        let ℓ := L / (2 : ℝ)^k
        let X := fun g : Fin (2*taylorJetDim N) =>
          (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position
        let diameter (S : Finset (Fin (2*taylorJetDim N))) :=
          Real.sqrt (Metric.diam (↑(S.image (taylorTorusPoint ℓ ∘ X)) : Set (AddCircle ℓ × AddCircle ℓ)))
        let mass S := w S * ENNReal.ofReal
          ((2*ρ * (2 * max 1 ((taylorLiftGramBound P c0)^2)))^S.card *
            Real.exp ((2*b + b/2) * diameter S))
        (∀ g, (∑' S : {S : Finset (Fin (2*taylorJetDim N)) // g ∈ S},
          (mass S.1 * ENNReal.ofReal (Real.exp (η * S.1.card))) *
            rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ ENNReal.ofReal (δ*(ℓ/N)^2)) →
        ∀ (r : ℕ) (g : Fin (2*taylorJetDim N))
          (anchor : (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) → Fin (r+1) → ℝ × ℝ),
        let F := fun U =>
          if ∀ i, (U i).Nonempty ∧ Even (U i).card ∧ anchor U i ∈ (U i).image X then
            (∏ i, w (U i)) * ∑ S : Finset (Fin (2*taylorJetDim N)), if g ∈ S then
              ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).coord S
                (P.taylorTupleLiftDefect c0 L N k z U (anchor U))‖ *
                Real.exp ((b/2) * diameter S)) * ENNReal.ofReal (ρ^S.card)
            else 0
          else 0
        (∑ U, F U) / ((r+1).factorial : ℝ≥0∞) ≤
          (ENNReal.ofReal (1 + η⁻¹ + 2/η^2) * (ENNReal.ofReal K / ENNReal.ofReal ℓ ^ 2)) *
          (ENNReal.ofReal (δ*(ℓ/N)^2) * (4 * (ENNReal.ofReal (D*δ) / ENNReal.ofReal a))^r) := by
  obtain ⟨C,b,K,hC,hb,hbc,hK,hpin⟩ := P.taylorTupleLiftDefect_pinned_le_of_valence c0 hc hcap
  obtain ⟨D,hD,hroot⟩ := rootedTaylorDefect_gridOrder_le_of_supportEnvelope hC (half_pos hb) hH
  refine ⟨b,K,D,hb,hbc,hK,hD,?_⟩
  intro L hL N hN k z hz hℓ hm w ρ a η δ hρ ha hη hδ ℓ X diameter mass hmass r g anchor F
  let G := Fin (2*taylorJetDim N)
  let line (x y : G) := 2 * ENNReal.ofReal (taylorDefectLine C (b/2) ℓ (X x) (X y))
  have hline (x y : G) : line x y = line y x := by
    simp only [line, taylorDefectLine_comm C (b/2) ℓ (X x) (X y)]
  let scale (n : ℕ) :=
    if r ≤ n then ENNReal.ofReal ((r : ℝ) + (n : ℝ)^2 + 1) *
      (ENNReal.ofReal K / ENNReal.ofReal ℓ ^ 2) else 0
  let A (U : Fin (r+1) → Finset G) := scale (∑ i, (U i).card) *
    firstTreePatternTupleWeight id mass line U
  have hℓp : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hfactor (U : Fin (r+1) → Finset G) :
      firstTreePatternTupleWeight id mass line U = (∏ i, mass (U i)) *
        (∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge line (U (firstTreeLabelledParent T j)) (U j.succ)) := by
    simp only [firstTreePatternTupleWeight, firstTreePatternUnrootedTerm, id_eq, Finset.mul_sum]
  have hF U : F U ≤ if g ∈ Finset.univ.biUnion U then A U else 0 := by
    unfold F
    split_ifs with hU hg
    · let n := ∑ i, (U i).card
      by_cases hn : r ≤ n
      · have hh := hpin hL hN k hz hℓ U (fun i => (hU i).2.1) (anchor U)
          (fun i => (hU i).2.2) hρ g
        dsimp only at hh
        rw [ite_eq_left hg] at hh
        refine (mul_le_mul' le_rfl hh).trans_eq ?_
        let Γ := 2 * max 1 ((taylorLiftGramBound P c0)^2)
        have hΓ : 0 ≤ Γ := by dsimp [Γ]; positivity
        have hρ' : 0 ≤ 2*ρ := by positivity
        have hs : 0 ≤ (r : ℝ) + (n : ℝ)^2 + 1 := by positivity
        have hm' (i : Fin (r+1)) : mass (U i) = w (U i) *
            (ENNReal.ofReal (2*ρ)^(U i).card * (ENNReal.ofReal Γ^(U i).card *
              ENNReal.ofReal (Real.exp ((2*b+b/2)*diameter (U i))))) := by
          change w (U i) * ENNReal.ofReal ((2*ρ*Γ)^(U i).card *
            Real.exp ((2*b+b/2)*diameter (U i))) = _
          rw [ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hρ' hΓ) _),
            ENNReal.ofReal_pow (mul_nonneg hρ' hΓ), ENNReal.ofReal_mul hρ', mul_pow,
            mul_assoc (ENNReal.ofReal (2*ρ)^_)]
        have hM : (∏ i, mass (U i)) = (∏ i, w (U i)) *
            (ENNReal.ofReal (2*ρ)^n * (ENNReal.ofReal Γ^n *
              ∏ i, ENNReal.ofReal (Real.exp ((2*b+b/2)*diameter (U i))))) := by
          simp only [hm', Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, n]
        change (∏ i, w (U i)) * (ENNReal.ofReal (2*ρ)^n *
          (ENNReal.ofReal (Γ^n * (((r : ℝ) + (n : ℝ)^2 + 1) * (K / ℓ^2) *
            ∏ i, Real.exp ((2*b+b/2)*diameter (U i)))) *
              ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
                ∏ j : Fin r, firstTreeSupportEdge line (U (firstTreeLabelledParent T j))
                  (U j.succ))) = A U
        have hn' : r ≤ ∑ i, (U i).card := hn
        simp only [A,scale,ite_eq_left hn',hfactor,hM,
          ENNReal.ofReal_mul (pow_nonneg hΓ _),
          ENNReal.ofReal_mul (mul_nonneg hs (div_nonneg hK.le (sq_nonneg ℓ))),
          ENNReal.ofReal_mul hs, ENNReal.ofReal_div_of_pos (sq_pos_of_pos hℓp),
          ENNReal.ofReal_pow hℓp.le, ENNReal.ofReal_pow hΓ,
          ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
        ac_rfl
      · rw [P.taylorTupleLiftDefect_eq_zero_of_arity c0 L N k z U (fun i => (hU i).2.1)
            (anchor U) (lt_of_not_ge hn)]
        simp
    · have hh := hpin hL hN k hz hℓ U (fun i => (hU i).2.1) (anchor U)
        (fun i => (hU i).2.2) hρ g
      dsimp only at hh
      rw [ite_eq_right hg] at hh
      exact (mul_le_mul' le_rfl hh).trans_eq (mul_zero _)
    · exact zero_le
    · exact le_rfl
  refine (sum_pinnedTaylorDefects_div_factorial_le_of_envelope
    (X := Fin (2*taylorJetDim N)) line hline mass scale g F hF).trans ?_
  have hroot' := hroot hL hN k hm mass ha hη hδ hmass g (ENNReal.ofReal K) A
    (fun U => ∑ i, (U i).card)
  refine (ENNReal.div_le_div_right (hroot' (fun U _ hA => ?_) (fun U _ => ?_)) _).trans_eq ?_
  · by_cases hn : r ≤ ∑ i, (U i).card
    · exact ⟨hn, le_rfl⟩
    · exact (hA (by simp [A,scale,hn])).elim
  · change A U ≤ ENNReal.ofReal ((r : ℝ) + ((∑ i, (U i).card : ℕ) : ℝ)^2 + 1) *
      (ENNReal.ofReal K / ENNReal.ofReal ℓ^2) * (∏ i, mass (U i)) *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge line (U (firstTreeLabelledParent T j)) (U j.succ)
    simp only [A, scale, hfactor, mul_assoc]
    split_ifs
    · rw [mul_assoc]
    · simp only [zero_mul]
      exact bot_le
  · exact factorial_div_pinnedMajorant r
      (ENNReal.ofReal (1 + η⁻¹ + 2/η^2) * (ENNReal.ofReal K / ENNReal.ofReal ℓ ^ 2))
      (ENNReal.ofReal (δ*(ℓ/N)^2) * (4 * (ENNReal.ofReal (D*δ) / ENNReal.ofReal a))^r)

end TiltedIsing.Impl.Reference.GMT20Parameters
