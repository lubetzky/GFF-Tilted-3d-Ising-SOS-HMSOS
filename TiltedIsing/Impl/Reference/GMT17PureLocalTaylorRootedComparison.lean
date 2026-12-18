-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAllRoleDefect
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActualDefectRoot
import Mathlib.Tactic

/-! # Rooted summation of the actual grouped Taylor comparison

On every incoming support tuple, sum the signed readout defect over
all compatible histories and balanced role choices before using the
positive rooted envelope. The grid area cancels in the line factors.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- The signed tuple defect in the normalized Taylor site algebra. -/
@[expose] noncomputable def taylorTupleLiftDefect (P : GMT20Parameters)
    (c0 L : ℝ) (N k : ℕ) (z : ℂ) {r : ℕ}
    (U : Fin (r+1) → Finset (Fin (2*taylorJetDim N))) (anchor : Fin (r+1) → ℝ × ℝ) :
    Algebra (taylorJetDim N) :=
  let colour := genBlack ∘ tupleGen U
  let e := fun o => (Pi.single (tupleGen U o) 1 : GeneratorSpace (taylorJetDim N))
  gaussianCovarianceJointCumulant (P.normalizedTaylorJetCov c0 L N k z)
      (fun i => diagSub _ (monomialBasis _ (U i))) -
    ∑ E : BalancedWickChoice colour, balancedWickSum (tupleFamily U) E e
      (P.taylorTupleLiftIntegrand c0 L N k z U E anchor)

/-- If the input has fewer occurrences than tree lines, the signed
comparison vanishes because a compatible history is impossible. -/
theorem taylorTupleLiftDefect_eq_zero_of_arity
    (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ) (z : ℂ) {r : ℕ}
    (U : Fin (r+1) → Finset (Fin (2*taylorJetDim N))) (heven : ∀ i, Even (U i).card)
    (anchor : Fin (r+1) → ℝ × ℝ) (hsize : (∑ i, (U i).card) < r) :
    P.taylorTupleLiftDefect c0 L N k z U anchor = 0 := by
  unfold taylorTupleLiftDefect
  rw [P.gaussianCovarianceJointCumulant_taylorTuple_sub_eq_liftDefect c0 L N k z U heven anchor]
  refine Finset.sum_eq_zero fun E _ => ?_
  let role := firstTreeChoiceRole (genBlack ∘ tupleGen U) E.val
  let q := firstTreeRoleCount role .fastBlack
  have hq : q ≤ ∑ i, (U i).card := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      (firstTreeRoleBlackSlot role E.property) (firstTreeRoleBlackSlot_injective role E.property)
  unfold balancedWickSum
  dsimp only
  have hx (T : Finset (ForestPair (Fin (r+1)))) (hT : T ∈ wickSpanningTrees)
      (h : ContractionHistory q T.toList.length) : False := by
    have hlen := contractionHistory_le h
    rw [wickSpanningTrees_toList_length T hT] at hlen
    omega
  have hzero : ∀ T ∈ (wickSpanningTrees (V := Fin (r+1))), IsEmpty (ContractionHistory q T.toList.length) :=
    fun T hT => ⟨hx T hT⟩
  apply smul_eq_zero_of_left
  refine Finset.sum_eq_zero fun T hT => ?_
  letI := hzero T hT
  exact Finset.sum_eq_zero fun h _ => isEmptyElim h

open Classical in
/-- The full rooted comparison has the inverse-square period factor
and one geometric factor per tree line. The spatial and valence cost
of the balanced role sum is included in the input budget. -/
theorem rootedTaylorTupleLiftDefect_gridOrder_le_of_activity
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {cap : ℝ} (hcap : 0 < cap)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ b K D : ℝ, 0 < b ∧ b ≤ cap ∧ 0 < K ∧ 0 < D ∧
      ∀ {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (k : ℕ) {z : ℂ},
        ‖z‖ ≤ 1/2 → 1 ≤ L / (2 : ℝ)^k → (L / (2 : ℝ)^k) / N ≤ H →
        ∀ {r : ℕ} (w : Finset (Fin (2*taylorJetDim N)) → ℝ≥0∞)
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
        (∀ (U : Fin (r+1) → Finset (Fin (2*taylorJetDim N)))
          (E : BalancedWickChoice (genBlack ∘ tupleGen U)),
          let role := firstTreeChoiceRole (genBlack ∘ tupleGen U) E.val
          let e := fun o => (Pi.single (tupleGen U o) 1 : GeneratorSpace (taylorJetDim N))
          ‖p (ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external)
            (e ∘ firstTreeRoleExternalSlot role E.property))‖ ≤ B) →
        ∀ (anchor : (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) → Fin (r+1) → ℝ × ℝ)
          (g : Fin (2*taylorJetDim N)),
        let F := fun U =>
          if ∀ i, (U i).Nonempty ∧ Even (U i).card ∧ anchor U i ∈ (U i).image X then
            (∏ i, w (U i)) * ENNReal.ofReal ‖p (P.taylorTupleLiftDefect c0 L N k z U (anchor U))‖
          else 0
        (∑ U : Fin (r+1) → Finset (Fin (2*taylorJetDim N)), if g ∈ U 0 then F U else 0) ≤
          (ENNReal.ofReal (1 + η⁻¹ + 2/η^2) * (ENNReal.ofReal (B*K) / (ENNReal.ofReal ℓ)^2)) *
          ((r.factorial : ℝ≥0∞) *
            (ENNReal.ofReal (δ * (ℓ/N)^2) * (4 * (ENNReal.ofReal (D*δ) / ENNReal.ofReal a))^r)) := by
  obtain ⟨C,b,K,hC,hb,hcap',hK,hbound⟩ := P.norm_taylorTupleDefect_readout_le_of_wordBounds c0 hc hcap
  obtain ⟨D,hD,hsum⟩ := rootedTaylorDefect_gridOrder_le_of_supportEnvelope hC hb hH
  refine ⟨b,K,D,hb,hcap',hK,hD,?_⟩
  classical
  intro L hL N hN k z hz hℓ hm r w p B a η δ hB ha hη hδ ℓ X mass hw hp anchor g F
  apply hsum hL hN k hm mass ha hη hδ hw g (ENNReal.ofReal (B*K)) F
    (fun U => ∑ i, (U i).card)
  · intro U _ hnz
    unfold F at hnz
    split_ifs at hnz with hU
    · refine ⟨le_of_not_gt fun h => hnz ?_, le_rfl⟩
      rw [P.taylorTupleLiftDefect_eq_zero_of_arity c0 L N k z U (fun i => (hU i).2.1) (anchor U) h]
      simp
    · exact (hnz rfl).elim
  · intro U _
    unfold F
    split_ifs with hU
    · have hh := hbound hL hN k hz hℓ U (fun i => (hU i).2.1) (anchor U)
        (fun i => (hU i).2.2) p B hB (hp U)
      refine (mul_le_mul' le_rfl hh).trans_eq ?_
      have hbase : 0 ≤ 2 * max 1 ((taylorLiftGramBound P c0)^2) :=
        mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _))
      have hℓ' : 0 < ℓ := zero_lt_one.trans_le hℓ
      have hs : 0 ≤ (r : ℝ) + ((∑ i, (U i).card : ℕ) : ℝ)^2 + 1 :=
        add_nonneg (add_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) zero_le_one
      simp only [mass, Finset.prod_mul_distrib]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => mul_nonneg (pow_nonneg hbase _) (Real.exp_nonneg _)),
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_mul (pow_nonneg hbase _),
        ENNReal.ofReal_mul (mul_nonneg hs (div_nonneg hK.le (sq_nonneg ℓ))),
        ENNReal.ofReal_mul hs, ENNReal.ofReal_div_of_pos (sq_pos_of_pos hℓ'),
        ENNReal.ofReal_pow hℓ'.le, ENNReal.ofReal_mul hB]
      have hprod : 0 ≤ ∏ i, Real.exp (2*b * Real.sqrt (Metric.diam
          (↑((U i).image (taylorTorusPoint ℓ ∘ X)) : Set (AddCircle ℓ × AddCircle ℓ)))) :=
        Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
      simp only [ENNReal.ofReal_mul hprod, ENNReal.ofReal_mul (pow_nonneg hbase _), ℓ, X, div_eq_mul_inv]
      ac_rfl
    · exact bot_le

end TiltedIsing.Impl.Reference.GMT20Parameters
