-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDefectVolume
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAllRoleDefect
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDiameterTree
import Mathlib.Tactic

/-! # Spatial reserve of the positive finite-size comparison

A readout moment of the retained word can be bounded by the diameter
of the union of incoming supports. The selected tree pays this weight
using a smaller positive decay exponent and one diameter factor per
incoming support.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- Adding a diameter weight to the selected support products still
leaves the same type of finite-size envelope. The shell and volume
scaling factors of the line kernel are unaffected. -/
theorem taylorDefect_supportProducts_mul_diameter_le
    {G : Type*} [DecidableEq G] {r : ℕ}
    (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
    (U : Fin (r+1) → Finset G) (x : G → ℝ × ℝ)
    {C β κ ℓ : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) :
    let pos := taylorTorusPoint ℓ ∘ x
    let ω (S : Finset G) := ENNReal.ofReal (Real.exp (κ * Real.sqrt
      (Metric.diam (↑(S.image pos) : Set (AddCircle ℓ × AddCircle ℓ)))))
    let line b i j := 2 * ENNReal.ofReal (taylorDefectLine C b ℓ (x i) (x j))
    ω (Finset.univ.biUnion U) *
      (∏ j : Fin r, firstTreeSupportEdge (line β)
        (U (firstTreeLabelledParent T j)) (U j.succ)) ≤
      (∏ i, ω (U i)) * ∏ j : Fin r, firstTreeSupportEdge (line (β-κ))
        (U (firstTreeLabelledParent T j)) (U j.succ) := by
  classical
  intro pos ω line
  let w i j := ENNReal.ofReal (Real.exp (κ * Real.sqrt (dist (pos i) (pos j))))
  have hline (i j : G) : line β i j * w i j = line (β-κ) i j := by
    dsimp only [line,w,pos,Function.comp_apply,taylorDefectLine]
    rw [mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_nonneg _)),
      mul_assoc, ← Real.exp_add]
    congr 3
    ring
  have he : (fun i j => line β i j * w i j) = line (β-κ) := funext fun i => funext fun j => hline i j
  rw [← he]
  apply treeTerm_mul_le_of_glue T U (line β) w
  intro a b ha hb
  have h := labelledTree_diameterWeight_le κ 1 hκ zero_le_one T
    (fun i => (U i).image pos) (pos ∘ a) (pos ∘ b)
    (fun i => Finset.mem_image_of_mem pos (ha i))
    (fun i => Finset.mem_image_of_mem pos (hb i))
  simp only [one_mul, Function.comp_apply] at h
  dsimp only [ω, w]
  rw [Finset.biUnion_image, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

open Classical in
/-- A signed tuple comparison with a diameter-weighted test on the
retained words. The extra diameter exponent is split along the
selected tree before summing the lines. -/
theorem norm_taylorTupleDefect_readout_le_of_diameterBounds
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {cap : ℝ} (hcap : 0 < cap) :
    ∃ C b K : ℝ, 0 < C ∧ 0 < b ∧ b ≤ cap ∧ 0 < K ∧
      ∀ {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (k : ℕ) {z : ℂ},
        ‖z‖ ≤ 1/2 → 1 ≤ L / (2 : ℝ)^k → ∀ {r : ℕ}
        (U : Fin (r+1) → Finset (Fin (2*taylorJetDim N))) (heven : ∀ i, Even (U i).card)
        (anchor : Fin (r+1) → ℝ × ℝ),
      let X := fun g : Fin (2*taylorJetDim N) =>
        (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position
      (∀ i, anchor i ∈ (U i).image X) →
      ∀ (p : Algebra (taylorJetDim N) →ₗ[ℂ] ℂ) (B : ℝ), 0 ≤ B →
      let ℓ := L / (2 : ℝ)^k
      let diameter (S : Finset (Fin (2*taylorJetDim N))) :=
        Real.sqrt (Metric.diam (↑(S.image (taylorTorusPoint ℓ ∘ X)) : Set (AddCircle ℓ × AddCircle ℓ)))
      let n := ∑ i, (U i).card
      let a := tupleFamily U
      let colour := genBlack ∘ tupleGen U
      let e := fun o => (Pi.single (tupleGen U o) 1 : GeneratorSpace (taylorJetDim N))
      (∀ E : BalancedWickChoice colour,
        let role := firstTreeChoiceRole colour E.val
        ‖p (ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external)
          (e ∘ firstTreeRoleExternalSlot role E.property))‖ ≤
            B * Real.exp ((b/2) * diameter (Finset.univ.biUnion U))) →
      let F := fun E => taylorTupleLiftIntegrand P c0 L N k z U E anchor
      let D := gaussianCovarianceJointCumulant (P.normalizedTaylorJetCov c0 L N k z)
        (fun i => diagSub _ (monomialBasis _ (U i))) -
          ∑ E : BalancedWickChoice colour, balancedWickSum a E e (F E)
      let A := (2 * max 1 ((taylorLiftGramBound P c0)^2))^n *
        (((r : ℝ) + (n : ℝ)^2 + 1) * (K / ℓ^2) *
          ∏ i, Real.exp ((2*b + b/2) * diameter (U i)))
      let env x y := ENNReal.ofReal (taylorDefectLine C (b/2) ℓ (X x) (X y))
      ENNReal.ofReal ‖p D‖ ≤ ENNReal.ofReal (B * A) *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*env x y)
            (U (firstTreeLabelledParent T j)) (U j.succ) := by
  obtain ⟨C,b,K,hC,hb,hbc,hK,hbound⟩ := P.norm_taylorTupleDefect_readout_le_of_wordBounds
    c0 hc hcap
  refine ⟨C,b,K,hC,hb,hbc,hK,?_⟩
  classical
  intro L hL N hN k z hz hℓ r U heven anchor X ha p B hB ℓ diameter n a colour e hp F D A env
  let R (S : Finset (Fin (2*taylorJetDim N))) := Real.exp ((b/2) * diameter S)
  let H := (2 * max 1 ((taylorLiftGramBound P c0)^2))^n
  let J := ((r : ℝ) + (n : ℝ)^2 + 1) * (K / ℓ^2)
  let B₀ := ∏ i, Real.exp (2*b * diameter (U i))
  let L₀ β i j := 2 * ENNReal.ofReal (taylorDefectLine C β ℓ (X i) (X j))
  have hH : 0 ≤ H :=
    pow_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _))) _
  have hJ : 0 ≤ J :=
    mul_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) zero_le_one)
      (div_nonneg hK.le (sq_nonneg _))
  have hB₀ : 0 ≤ B₀ := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hBA : ENNReal.ofReal (B * A) =
      ENNReal.ofReal (B * (H * (J * B₀))) * (∏ i, ENNReal.ofReal (R (U i))) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg hB (mul_nonneg hH (mul_nonneg hJ hB₀)))]
    apply congrArg ENNReal.ofReal
    have hprod : B₀ * (∏ i, R (U i)) = ∏ i, Real.exp ((2*b + b/2) * diameter (U i)) := by
      rw [show B₀ = ∏ i, Real.exp (2*b * diameter (U i)) from rfl, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [show R (U i) = Real.exp ((b/2) * diameter (U i)) from rfl, ← Real.exp_add]
      congr 1
      ring
    change B * (H * (J * ∏ i, Real.exp ((2*b + b/2) * diameter (U i)))) =
      (B * (H * (J * B₀))) * ∏ i, R (U i)
    rw [← hprod]
    ring
  have hh := hbound hL hN k hz hℓ U heven anchor ha p (B * R (Finset.univ.biUnion U))
    (mul_nonneg hB (Real.exp_nonneg _)) hp
  change ENNReal.ofReal ‖p D‖ ≤
    ENNReal.ofReal ((B * R (Finset.univ.biUnion U)) * (H * (J * B₀))) *
      ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (L₀ b)
          (U (firstTreeLabelledParent T j)) (U j.succ) at hh
  have hsplit : ENNReal.ofReal ((B * R (Finset.univ.biUnion U)) * (H * (J * B₀))) =
      ENNReal.ofReal (B * (H * (J * B₀))) * ENNReal.ofReal (R (Finset.univ.biUnion U)) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hB (mul_nonneg hH (mul_nonneg hJ hB₀)))]
    congr 1
    ac_rfl
  refine hh.trans ?_
  rw [hsplit, hBA]
  simp only [mul_assoc]
  apply mul_le_mul' le_rfl
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  have h := taylorDefect_supportProducts_mul_diameter_le T U X
    (β := b) (ℓ := ℓ) hC.le (half_pos hb).le
  simpa only [R, diameter, L₀, env, show b - b/2 = b/2 by ring] using h

open Classical in
/-- The diameter-weighted finite-size comparison summed over its
supports and perturbative orders preserves the inverse-square period factor. -/
theorem taylorTupleLiftDefect_diameterSeries_le_of_activity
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
        let diameter (S : Finset (Fin (2*taylorJetDim N))) :=
          Real.sqrt (Metric.diam (↑(S.image (taylorTorusPoint ℓ ∘ X)) : Set (AddCircle ℓ × AddCircle ℓ)))
        let mass S := w S *
          ENNReal.ofReal ((2 * max 1 ((taylorLiftGramBound P c0)^2))^S.card *
            Real.exp ((2*b + b/2) * diameter S))
        (∀ g, (∑' S : {S : Finset (Fin (2*taylorJetDim N)) // g ∈ S},
          (mass S.1 * ENNReal.ofReal (Real.exp (η * S.1.card))) *
            rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ ENNReal.ofReal (δ*(ℓ/N)^2)) →
        (∀ (r : ℕ) (U : Fin (r+1) → Finset (Fin (2*taylorJetDim N)))
          (E : BalancedWickChoice (genBlack ∘ tupleGen U)),
          let role := firstTreeChoiceRole (genBlack ∘ tupleGen U) E.val
          let e := fun o => (Pi.single (tupleGen U o) 1 : GeneratorSpace (taylorJetDim N))
          ‖p (ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external)
            (e ∘ firstTreeRoleExternalSlot role E.property))‖ ≤
            B * Real.exp ((b/2) * diameter (Finset.univ.biUnion U))) →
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
  obtain ⟨C,b,K,hC,hb,hbc,hK,hbound⟩ := P.norm_taylorTupleDefect_readout_le_of_diameterBounds
    c0 hc hcap
  obtain ⟨D,hD,hsum⟩ := rootedTaylorDefect_gridOrder_le_of_supportEnvelope hC (half_pos hb) hH
  refine ⟨b,K,D,hb,hbc,hK,hD,?_⟩
  classical
  intro L hL N hN k z hz hℓ hm w p B a η δ hB ha hη hδ ℓ X diameter mass hmass hp anchor F
  have hℓpos : 0 < ℓ := zero_lt_one.trans_le hℓ
  let A := ENNReal.ofReal (1 + η⁻¹ + 2/η^2) *
    (ENNReal.ofReal (B*K) / ENNReal.ofReal ℓ ^ 2) * ENNReal.ofReal δ
  let x := (4 : ℝ≥0∞) * (ENNReal.ofReal (D*δ) / ENNReal.ofReal a)
  refine taylorTupleMass_series_le_of_pinned hN hℓpos F (fun r U he => ?_) A x (fun r g => ?_)
  · have hn : ¬ ∀ i, (U i).Nonempty ∧ Even (U i).card ∧ anchor r U i ∈ (U i).image X := by
      intro h
      exact (Finset.nonempty_iff_ne_empty.mp (h 0).1) he
    exact ite_eq_right hn
  · have hsum := hsum hL hN k hm mass ha hη hδ hmass g (ENNReal.ofReal (B*K)) (F r)
      (fun U => ∑ i, (U i).card)
    have hsize (U : Fin (r+1) → Finset (Fin (2*taylorJetDim N))) (_hg : g ∈ U 0) (hF : F r U ≠ 0) :
        r ≤ ∑ i, (U i).card ∧ (∑ i, (U i).card) ≤ ∑ i, (U i).card := by
      unfold F at hF
      split_ifs at hF with hU
      · refine ⟨le_of_not_gt fun h => hF ?_, le_rfl⟩
        rw [P.taylorTupleLiftDefect_eq_zero_of_arity c0 L N k z U
          (fun i => (hU i).2.1) (anchor r U) h]
        simp
      · exact (hF rfl).elim
    refine (hsum hsize (fun U _ => ?_)).trans ?_
    · unfold F
      split_ifs with hU
      · have hh := hbound hL hN k hz hℓ U (fun i => (hU i).2.1) (anchor r U)
          (fun i => (hU i).2.2) p B hB (hp r U)
        refine (mul_le_mul' le_rfl hh).trans_eq ?_
        have hbase : 0 ≤ 2 * max 1 ((taylorLiftGramBound P c0)^2) := by positivity
        have hs : 0 ≤ (r : ℝ) + ((∑ i, (U i).card : ℕ) : ℝ)^2 + 1 := by positivity
        simp only [mass, Finset.prod_mul_distrib]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => mul_nonneg (pow_nonneg hbase _) (Real.exp_nonneg _)),
          Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_mul (pow_nonneg hbase _),
          ENNReal.ofReal_mul (mul_nonneg hs (div_nonneg hK.le (sq_nonneg ℓ))),
          ENNReal.ofReal_mul hs, ENNReal.ofReal_div_of_pos (sq_pos_of_pos hℓpos),
          ENNReal.ofReal_pow hℓpos.le, ENNReal.ofReal_mul hB]
        simp only [ℓ, X, diameter, div_eq_mul_inv]
        rw [ENNReal.ofReal_mul (pow_nonneg hbase (∑ i, (U i).card))]
        ac_rfl
      · exact bot_le
    · rw [ENNReal.ofReal_mul hδ, ENNReal.ofReal_pow (by positivity : 0 ≤ (L / (2 : ℝ)^k) / N)]
      have hfactorial : (r.factorial : ℝ≥0∞) ≤ ((r+1).factorial : ℝ≥0∞) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ r)
      calc
        _ ≤ (ENNReal.ofReal (1 + η⁻¹ + 2/η^2) *
            (ENNReal.ofReal (B*K) / ENNReal.ofReal ℓ ^ 2)) *
            (((r+1).factorial : ℝ≥0∞) * ((ENNReal.ofReal δ * ENNReal.ofReal (ℓ/N)^2) * x^r)) :=
          mul_le_mul' le_rfl (mul_le_mul' hfactorial le_rfl)
        _ = ENNReal.ofReal (ℓ/N)^2 * (((r+1).factorial : ℝ≥0∞) * (A * x^r)) := by
          dsimp only [A]
          ac_rfl

end TiltedIsing.Impl.Reference.GMT20Parameters
