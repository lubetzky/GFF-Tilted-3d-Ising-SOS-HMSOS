-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessSlotSplit
public import TiltedIsing.Impl.Transfer.WitnessMarkedTreeSeries
import TiltedIsing.Impl.RG.TorusFirstTreesActualStencilRows
import Mathlib.Tactic

/-! # The marked-node tree estimate for `Q_{x,s}` from the node rates

The proof of `prop:witness-first-integration` (the proof of Proposition 5.46 [`prop:witness-first-integration`]), with the two node rates as the only
inputs beyond the first-step data:

* the ordinary rooted rate `δ_o` (the `eq:node-envelope` rates of the first step,
  `TorusFirstTreesSpatialChartRates`): `∑_{P ∋ z} a(P) e^{u|S(P)|} ≤ δ_o` at every root `z`;
* the marked rate `δ_m` ("The patch and Gram bounds of
  `eq:node-envelope,thm:torus-first-step`, using the original Kasteleyn operator at the moving cutoff, thus give `Ce^{-pm}` after
  summing marked nodes of size `m`", the proof of Proposition 5.46 [`prop:witness-first-integration`]): `∑_P μ(P) e^{u|S(P)|} ≤ δ_m`, where the marked
  activity `μ` vanishes off the root `x`.

`witnessUnitSpatialKernel_norm_le_of_rates`: for every `λ ∈ (0, ∞)`,
`‖K₁‖_{s,c;x} ≤ λ⁻¹ δ'/(1 - 4Gδ'/u)`, `δ' = δ_o + λ δ_m`, where `K₁` is the exact unit-weight kernel of
`Q_{x,s}` (`witnessFirstIntegrationQ_eq_unitSpatialOutput`) and `‖·‖_{s,c;x}` is `eq:single-insertion-norm`.
With `λ δ_m` of order one this is `O(δ_m)`, i.e. `eq:witness-insertion-smallness` once
`δ_m ≤ C e^{-c₁ max(s,B_β)}`.

Proof: `K_c = W₁` (`witnessSpatialKernel_eq_markedConnectedKernel`, its majorant from
`markedSubsetSeries_le`); `W₁(U) = ∑_{r,p} ∑_j κ_U(p; slot j marked)/(r+1)!`
(`markedTupleWeight_eq_sum_slots`); the per-tuple Gram/patch bound with `marks = {x}`
(`witnessSelectedTuple_le`; a marked slot missing `x` has zero coefficient); the rooted series with one
marked node (`markedSlotSeries_le`, i.e. `lem:rooted-tree` rooted at the marked node). The scalar term
is the `U = ∅` term (the proof of Proposition 5.46 [`prop:witness-first-integration`]); noncontractible supports are not excluded anywhere.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
  TiltedIsing.Impl.RG
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach

noncomputable section

/-- The torus tree length is nonnegative (the proof of the `torusFirstTrees_quotientTreeLength_nonneg`, restated here to avoid a heavy import). -/
theorem quotientTreeLength_nonneg' {X : Type*} (Γ : AddSubgroup (ℤ × ℤ))
    (position : X → (ℤ × ℤ) ⧸ Γ) (S : Finset X) :
    0 ≤ torusFirstTreesQuotientTreeLength Γ position S := by
  apply Real.sInf_nonneg
  rintro r ⟨G, _, rfl⟩
  unfold torusFirstTreesQuotientTreeCost
  apply Finset.sum_nonneg
  intro e _
  induction e using Sym2.inductionOn with
  | hf v w =>
    simp only [Sym2.lift_mk]
    unfold torusFirstTreesQuotientEdgeCost
    exact Real.sqrt_nonneg _

/-- Removing the generator weight: the norm `eq:single-insertion-norm` of `diag(c⁻¹) K` is at most
`∑_U |K(U)| e^{aℓ(U ∪ {x})}` (the scalar term is the `U = ∅` term). -/
theorem singleInsertionNorm_unitScale_le {T : RGTorusShape} {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (a c : ℝ) (ha : 0 ≤ a)
    (hc : 0 < c) (x : QuotientHexVertex (rgPeriodLattice T.basis)) (K : Algebra d) :
    singleInsertionNorm out a c x
        (ExteriorAlgebra.map (gaussianDiagonalScale fun _ : Fin (2 * d) => (c : ℂ)⁻¹) K) ≤
      ∑ U, ‖(monomialBasis d).coord U K‖ * Real.exp (a * torusFirstTreesQuotientTreeLength
        (rgPeriodLattice T.basis) Prod.fst (insert x (U.image out))) := by
  have hcoord (U : Finset (Fin (2 * d))) : ‖(monomialBasis d).coord U (ExteriorAlgebra.map
      (gaussianDiagonalScale fun _ : Fin (2 * d) => (c : ℂ)⁻¹) K)‖ * c ^ U.card =
      ‖(monomialBasis d).coord U K‖ := by
    rw [initialEndpoint_diagonal_coordinate]
    simp only [Finset.prod_const, norm_mul, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hc]
    rw [mul_comm, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc.ne', one_pow, one_mul]
  unfold singleInsertionNorm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin (2 * d))))]
  refine add_le_add ?_ (Finset.sum_le_sum fun U _ => ?_)
  · have h0 := hcoord ∅
    simp only [Finset.card_empty, pow_zero, mul_one] at h0
    rw [h0]
    exact le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg ha (quotientTreeLength_nonneg' _ _ _)))
  · rw [hcoord]

/-- The coordinates of the marked connected kernel. -/
theorem coord_markedConnectedKernel {n d : ℕ} {I : Type*} [Fintype I]
    (C : Matrix (Fin n) (Fin n) ℂ) (w : I → GaussianExternalAlgebra n d) (a b : I → ℂ)
    (U : Finset (Fin (2 * d))) :
    (monomialBasis d).coord U (markedConnectedKernel C w a b) =
      ∑' i : FirstTreeInputTupleIndex I,
        markedTupleWeight (fun v => a (i.2 v)) (fun v => b (i.2 v)) *
          (monomialBasis d).coord U (gaussianCovarianceJointCumulant C (fun v => w (i.2 v))) /
            ((i.1 + 1).factorial : ℂ) := by
  unfold markedConnectedKernel
  rw [coord_sum_smul_monomial]

/-- The one-marked tuple weight times a cumulant coordinate is the sum over the marked slot of the
cumulant coordinates with the marked coefficient on that slot. -/
theorem markedTupleWeight_mul_coord {n d m : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (X : Fin m → GaussianExternalAlgebra n d) (α β : Fin m → ℂ) (U : Finset (Fin (2 * d))) :
    markedTupleWeight α β * (monomialBasis d).coord U (gaussianCovarianceJointCumulant C X) =
      ∑ j, (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (fun v => (if v ∈ ({j} : Finset (Fin m)) then β v else α v) • X v)) := by
  rw [markedTupleWeight_eq_sum_slots, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [firstTreeCovarianceCumulant_smul_inputs, map_smul, smul_eq_mul]

theorem prod_ite_mem_univ {m : ℕ} {M : Type*} [CommMonoid M] (S : Finset (Fin m))
    (f g : Fin m → M) :
    ∏ v, (if v ∈ S then f v else g v) = (∏ v ∈ S, f v) * ∏ v ∈ Sᶜ, g v := by
  rw [Finset.prod_ite]
  congr 1
  · congr 1
    ext v
    simp
  · congr 1
    ext v
    simp

/-- The absolute majorant of the marked expansion, expanded over the set of marked slots. -/
theorem prod_norm_add_mul_coord {n d m : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (X : Fin m → GaussianExternalAlgebra n d) (α β : Fin m → ℂ) (r₀ : ℝ)
    (U : Finset (Fin (2 * d))) :
    (∏ v, (‖α v‖ + r₀ * ‖β v‖)) *
        ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C X)‖ =
      ∑ S : Finset (Fin m), r₀ ^ S.card * ‖(monomialBasis d).coord U
        (gaussianCovarianceJointCumulant C (fun v => (if v ∈ S then β v else α v) • X v))‖ := by
  have hadd : (∏ v, (‖α v‖ + r₀ * ‖β v‖)) = ∏ v, (r₀ * ‖β v‖ + ‖α v‖) :=
    Finset.prod_congr rfl fun v _ => add_comm _ _
  rw [hadd, Fintype.prod_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [firstTreeCovarianceCumulant_smul_inputs, map_smul, smul_eq_mul, norm_mul, norm_prod]
  have hite : (∏ v, ‖if v ∈ S then β v else α v‖) = (∏ v ∈ S, ‖β v‖) * ∏ v ∈ Sᶜ, ‖α v‖ := by
    rw [← prod_ite_mem_univ]
    exact Finset.prod_congr rfl fun v _ => by split_ifs <;> rfl
  rw [hite, Finset.prod_mul_distrib, Finset.prod_const]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The marked-node tree estimate (the proof of Proposition 5.46 [`prop:witness-first-integration`]) from the two node rates. CONDITIONAL on the
rates `ho` (ordinary, at every root) and `hm` (marked), on the row bound `hrow` of the fast stencil, and on
`hunit` (`E_C(e^Z)` is a unit). For every `λ ∈ (0, ∞)` with finite rooted sum,
`‖K₁‖_{s,c;x} ≤ λ⁻¹ δ'/(1 - 4Gδ'/u)`, `δ' = δ_o + λ δ_m`. -/
theorem witnessUnitSpatialKernel_norm_le_of_rates {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s' : ℕ) (hs' : 1 ≤ s')
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1)
    (hy2 : ‖y 2‖ = 1)
    (sp : WitnessSlotSplit D marked β hβ ξ hξ T hT x s' hs' cut y)
    (s ε c : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (hc : 0 < c)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (Cg u₀ : ℝ)
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (hrep : TorusFirstStepCorrectGramRepresentation cut.cutoff (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹ Cg u₀ W B)
    (u : ℝ) (hu : 0 < u) (G δo δm lam : ℝ≥0∞) (hlam0 : lam ≠ 0) (hlam : lam ≠ ⊤)
    (hrow : ∀ a, (∑' b, 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) (2 * s)
        (torusFirstStepActualFastPhysicalValue cut.cutoff y) a b) ≤ G)
    (ho : ∀ z, (∑' P, if z ∈ rgTorusPatternSupport P then
        sp.ordPlace s ε c W B P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
          (rgTorusPatternSupport P) else 0) ≤ δo)
    (hm : (∑' P, sp.markPlace s ε c W B P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
        (rgTorusPatternSupport P)) ≤ δm)
    (hfin : (δo + lam * δm) / (1 - 4 * (G * (δo + lam * δm) / ENNReal.ofReal u)) ≠ ⊤)
    (hunit : IsUnit (externalCovarianceFunctional
      (torusFirstTreesPhysicalSiteCovariance T cut.cutoff y)
      (NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out)))) :
    ENNReal.ofReal (singleInsertionNorm out s c x
        (witnessUnitSpatialKernel D marked β hβ ξ hξ T hT x s' hs' cut y c out)) ≤
      lam⁻¹ * ((δo + lam * δm) / (1 - 4 * (G * (δo + lam * δm) / ENNReal.ofReal u))) := by
  set C := torusFirstTreesPhysicalSiteCovariance T cut.cutoff y with hC
  set wI := witnessPatternInput cut y c out with hwI
  set α := witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y with hα
  set bM := witnessMarkedCoef D marked β hβ ξ hξ T hT x s' hs' cut.cutoff.weights y with hbM
  set k : QuotientHexVertex (rgPeriodLattice T.basis) → QuotientHexVertex (rgPeriodLattice T.basis) →
      ℝ≥0∞ := fun a b => 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) (2 * s)
        (torusFirstStepActualFastPhysicalValue cut.cutoff y) a b with hkdef
  have hk : ∀ a b, k a b = k b a := fun a b => by
    simp only [k, torusFirstTrees_stencilEdge_comm]
  set o := sp.ordPlace s ε c W B with ho_def
  set μ := sp.markPlace s ε c W B with hμ_def
  set Φ := (δo + lam * δm) / (1 - 4 * (G * (δo + lam * δm) / ENNReal.ofReal u)) with hΦ
  set ℓ : Finset (Fin (2 * d)) → ℝ := fun U => Real.exp (s * torusFirstTreesQuotientTreeLength
    (rgPeriodLattice T.basis) Prod.fst (insert x (U.image out))) with hℓ
  -- the selected tuple bound with no marks, one coordinate at a time
  have hcoordS {r : ℕ} (p : Fin (r + 1) → RGTorusPattern T) (S : Finset (Fin (r + 1)))
      (U : Finset (Fin (2 * d))) :
      ENNReal.ofReal ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (fun v => (if v ∈ S then bM (p v) else α (p v)) • wI (p v)))‖ ≤
      firstTreePatternTupleWeight (fun v => rgTorusPatternSupport (p v))
        (fun v => if v ∈ S then μ (p v) else o (p v)) k id := by
    refine le_trans ?_ (witnessSelectedTuple_le sp hy0 hy1 hy2 s ε c hs hε hc.le out Cg u₀ W B hrep
      p S ∅ (fun z hz => absurd hz (Finset.notMem_empty z)))
    refine le_trans ?_ (Finset.single_le_sum (f := fun U => ENNReal.ofReal (‖(monomialBasis d).coord U
      (gaussianCovarianceJointCumulant C
        (fun v => (if v ∈ S then bM (p v) else α (p v)) • wI (p v)))‖ *
      Real.exp (s * torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst
        (∅ ∪ U.image out)))) (fun _ _ => bot_le) (Finset.mem_univ U))
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg hs (quotientTreeLength_nonneg' _ _ _))))
  -- the majorant of the marked expansion at radius `λ`
  set r₀ := lam.toReal with hr₀_def
  have hr₀ : 0 < r₀ := ENNReal.toReal_pos hlam0 hlam
  have hmaj : ∀ U : Finset (Fin (2 * d)),
      Summable (fun i : FirstTreeInputTupleIndex (RGTorusPattern T) =>
        (∏ v, (‖α (i.2 v)‖ + r₀ * ‖bM (i.2 v)‖)) *
          ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C (fun v => wI (i.2 v)))‖ /
          ((i.1 + 1).factorial : ℝ)) := by
    intro U
    have hnn (i : FirstTreeInputTupleIndex (RGTorusPattern T)) : 0 ≤ (∏ v, (‖α (i.2 v)‖ +
        r₀ * ‖bM (i.2 v)‖)) * ‖(monomialBasis d).coord U
          (gaussianCovarianceJointCumulant C (fun v => wI (i.2 v)))‖ /
          ((i.1 + 1).factorial : ℝ) := by
      positivity
    have hpt (i : FirstTreeInputTupleIndex (RGTorusPattern T)) :
        ENNReal.ofReal ((∏ v, (‖α (i.2 v)‖ + r₀ * ‖bM (i.2 v)‖)) *
          ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C (fun v => wI (i.2 v)))‖ /
          ((i.1 + 1).factorial : ℝ)) ≤
        (∑ S : Finset (Fin (i.1 + 1)), lam ^ S.card *
          firstTreePatternTupleWeight (fun v => rgTorusPatternSupport (i.2 v))
            (fun v => if v ∈ S then μ (i.2 v) else o (i.2 v)) k id) *
          ((i.1 + 1).factorial : ℝ≥0∞)⁻¹ := by
      rw [prod_norm_add_mul_coord C (fun v => wI (i.2 v)) (fun v => α (i.2 v))
        (fun v => bM (i.2 v)) r₀ U, div_eq_mul_inv,
        ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      refine mul_le_mul' (Finset.sum_le_sum fun S _ => ?_) ?_
      · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr₀.le, hr₀_def,
          ENNReal.ofReal_toReal hlam]
        exact mul_le_mul_of_nonneg_left (hcoordS i.2 S U) bot_le
      · rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
    have hsum : (∑' i : FirstTreeInputTupleIndex (RGTorusPattern T), ENNReal.ofReal
        ((∏ v, (‖α (i.2 v)‖ + r₀ * ‖bM (i.2 v)‖)) *
          ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C (fun v => wI (i.2 v)))‖ /
          ((i.1 + 1).factorial : ℝ))) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin (ENNReal.natCast_ne_top
        (Fintype.card (QuotientHexVertex (rgPeriodLattice T.basis))))) ?_
      refine (ENNReal.tsum_le_tsum hpt).trans ?_
      rw [ENNReal.tsum_sigma']
      have hser := markedSubsetSeries_le (fun P : RGTorusPattern T => rgTorusPatternSupport P)
        rgTorusPatternSupport_nonempty' o μ k hk u hu G δo δm hrow (fun z => by convert ho z) hm lam
      simp only [div_eq_mul_inv] at hser
      refine le_of_eq_of_le ?_ hser
      refine tsum_congr fun r => ?_
      dsimp only
      rw [ENNReal.tsum_mul_right]
    have hs := ENNReal.summable_toReal hsum
    simp only [ENNReal.toReal_ofReal (hnn _)] at hs
    exact hs
  have hK := witnessSpatialKernel_eq_markedConnectedKernel D marked β hβ ξ hξ T hT x s' hs' cut y c
    out hunit r₀ hr₀ hmaj
  have hnorm := singleInsertionNorm_unitScale_le out s c hs hc x
    (witnessSpatialKernel D marked β hβ ξ hξ T hT x s' hs' cut y c out)
  rw [hK] at hnorm
  change ENNReal.ofReal (singleInsertionNorm out s c x (ExteriorAlgebra.map
    (gaussianDiagonalScale fun _ : Fin (2 * d) => (c : ℂ)⁻¹)
    (witnessSpatialKernel D marked β hβ ξ hξ T hT x s' hs' cut y c out))) ≤ _
  rw [hK]
  refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun U _ => by positivity)]
  -- the slot-`j` cumulant terms
  let g (U : Finset (Fin (2 * d))) (i : FirstTreeInputTupleIndex (RGTorusPattern T))
      (j : Fin (i.1 + 1)) : ℝ≥0∞ :=
    ENNReal.ofReal (‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
      (fun v => (if v ∈ ({j} : Finset (Fin (i.1 + 1))) then bM (i.2 v) else α (i.2 v)) •
        wI (i.2 v)))‖ * ℓ U)
  have hU (U : Finset (Fin (2 * d))) :
      ENNReal.ofReal (‖(monomialBasis d).coord U (markedConnectedKernel C wI α bM)‖ * ℓ U) ≤
        ∑' i : FirstTreeInputTupleIndex (RGTorusPattern T),
          (∑ j : Fin (i.1 + 1), g U i j) * ((i.1 + 1).factorial : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm_eq_enorm, coord_markedConnectedKernel]
    refine (mul_le_mul_of_nonneg_right enorm_tsum_le_tsum_enorm bot_le).trans ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [markedTupleWeight_mul_coord, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (norm_nonneg _),
      norm_div, Complex.norm_natCast]
    have hfac : (0 : ℝ) < ((i.1 + 1).factorial : ℝ) := by positivity
    calc ENNReal.ofReal (‖∑ j : Fin (i.1 + 1), (monomialBasis d).coord U
          (gaussianCovarianceJointCumulant C (fun v =>
            (if v ∈ ({j} : Finset (Fin (i.1 + 1))) then bM (i.2 v) else α (i.2 v)) • wI (i.2 v)))‖ /
            ((i.1 + 1).factorial : ℝ) * ℓ U)
        ≤ ENNReal.ofReal ((∑ j : Fin (i.1 + 1), ‖(monomialBasis d).coord U
          (gaussianCovarianceJointCumulant C (fun v =>
            (if v ∈ ({j} : Finset (Fin (i.1 + 1))) then bM (i.2 v) else α (i.2 v)) • wI (i.2 v)))‖ *
              ℓ U) * ((i.1 + 1).factorial : ℝ)⁻¹) := by
          apply ENNReal.ofReal_le_ofReal
          rw [div_eq_mul_inv, mul_right_comm, ← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_sum_le _ _)
            (Real.exp_pos _).le) (by positivity)
      _ = _ := by
          rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => by positivity),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
            ENNReal.ofReal_inv_of_pos hfac, ENNReal.ofReal_natCast]
  refine (Finset.sum_le_sum fun U _ => hU U).trans ?_
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  -- the per-tuple bound for each slot
  have htup (i : FirstTreeInputTupleIndex (RGTorusPattern T)) (j : Fin (i.1 + 1)) :
      (∑ U : Finset (Fin (2 * d)), g U i j) ≤
        if x ∈ rgTorusPatternSupport (i.2 j) then
          firstTreePatternTupleWeight (fun v => rgTorusPatternSupport (i.2 v))
            (markedSlotActivity o μ i.2 j) k id else 0 := by
    split_ifs with hx
    · have h := witnessSelectedTuple_le sp hy0 hy1 hy2 s ε c hs hε hc.le out Cg u₀ W B hrep i.2 {j}
        {x} (fun z hz => ⟨j, (Finset.mem_singleton.mp hz) ▸ hx⟩)
      have hact : (fun v => if v ∈ ({j} : Finset (Fin (i.1 + 1))) then
          sp.markPlace s ε c W B (i.2 v) else sp.ordPlace s ε c W B (i.2 v)) =
          markedSlotActivity o μ i.2 j := by
        funext v
        simp only [markedSlotActivity, Finset.mem_singleton, o, μ]
      rw [hact] at h
      refine le_of_eq_of_le (Finset.sum_congr rfl fun U _ => ?_) h
      simp only [g, ℓ, Finset.insert_eq]
      convert rfl
    · refine le_of_eq (Finset.sum_eq_zero fun U _ => ?_)
      simp only [g, bM, α, wI, C,
        witnessSlotCumulant_zero_of_not_mem sp c out i.2 j hx, map_zero, norm_zero, zero_mul,
        ENNReal.ofReal_zero]
  calc (∑' i : FirstTreeInputTupleIndex (RGTorusPattern T), ∑ U : Finset (Fin (2 * d)),
        (∑ j : Fin (i.1 + 1), g U i j) * ((i.1 + 1).factorial : ℝ≥0∞)⁻¹)
      ≤ ∑' i : FirstTreeInputTupleIndex (RGTorusPattern T), (∑ j : Fin (i.1 + 1),
          if x ∈ rgTorusPatternSupport (i.2 j) then
            firstTreePatternTupleWeight (fun v => rgTorusPatternSupport (i.2 v))
              (markedSlotActivity o μ i.2 j) k id else 0) * ((i.1 + 1).factorial : ℝ≥0∞)⁻¹ := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        rw [← Finset.sum_mul, Finset.sum_comm]
        exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ => htup i j) bot_le
    _ = ∑' r : ℕ, (∑' p : Fin (r + 1) → RGTorusPattern T, ∑ j : Fin (r + 1),
          if x ∈ rgTorusPatternSupport (p j) then
            firstTreePatternTupleWeight (fun v => rgTorusPatternSupport (p v))
              (markedSlotActivity o μ p j) k id else 0) / ((r + 1).factorial : ℝ≥0∞) := by
        rw [ENNReal.tsum_sigma']
        refine tsum_congr fun r => ?_
        dsimp only
        rw [div_eq_mul_inv, ENNReal.tsum_mul_right]
    _ ≤ lam⁻¹ * Φ := by
        convert markedSlotSeries_le (fun P : RGTorusPattern T => rgTorusPatternSupport P) o μ
          k hk x u hu G δo δm hrow (fun z => by convert ho z) hm lam hlam0 hlam

end

end TiltedIsing.Impl.Transfer
