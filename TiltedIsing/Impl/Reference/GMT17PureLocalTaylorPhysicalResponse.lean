-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorMarkedActivity
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivitySeries
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivitySeries
import TiltedIsing.Impl.Reference.GMT17PureLocalNormalizedJetRows
import TiltedIsing.Impl.Reference.GMT17PureLocalBBFValence
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDiameterTree
import Mathlib.Tactic

/-! # Scale-uniform endpoint response of the normalized shell logarithm

The rescaled cell area in the input activity cancels the inverse
cell area in the tree-line row. The marked factor stays linear in
the norm of the changed input, uniformly in the scale.
-/

public section

open scoped ENNReal InnerProductSpace

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

private theorem markedTail_majorant {A D δ ε a : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hδ : 0 < δ) (hε : 0 < ε) (ha : 0 < a) (hsmall : δ ≤ a / (24*D)) :
    let σ := 12 * (ENNReal.ofReal (D/A) * ENNReal.ofReal (δ*A) / ENNReal.ofReal a)
    (3 * ENNReal.ofReal (ε*A)) * (∑' n : ℕ, ((n+2 : ℕ) : ℝ≥0∞) * σ^(n+1)) ≤
      ENNReal.ofReal ((216*D/a) * δ * ε * A) := by
  intro σ
  have hσ : σ = ENNReal.ofReal (12 * (D * δ / a)) := by
    dsimp only [σ]
    rw [← ENNReal.ofReal_mul (div_nonneg hD.le hA.le),
      ← ENNReal.ofReal_div_of_pos ha,
      show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (12 : ℝ))]
    apply congrArg ENNReal.ofReal
    field_simp
  have hs : 12 * (D * δ / a) ≤ 1/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 24 * D)).mp hsmall
    rw [← mul_div_assoc, div_le_iff₀ ha]
    linarith
  refine (mul_le_mul' le_rfl (tsum_marked_geometric_le
    (hσ.trans_le (ENNReal.ofReal_le_ofReal hs)))).trans_eq ?_
  rw [hσ, show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (6 : ℝ)),
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (3 : ℝ)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The connected tail at the same shell is Lipschitz with a
coefficient proportional to the ordinary incoming activity. The
other factor is the independent activity of the input difference. -/
theorem taylorJetNonlinearDiameterActivity_defect_le_of_rootedBound
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax ρmin : ℝ, 0 < κmax ∧ 1 ≤ ρmin ∧
      ∀ κ ∈ Set.Ioc 0 κmax, ∀ ρ ≥ ρmin, ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ z : ℂ, ‖z‖ ≤ 1/2 → ∀ k : ℕ, ∀ {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N →
        L ≤ N * (Real.pi / c0) → ∀ W V : Algebra (taylorJetDim N),
        (∀ S, (monomialBasis (taylorJetDim N)).repr W S ≠ 0 → Even S.card) →
        (∀ S, (monomialBasis (taylorJetDim N)).repr V S ≠ 0 → Even S.card) →
        ∀ {δ e : ℝ}, 0 < δ → δ ≤ ε → 0 < e →
        let sw := taylorJetDiameterWeight L N k κ
        TaylorJetWeightedRootedBound L N k ρ sw W δ →
        TaylorJetWeightedRootedBound L N k ρ sw V δ →
        TaylorJetWeightedRootedBound L N k ρ sw (W-V) e →
        let C := P.normalizedTaylorJetCov c0 L N k z
        TaylorJetWeightedRootedBound L N k (7*ρ/8) sw
          (basisTsum (monomialBasis (taylorJetDim N))
            (fun n => siteLogCoefficient C W (n+2) - siteLogCoefficient C V (n+2))) (K*δ*e) := by
  obtain ⟨κ₀,D,hκ₀,hD,hrow⟩ := P.normalizedTaylorJetCov_steiner_row_le c0 hc
  let γ := Real.sqrt (192 * c0 / (Real.pi^2 * P.sqrtDisc)) * (max 1 c0)^4
  let ρmin := 16 * max 1 γ
  refine ⟨2*κ₀, ρmin, by positivity, by dsimp [ρmin]; linarith [le_max_left 1 γ], ?_⟩
  intro κ hκ ρ hρ
  obtain ⟨a,ha,hlam,_,hreserve⟩ := dyadicValenceReserve γ ρ hρ
  refine ⟨a/(24*D), 216*D/a, by positivity, by positivity, ?_⟩
  intro z hz k L hL N hN hm W V hW hV δ e hδ hsmall he sw hWa hVa hEa C g
  let A := ((L/N) / (2 : ℝ)^k)^2
  let pos := taylorJetPosition L N k
  let ω := fun g g' => ENNReal.ofReal (referenceUV_steinerEdgeWeight κ₀ (pos g) (pos g'))
  have hA : 0 < A := by dsimp [A]; positivity
  have hline (g : Fin (2 * taylorJetDim N)) :
      (∑' g', 2 * genKernel C g g' * ω g g') ≤ ENNReal.ofReal (D/A) := by
    refine (hrow z hz k hL hN hm g).trans (le_of_eq ?_)
    apply congrArg ENNReal.ofReal
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hk : ((2 : ℝ)^k) ≠ 0 := by positivity
    dsimp [A]
    field_simp [hL.ne', hn, hk]
  have hmono (V S : Finset (Fin (2*taylorJetDim N))) (_ : V.Nonempty) (hVS : V ⊆ S) :
      sw V ≤ sw S := by
    unfold sw taylorJetDiameterWeight
    have hsub := Metric.diam_mono (Finset.coe_subset.mpr (Finset.image_subset_image hVS))
      (S.image pos).finite_toSet.isBounded
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub) hκ.1.le))
  have hglue (r : ℕ) (τ : Fin (r+1) → Finset (Fin (2*taylorJetDim N)))
      (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
      (x y : Fin r → Fin (2*taylorJetDim N))
      (hx : ∀ j, x j ∈ τ (firstTreeLabelledParent T j)) (hy : ∀ j, y j ∈ τ j.succ) :
      sw (Finset.univ.biUnion τ) ≤ (∏ i, sw (τ i)) * ∏ j, ω (x j) (y j) := by
    have hh := labelledTree_diameterWeight_le κ 1 hκ.1.le zero_le_one T
      (fun i => (τ i).image pos) (pos ∘ x) (pos ∘ y)
      (fun i => Finset.mem_image_of_mem pos (hx i)) (fun i => Finset.mem_image_of_mem pos (hy i))
    simp only [one_mul, Function.comp_apply] at hh
    unfold sw taylorJetDiameterWeight
    rw [Finset.biUnion_image]
    refine (ENNReal.ofReal_le_ofReal hh).trans ?_
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => by positivity),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
    refine mul_le_mul' le_rfl (Finset.prod_le_prod' fun j _ => ENNReal.ofReal_le_ofReal ?_)
    unfold referenceUV_steinerEdgeWeight
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ.2 (Real.sqrt_nonneg _))).trans
      (le_mul_of_one_le_left (Real.exp_nonneg _)
        (one_le_pow₀ (by linarith [dist_nonneg (x := pos (x j)) (y := pos (y j))])))
  have hmass (Y : Algebra (taylorJetDim N)) (b : ℝ)
      (hY : TaylorJetWeightedRootedBound L N k ρ sw Y b) (g : Fin (2*taylorJetDim N)) :
      (∑' S : {S : Finset (Fin (2*taylorJetDim N)) // g ∈ S},
        ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).repr Y S.val‖ *
          (7 * ρ / 8 + max 1 γ)^S.val.card) * sw S.val *
            rootedTreeExpWeight (ENNReal.ofReal a) S.val) ≤ ENNReal.ofReal (b*A) := by
    refine (ENNReal.tsum_le_tsum fun S => ?_).trans (hY g)
    rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _)]
    have hres := hreserve S.val
    calc
      _ = (ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr Y S.val‖ * sw S.val) *
          (ENNReal.ofReal ((7 * ρ / 8 + max 1 γ) ^ S.val.card) *
            rootedTreeExpWeight (ENNReal.ofReal a) S.val) := by ac_rfl
      _ ≤ _ := by
        simpa only [mul_right_comm, mul_assoc] using
          mul_le_mul' (a := ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr Y S.val‖ * sw S.val)
            le_rfl hres
  have hδ0 : ENNReal.ofReal (δ*A) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos hδ hA))
  have he0 : ENNReal.ofReal (e*A) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos he hA))
  have hbound := pinnedWeightedActivity_siteLogTail_defect_le_of_rooted C
    (P.normalizedTaylorJetGram c0 L N k z false) (P.normalizedTaylorJetGram c0 L N k z true)
    (P.normalizedTaylorJetCov_eq_inner c0 hL.ne' N k z)
    (P.norm_normalizedTaylorJetGram_le c0 hc hL N k hz false)
    (P.norm_normalizedTaylorJetGram_le c0 hc hL N k hz true)
    W V hW hV sw ω hmono hglue hlam hδ0 ENNReal.ofReal_ne_top he0 ENNReal.ofReal_ne_top
    ha hline (hmass W δ hWa) (hmass V δ hVa) (hmass (W-V) e hEa) g
  rw [pinnedWeightedActivity_eq_tsum] at hbound
  exact hbound.trans (markedTail_majorant hA hD hδ he ha hsmall)

/-- Scale the difference of the two physical connected tails.
Absolute coordinate summability identifies it with the termwise
difference on which the marked estimate is proved. -/
theorem siteScaleBy_taylorLogTail_sub_of_summable (P : GMT20Parameters)
    (c0 L : ℝ) (N k : ℕ) (z : ℂ) (W V : Algebra (taylorJetDim N)) :
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k z)
    let f := taylorJetGeneratorScale N k
    let A := P.normalizedTaylorJetCov c0 L N k z
    let W' := siteScaleBy f W
    let V' := siteScaleBy f V
    let b := monomialBasis (taylorJetDim N)
    (∀ S, Summable fun n => b.coord S (siteLogCoefficient A W' (n+2))) →
    (∀ S, Summable fun n => b.coord S (siteLogCoefficient A V' (n+2))) →
    siteScaleBy f (basisTsum b (fun n => siteLogCoefficient C W (n+2)) -
      basisTsum b (fun n => siteLogCoefficient C V (n+2))) =
      basisTsum b (fun n => siteLogCoefficient A W' (n+2) - siteLogCoefficient A V' (n+2)) := by
  dsimp only
  intro hW hV
  rw [map_sub, P.siteScaleBy_taylorLogTail c0 L N k z W,
    P.siteScaleBy_taylorLogTail c0 L N k z V]
  apply (monomialBasis (taylorJetDim N)).ext_elem
  intro S
  rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply]
  simp only [map_sub, coord_basisTsum]
  exact ((hW S).tsum_sub (hV S)).symm

/-- The marked shell response expressed in the physical diameter
activity, with the engineering factor restored on both tails. -/
theorem taylorJetDiameterPhysicalActivity_tail_sub_le_of_small
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax ρmin : ℝ, 0 < κmax ∧ 1 ≤ ρmin ∧
      ∀ κ ∈ Set.Ioc 0 κmax, ∀ ρ ≥ ρmin, ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ z : ℂ, ‖z‖ ≤ 1/2 → ∀ k : ℕ, ∀ {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N →
        L ≤ N * (Real.pi / c0) → ∀ W V : Algebra (taylorJetDim N),
        (∀ S, (monomialBasis (taylorJetDim N)).repr W S ≠ 0 → Even S.card) →
        (∀ S, (monomialBasis (taylorJetDim N)).repr V S ≠ 0 → Even S.card) →
        ∀ {δ e : ℝ}, 0 < δ → δ ≤ ε → 0 < e →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ W g ≤ ENNReal.ofReal (δ*(L/N)^2)) →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ V g ≤ ENNReal.ofReal (δ*(L/N)^2)) →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ (W-V) g ≤ ENNReal.ofReal (e*(L/N)^2)) →
        let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
          (P.shellCovariance c0 L k z)
        let b := monomialBasis (taylorJetDim N)
        let f := taylorJetGeneratorScale N k
        let A := P.normalizedTaylorJetCov c0 L N k z
        (∀ S, Summable fun n => b.coord S (siteLogCoefficient A (siteScaleBy f W) (n+2))) →
        (∀ S, Summable fun n => b.coord S (siteLogCoefficient A (siteScaleBy f V) (n+2))) →
        ∀ g, taylorJetDiameterPhysicalActivity L N k κ (7*ρ/8)
          (basisTsum b (fun n => siteLogCoefficient C W (n+2)) -
            basisTsum b (fun n => siteLogCoefficient C V (n+2))) g ≤
            ENNReal.ofReal (K*δ*e*(L/N)^2) := by
  obtain ⟨κmax,ρmin,hκmax,hρmin,hb⟩ := P.taylorJetNonlinearDiameterActivity_defect_le_of_rootedBound c0 hc
  refine ⟨κmax,ρmin,hκmax,hρmin,fun κ hκ ρ hρ => ?_⟩
  obtain ⟨ε,K,hε,hK,hb⟩ := hb κ hκ ρ hρ
  refine ⟨ε,K,hε,hK,?_⟩
  intro z hz k L hL N hN hm W V hW hV δ e hδ hsmall he hWm hVm hDm C b f A hWs hVs g
  let eW := siteScaleBy f W
  let eV := siteScaleBy f V
  have hEven (Y : Algebra (taylorJetDim N)) (hY : ∀ S, b.repr Y S ≠ 0 → Even S.card)
      (S) (hS : b.repr (siteScaleBy f Y) S ≠ 0) : Even S.card := by
    apply hY S
    intro h
    apply hS
    rw [← Module.Basis.coord_apply, coord_siteScaleBy, Module.Basis.coord_apply, h, mul_zero]
  have heD : TaylorJetWeightedRootedBound L N k ρ (taylorJetDiameterWeight L N k κ) (eW-eV) e := by
    simpa only [map_sub, eW, eV] using
      (taylorJetWeightedRootedBound_iff_diameterActivity L N k κ ρ (W-V) e).mpr hDm
  have hh := hb z hz k hL hN hm eW eV (hEven W hW) (hEven V hV) hδ hsmall he
    ((taylorJetWeightedRootedBound_iff_diameterActivity L N k κ ρ W δ).mpr hWm)
    ((taylorJetWeightedRootedBound_iff_diameterActivity L N k κ ρ V δ).mpr hVm) heD
  refine (taylorJetWeightedRootedBound_iff_diameterActivity L N k κ (7*ρ/8) _ _).mp ?_ g
  rw [P.siteScaleBy_taylorLogTail_sub_of_summable c0 L N k z W V hWs hVs]
  exact hh

end TiltedIsing.Impl.Reference.GMT20Parameters
