-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRestart
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAverageInvariant
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorChiralSymmetry
import TiltedIsing.Impl.Reference.GMT17PureLocalBetaEstimate

/-! # The actual initial Taylor representative

The prescribed quartic is represented by zero-order site generators
with the physical cell area. Its translations and chiral reweightings
are exact on the finite exterior algebra, as needed for the anchored
Taylor decomposition at the first integration.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock SiteCluster TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

private theorem prod_ofFn_smul {m N : ℕ}
    (c : Fin m → ℂ) (Y : Fin m → Algebra N) :
    (List.ofFn fun i => c i • Y i).prod = (∏ i, c i) • (List.ofFn Y).prod := by
  have h (I : List (Fin m)) :
      (I.map fun i => c i • Y i).prod = (I.map c).prod • (I.map Y).prod := by
    induction I with
    | nil => simp
    | cons i I ih =>
      simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]
  simpa only [List.map_ofFn, Function.comp_id, List.prod_ofFn] using h (List.ofFn id)

private theorem taylorJetTranslate_initialGenerator {N : ℕ} (a : Fin N × Fin N)
    (p : Bool) (s : TaylorJetSite N) :
    taylorJetTranslate a (taylorJetGenerator N p s) =
      wrapSign s.1.1 a • taylorJetGenerator N p (taylorJetShift a s) := by
  unfold taylorJetTranslate taylorJetGenerator
  cases p <;> simp only [Bool.false_eq_true, ite_true, ite_false, ExteriorAlgebra.map_apply_ι,
    firstStepGaussianLinearGeneratorMap_black, firstStepGaussianLinearGeneratorMap_white] <;>
    simp [taylorJetShiftRows, taylorJetIndexShift, ite_smul]

/-- The exact quartic site sum is invariant under the signed lattice
translations of the sampled torus. -/
theorem taylorJetTranslate_taylorJetQuartic {N : ℕ} (a : Fin N × Fin N) :
    taylorJetTranslate a (taylorJetQuartic N) = taylorJetQuartic N := by
  letI : NeZero N := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt a.1.isLt)⟩
  let F (j : Fin N × Fin N) :=
    (List.ofFn fun i : Fin 4 => taylorJetGenerator N (legPlus i) ((j, legChir i), 0)).prod
  change taylorJetTranslate a (∑ j, F j) = ∑ j, F j
  rw [map_sum]
  have h (j : Fin N × Fin N) : taylorJetTranslate a (F j) = F (j+a) := by
    simp only [F, map_list_prod, List.map_ofFn]
    have hm : ((taylorJetTranslate a : Algebra (taylorJetDim N) → Algebra (taylorJetDim N)) ∘
        fun i : Fin 4 => taylorJetGenerator N (legPlus i) ((j, legChir i), 0)) =
          fun i => wrapSign j a • taylorJetGenerator N (legPlus i)
            (taylorJetShift a ((j, legChir i), 0)) :=
      funext fun i => taylorJetTranslate_initialGenerator a _ _
    rw [hm, prod_ofFn_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      wrapSign_pow_four, one_smul]
    rfl
  simp only [h]
  exact Equiv.sum_comp (Equiv.addRight a) F

private theorem taylorJetChiralWeight_generator {N : ℕ} (u : ℤˣ → ℂˣ)
    (plus : Bool) (s : TaylorJetSite N) :
    siteScaleBy (taylorJetChiralWeight u) (taylorJetGenerator N plus s) =
      (if plus then (u s.1.2 : ℂ)⁻¹ else (u s.1.2 : ℂ)) • taylorJetGenerator N plus s := by
  let i := taylorJetEquiv N s
  have hb : genSite (siteBlackIndex i) = i := by
    apply Fin.ext
    simp [genSite, siteBlackIndex, i.isLt]
  have hi : ¬taylorJetDim N + i.val < taylorJetDim N := by omega
  have hw : genSite (siteWhiteIndex i) = i := by
    apply Fin.ext
    simp [genSite, siteWhiteIndex, hi]
  have hB : blackVector i = Pi.basisFun ℂ (Fin (2*taylorJetDim N)) (siteBlackIndex i) := by
    rw [Pi.basisFun_apply]
    rfl
  have hW : whiteVector i = Pi.basisFun ℂ (Fin (2*taylorJetDim N)) (siteWhiteIndex i) := by
    rw [Pi.basisFun_apply]
    rfl
  cases plus
  · change siteScaleBy (taylorJetChiralWeight u) (ExteriorAlgebra.ι ℂ (blackVector i)) = _
    rw [hB, siteScaleBy, ExteriorAlgebra.map_apply_ι, Module.Basis.constr_basis, map_smul, ← hB]
    unfold taylorJetChiralWeight
    rw [hb, show genBlack (siteBlackIndex i) = true by simp [genBlack, siteBlackIndex, i.isLt]]
    simp [i, taylorJetGenerator]
  · change siteScaleBy (taylorJetChiralWeight u) (ExteriorAlgebra.ι ℂ (whiteVector i)) = _
    rw [hW, siteScaleBy, ExteriorAlgebra.map_apply_ι, Module.Basis.constr_basis, map_smul, ← hW]
    unfold taylorJetChiralWeight
    rw [hw, show genBlack (siteWhiteIndex i) = false by simp [genBlack, siteWhiteIndex, hi]]
    simp [i, taylorJetGenerator]

/-- The prescribed quartic has one field of each color at each
chirality, giving exact invariance under reciprocal reweightings. -/
theorem siteScaleBy_taylorJetChiralWeight_taylorJetQuartic {N : ℕ} (u : ℤˣ → ℂˣ) :
    siteScaleBy (taylorJetChiralWeight u) (taylorJetQuartic N) = taylorJetQuartic N := by
  unfold taylorJetQuartic
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_list_prod, List.map_ofFn]
  have hm : ((siteScaleBy (taylorJetChiralWeight u) : Algebra (taylorJetDim N) → Algebra (taylorJetDim N)) ∘
      fun i : Fin 4 => taylorJetGenerator N (legPlus i) ((j, legChir i), 0)) =
        fun i => (if legPlus i then (u (legChir i) : ℂ)⁻¹ else (u (legChir i) : ℂ)) •
          taylorJetGenerator N (legPlus i) ((j, legChir i), 0) :=
    funext fun i => taylorJetChiralWeight_generator u _ _
  rw [hm]
  have hp (w : ℤˣ) : (u w : ℂ)⁻¹ * (u w : ℂ) = 1 :=
    inv_mul_cancel₀ (Units.ne_zero _)
  have hu : (∏ i : Fin 4, if legPlus i then (u (legChir i) : ℂ)⁻¹ else (u (legChir i) : ℂ)) = 1 := by
    rw [Fin.prod_univ_four]
    change (u 1 : ℂ)⁻¹ * (u 1 : ℂ) * (u (-1) : ℂ)⁻¹ * (u (-1) : ℂ) = 1
    rw [hp, one_mul, hp]
  rw [prod_ofFn_smul, hu, one_smul]

/-- The small-input Taylor representative at scale zero is the actual
first integration input on the retained mode carrier. -/
theorem splitPureLocalStepInput_zero_eq_taylorQuartic
    (P : GMT20Parameters) (c0 t : ℝ) {L : ℝ} (hL : L ≠ 0)
    {N : ℕ} (hN : 0 < N) (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N) :
    let S := lowShellModes c0 L 0
    let Y := ((t : ℂ) * ((L : ℂ)/N)^2) • taylorJetQuartic N
    restrictSiteModes S (P.splitPureLocalStepInput c0 t 0 L) =
      restrictSiteModes S (ExteriorAlgebra.map
        (firstStepGaussianLinearGeneratorMap (taylorJetProbe c0 L N false)
          (taylorJetProbe c0 L N true)) Y) := by
  intro S Y
  have hv (L' : ℝ) : P.pureLocalPotential c0 t 0 L' = 0 := rfl
  have hr : limitLocalValues c0 (P.pureLocalPotential c0 t 0) = ⟨0, 0, 0⟩ := by
    simp only [limitLocalValues, hv, finiteLocalValues_zero', tendsto_const_nhds.limUnder_eq]
  apply embedSplitModes_injective (irDim c0 L)
  rw [← projectPureLocalModes_extSiteMap]
  change projectPureLocalModes S ((t : ℂ) • localQuartic c0 L +
      rescaleEven _ (P.pureLocalPotential c0 t 0 L - _ - _ • localQuartic c0 L)) =
    projectPureLocalModes S (taylorJetReadout c0 L N Y)
  rw [hr, hv]
  simp only [zero_smul, sub_zero, Y, map_smul]
  have hQ : localQuadratic c0 L 0 0 = 0 := by simp [localQuadratic]
  simp only [hQ, sub_zero, map_zero, add_zero]
  rw [localQuartic_eq_taylorJetQuartic c0 L hL N hN hgrid, smul_smul, map_smul]

end TiltedIsing.Impl.Reference.GMT20Parameters
