-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorQuartic
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTrimCarry
public import TiltedIsing.Impl.Reference.GMT17PureLocalNormalizedJetLog
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteScale

/-! # Activity of the local quartic on the full jet carrier

Only the zero-order label at each field occurs. Each generator belongs
to at most one on-site support, so the root sum is a bound per cell
and has the compensating rescaled cell-area factor.
-/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock SiteCluster

private noncomputable def taylorQuarticLeg (N : ℕ) (j : Fin N × Fin N) (i : Fin 4) :
    Fin (2 * taylorJetDim N) :=
  let p := taylorJetEquiv N ((j, legChir i), 0)
  if legPlus i then siteWhiteIndex p else siteBlackIndex p

private theorem genSite_taylorQuarticLeg (N : ℕ) (j : Fin N × Fin N) (i : Fin 4) :
    genSite (taylorQuarticLeg N j i) = taylorJetEquiv N ((j, legChir i), 0) := by
  let p := taylorJetEquiv N ((j, legChir i), 0)
  change genSite (if legPlus i then siteWhiteIndex p else siteBlackIndex p) = _
  cases legPlus i <;> ext <;> simp [siteWhiteIndex, siteBlackIndex, genSite, p.isLt] <;> rfl

private theorem genBlack_taylorQuarticLeg (N : ℕ) (j : Fin N × Fin N) (i : Fin 4) :
    genBlack (taylorQuarticLeg N j i) = !legPlus i := by
  let p := taylorJetEquiv N ((j, legChir i), 0)
  change genBlack (if legPlus i then siteWhiteIndex p else siteBlackIndex p) = _
  cases legPlus i <;> simp [siteWhiteIndex, siteBlackIndex, genBlack, p.isLt]

private theorem taylorQuarticLeg_injective (N : ℕ) (j : Fin N × Fin N) :
    Function.Injective (taylorQuarticLeg N j) := by
  intro i i' h
  have hs := congrArg genSite h
  simp only [genSite_taylorQuarticLeg] at hs
  have hc := congrArg (fun s : TaylorJetSite N => s.1.2) ((taylorJetEquiv N).injective hs)
  have hb := congrArg genBlack h
  simp only [genBlack_taylorQuarticLeg] at hb
  revert hc hb
  fin_cases i <;> fin_cases i' <;> simp [legChir, legPlus]

private theorem taylorQuarticLeg_word (N : ℕ) (j : Fin N × Fin N) (i : Fin 4) :
    taylorJetGenerator N (legPlus i) ((j, legChir i), 0) =
      ExteriorAlgebra.ι ℂ (Pi.single (taylorQuarticLeg N j i) 1) := by
  simp only [taylorJetGenerator, taylorQuarticLeg]
  split_ifs <;> rfl

/-- The prescribed endpoint on Taylor-jet sites has rooted activity
bounded by the rescaled cell area times its quartic valence weight. -/
theorem taylorJetQuartic_normalized_rooted_le (L : ℝ) (N k : ℕ) (t : ℝ)
    {ρ κ : ℝ} (hρ : 0 ≤ ρ) (u : ℝ≥0∞) (g : Fin (2 * taylorJetDim N)) :
    let pos := fun i : Fin (2 * taylorJetDim N) =>
      scaleTorusPoint L N k ((taylorJetEquiv N).symm (genSite i)).1.1
    let Y := ((t : ℂ) * ((L : ℂ) / N)^2) • taylorJetQuartic N
    let W := siteScaleBy (taylorJetGeneratorScale N k) Y
    (∑' S : {S : Finset (Fin (2 * taylorJetDim N)) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).repr W S.1‖ * ρ ^ S.1.card) *
        ENNReal.ofReal (referenceUV_steinerWeight κ (S.1.image pos)) *
          rootedTreeExpWeight u S.1) ≤
      ENNReal.ofReal (|t| * ((L / N) / 2^k)^2 * ρ^4) *
        rootedTreeExpWeight u (Finset.univ : Finset (Fin 4)) := by
  classical
  let pos := fun i : Fin (2 * taylorJetDim N) =>
    scaleTorusPoint L N k ((taylorJetEquiv N).symm (genSite i)).1.1
  let T (j : Fin N × Fin N) : Finset (Fin (2 * taylorJetDim N)) :=
    Finset.univ.image (taylorQuarticLeg N j)
  have hTcard (j : Fin N × Fin N) : (T j).card = 4 := by
    unfold T
    rw [Finset.card_image_of_injective _ (taylorQuarticLeg_injective N j)]
    simp
  have hpos (j : Fin N × Fin N) : (T j).image pos = {scaleTorusPoint L N k j} := by
    ext x
    simp only [T, Finset.image_image, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply, pos, genSite_taylorQuarticLeg, Equiv.symm_apply_apply, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
  have hone (j : Fin N × Fin N) : referenceUV_steinerWeight κ ((T j).image pos) = 1 := by
    rw [hpos]
    simp [referenceUV_steinerWeight, referenceUV_steinerLength_singleton]
  have hscale (j : Fin N × Fin N) :
      (∏ i ∈ T j, taylorJetGeneratorScale N k i) = ((((2 : ℝ)^k)⁻¹ ^ 2 : ℝ) : ℂ) := by
    have he (i : Fin (2 * taylorJetDim N)) (hi : i ∈ T j) :
        taylorJetGeneratorScale N k i = (Real.sqrt (((2 : ℝ)^k)⁻¹) : ℂ) := by
      obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hi
      simp [taylorJetGeneratorScale, genSite_taylorQuarticLeg, taylorJetFieldScale, taylorJetDegree]
    rw [Finset.prod_congr rfl he, Finset.prod_const, hTcard, ← Complex.ofReal_pow]
    congr 1
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  have hterm (j : Fin N × Fin N) := prod_ι_single_eq_sign_smul (T j) 4 (hTcard j)
    (taylorQuarticLeg N j) (taylorQuarticLeg_injective N j)
    (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
  choose sg hsg using hterm
  have hQ : taylorJetQuartic N =
      ∑ j, (((sg j : ℤ) : ℂ)) • monomialBasis (taylorJetDim N) (T j) := by
    unfold taylorJetQuartic
    exact Finset.sum_congr rfl fun j _ => by
      simp_rw [taylorQuarticLeg_word]
      exact hsg j
  let Y := ((t : ℂ) * ((L : ℂ) / N)^2) • taylorJetQuartic N
  let W := siteScaleBy (taylorJetGeneratorScale N k) Y
  let X := |t| * ((L / N) / 2^k)^2
  let A := ENNReal.ofReal (X * ρ^4) * rootedTreeExpWeight u (Finset.univ : Finset (Fin 4))
  have hx : 0 ≤ X := by dsimp [X]; positivity
  have hrepr (S : Finset (Fin (2 * taylorJetDim N))) :
      ‖(monomialBasis (taylorJetDim N)).repr W S‖ ≤ ∑ j, if T j = S then X else 0 := by
    simp only [W, Y, hQ, Finset.smul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Module.Basis.coord_apply, coord_siteScaleBy, map_smul, map_smul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with h
    · subst S
      simp only [hscale, smul_eq_mul, norm_mul, norm_pow, norm_div, Complex.norm_real,
        Complex.norm_natCast, Real.norm_eq_abs, abs_inv, abs_of_nonneg
          (by positivity : 0 ≤ (2 : ℝ)^k),
        mul_one]
      have hsign : ‖(((sg j : ℤ) : ℂ))‖ = 1 := by
        rcases Int.units_eq_one_or (sg j) with e | e <;> simp [e]
      simp only [hsign, mul_one, X, div_eq_mul_inv]
      ring_nf
      rw [sq_abs]
      apply le_of_eq
      ring
    · simp
  have hsum (S : {S : Finset (Fin (2 * taylorJetDim N)) // g ∈ S}) :
      ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).repr W S.1‖ * ρ ^ S.1.card) *
        ENNReal.ofReal (referenceUV_steinerWeight κ (S.1.image pos)) * rootedTreeExpWeight u S.1 ≤
        ∑ j, if T j = S.1 then A else 0 := by
    calc
      _ ≤ ENNReal.ofReal ((∑ j, if T j = S.1 then X else 0) * ρ ^ S.1.card) *
        ENNReal.ofReal (referenceUV_steinerWeight κ (S.1.image pos)) * rootedTreeExpWeight u S.1 :=
        mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (hrepr S.1) (pow_nonneg hρ _))) le_rfl) le_rfl
      _ = _ := by
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun j _ =>
          mul_nonneg (by split_ifs <;> positivity) (pow_nonneg hρ _)), Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with h
        · rw [← h, hTcard, hone, ENNReal.ofReal_one, mul_one]
          simp [A, rootedTreeExpWeight, hTcard]
        · simp
  change (∑' S : {S : Finset (Fin (2 * taylorJetDim N)) // g ∈ S}, _) ≤ A
  rw [tsum_fintype]
  calc
    _ ≤ ∑ S : {S : Finset (Fin (2 * taylorJetDim N)) // g ∈ S}, ∑ j, if T j = S.1 then A else 0 :=
      Finset.sum_le_sum fun S _ => hsum S
    _ = ∑ j, ∑ S : {S : Finset (Fin (2 * taylorJetDim N)) // g ∈ S}, if T j = S.1 then A else 0 :=
      Finset.sum_comm
    _ = ∑ j, if g ∈ T j then A else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hg
      · rw [Finset.sum_eq_single ⟨T j, hg⟩]
        · simp
        · intro S _ hS
          exact ite_eq_right_iff.mpr fun h => absurd (Subtype.ext h.symm) hS
        · simp
      · exact Finset.sum_eq_zero fun S _ => ite_eq_right_iff.mpr fun h => absurd (h ▸ S.2) hg
    _ ≤ A := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have huni : (Finset.univ.filter fun j => g ∈ T j).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro j hj j' hj'
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).2
        obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj').2
        have he := congrArg genSite (hi.trans hi'.symm)
        simp only [genSite_taylorQuarticLeg] at he
        exact congrArg (fun s : TaylorJetSite N => s.1.1) ((taylorJetEquiv N).injective he)
      exact (mul_le_mul' (by exact_mod_cast huni) le_rfl).trans_eq (one_mul A)

/-- The complete linear trim removes the prescribed on-site quartic,
with the ordering sign from the exterior basis included. -/
theorem taylorTrimLinear_taylorJetQuartic_eq_zero (c0 L : ℝ) (N k : ℕ) :
    taylorTrimLinear c0 L k false (taylorJetQuartic N) = 0 := by
  classical
  rw [taylorJetQuartic, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  let T := Finset.univ.image (taylorQuarticLeg N j)
  have hcard : T.card = 4 := by
    rw [show T = Finset.univ.image (taylorQuarticLeg N j) from rfl,
      Finset.card_image_of_injective _ (taylorQuarticLeg_injective N j)]
    simp
  obtain ⟨s, hs⟩ := prod_ι_single_eq_sign_smul T 4 hcard (taylorQuarticLeg N j)
    (taylorQuarticLeg_injective N j)
    (fun i => Finset.mem_image_of_mem (taylorQuarticLeg N j) (Finset.mem_univ i))
  simp only [taylorQuarticLeg_word]
  rw [hs, map_smul, taylorTrimLinear, Module.Basis.constr_basis]
  simp only [Bool.false_eq_true, ite_false]
  have hsite (v : TaylorTrimLeg N) (hv : v ∈ taylorTrimBasisWord T) :
      v.point = j ∧ v.order = (0, 0) := by
    rw [taylorTrimBasisWord, List.mem_ofFn] at hv
    obtain ⟨i, rfl⟩ := hv
    have hi := T.orderEmbOfFin_mem rfl i
    obtain ⟨ℓ, _, hℓ⟩ := Finset.mem_image.mp hi
    simp only [TaylorTrimLeg.point, TaylorTrimLeg.order, ← hℓ, genSite_taylorQuarticLeg,
      Equiv.symm_apply_apply, true_and]
    rfl
  have hlen : (taylorTrimBasisWord T).length = 4 := by simpa [taylorTrimBasisWord] using hcard
  obtain ⟨a, b, d, e, hw⟩ := List.length_eq_four.mp hlen
  have ha := hsite a (by simp [hw])
  have hb := hsite b (by simp [hw])
  have hd := hsite d (by simp [hw])
  have he := hsite e (by simp [hw])
  rw [hw, taylorTrimWord_quartic_onsite c0 L k a b d e
    (hb.1.trans ha.1.symm) (hd.1.trans ha.1.symm) (he.1.trans ha.1.symm)
    ha.2 hb.2 hd.2 he.2, smul_zero]

end TiltedIsing.Impl.Reference.GMT20Parameters
