-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTrim
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorShellCovariance
public import TiltedIsing.Impl.RG.ShortMemoryExponents
import Mathlib.Tactic

/-! # Taylor subtraction on on-site and high-degree words

The subtraction kills the prescribed coincident quartic and leaves
higher-degree words unchanged. These are the two exact carry identities
needed before estimating the remaining low-degree coefficients.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG SiteCluster

variable (c0 L : ℝ) (k : ℕ) {N : ℕ}

/-- A coincident displacement gives a zero first Taylor replacement. -/
theorem taylorTrimFirstDifference_eq_zero_of_point_eq (a b : TaylorTrimLeg N)
    (h : b.point = a.point) :
    taylorTrimFirstDifference c0 L k a b = 0 := by
  have hd : a.displacement L b = 0 := by simp [TaylorTrimLeg.displacement, h]
  have hnear : nearestTaylorDisplacement L (0 : ℝ × ℝ) = 0 := by
    simp [nearestTaylorDisplacement, nearestTaylorPeriod]
  simp [taylorTrimFirstDifference, hd, hnear, firstTaylorJetField, directionalJetOne]

/-- An on-site quartic of value fields is removed exactly by the signed trim. -/
theorem taylorTrimWord_quartic_onsite (a b d e : TaylorTrimLeg N)
    (hb : b.point = a.point) (hd : d.point = a.point) (he : e.point = a.point)
    (ha₀ : a.order = (0, 0)) (hb₀ : b.order = (0, 0))
    (hd₀ : d.order = (0, 0)) (he₀ : e.order = (0, 0)) :
    (taylorTrimWord c0 L k [a, b, d, e]).2 = 0 := by
  simp [taylorTrimWord, ha₀, hb₀, hd₀, he₀,
    taylorTrimFirstDifference_eq_zero_of_point_eq c0 L k a b hb,
    taylorTrimFirstDifference_eq_zero_of_point_eq c0 L k a d hd,
    taylorTrimFirstDifference_eq_zero_of_point_eq c0 L k a e he]

/-- The Taylor rule has no local part on words of degree greater than four. -/
theorem taylorTrimWord_eq_of_four_lt_length (word : List (TaylorTrimLeg N)) (h : 4 < word.length) :
    taylorTrimWord c0 L k word = (0, (word.map TaylorTrimLeg.field).prod) := by
  match word with
  | _ :: _ :: _ :: _ :: _ :: _ => rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp at h

private theorem taylorJetDegree_coordinateOrder (axis : Bool) :
    taylorJetDegree (taylorCoordinateOrder axis) = 1 := by
  cases axis <;> decide

/-- Taylor trimming acts by the identity on words already satisfying
the irrelevant derivative-order threshold. -/
theorem taylorTrimWord_eq_of_irrelevant (word : List (TaylorTrimLeg N))
    (he : Even word.length) (h2 : 2 ≤ word.length)
    (hr : shortMemoryLocalizationGain word.length ≤
      (word.map fun a => taylorJetDegree a.order).sum) :
    taylorTrimWord c0 L k word = (0, (word.map TaylorTrimLeg.field).prod) := by
  by_cases h4 : 4 < word.length
  · exact taylorTrimWord_eq_of_four_lt_length c0 L k word h4
  obtain h | h : word.length = 2 ∨ word.length = 4 := by
    obtain ⟨m, hm⟩ := he
    omega
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp h
    have horder : 2 ≤ taylorJetDegree a.order + taylorJetDegree b.order := by
      simpa [shortMemoryLocalizationGain] using hr
    have hzero : taylorJetDegree (0, 0) = 0 := rfl
    simp only [taylorTrimWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    split_ifs with h₂ h₁ hₓ hᵧ
    · simp [h₂.1, h₂.2, hzero] at horder
    · rcases h₁.2 with hx | hy
      · simp [h₁.1, hx, hzero, taylorJetDegree_coordinateOrder] at horder
      · simp [h₁.1, hy, hzero, taylorJetDegree_coordinateOrder] at horder
    · simp [hₓ.1, hₓ.2, hzero, taylorJetDegree_coordinateOrder] at horder
    · simp [hᵧ.1, hᵧ.2, hzero, taylorJetDegree_coordinateOrder] at horder
    · rfl
  · obtain ⟨a, b, d, e, rfl⟩ := List.length_eq_four.mp h
    have hzero : taylorJetDegree (0, 0) = 0 := rfl
    simp only [taylorTrimWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    split_ifs with h
    · simp [shortMemoryLocalizationGain, h.1, h.2.1, h.2.2.1, h.2.2.2, hzero] at hr
    · simp only [mul_assoc]

private theorem taylorTrimBasisWord_sum_degree (S : Finset (Fin (2 * taylorJetDim N))) :
    ((taylorTrimBasisWord S).map fun a => taylorJetDegree a.order).sum =
      ∑ g ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite g)).2 := by
  rw [taylorTrimBasisWord, List.map_ofFn, List.sum_ofFn]
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ S rfl, Finset.sum_map]
  rfl

/-- The complete linear Taylor trim is the identity on an irrelevant
representative. This gives the exact uncontracted term of the shell step. -/
theorem taylorTrimLinear_eq_self_of_irrelevant (Y : Algebra (taylorJetDim N))
    (hY : ∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 →
      Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
        ∑ g ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite g)).2) :
    taylorTrimLinear c0 L k false Y = Y := by
  let b := monomialBasis (taylorJetDim N)
  have hsum := b.sum_repr Y
  rw [← hsum, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : b.repr Y S = 0
  · simp [h]
  · obtain ⟨he, h2, hr⟩ := hY S h
    have hlen : (taylorTrimBasisWord S).length = S.card := by simp [taylorTrimBasisWord]
    have hw := taylorTrimWord_eq_of_irrelevant c0 L k (taylorTrimBasisWord S)
      (hlen.symm ▸ he) (hlen.symm ▸ h2)
      (by simpa only [hlen, taylorTrimBasisWord_sum_degree] using hr)
    rw [map_smul, show b S = monomialBasis (taylorJetDim N) S from rfl,
      taylorTrimLinear, Module.Basis.constr_basis, hw]
    simp [b, taylorTrimBasisWord_prod]

end TiltedIsing.Impl.Reference.GMT20Parameters
