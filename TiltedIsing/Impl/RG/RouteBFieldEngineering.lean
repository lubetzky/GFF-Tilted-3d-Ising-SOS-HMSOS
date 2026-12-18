-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedArityCount

public import TiltedIsing.Impl.RG.RouteBTestedCover

import TiltedIsing.Impl.RG.RouteBVacuumPinEngineering
import all TiltedIsing.Impl.RG.RouteBVacuumInheritedColor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceAllocationCount
import Mathlib.Tactic

/-! # Engineering of the tested positive-field colour count -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Converting the outgoing and incoming engineering weights to their
tested units cancels the position price of each sourced nonroot pivot.
The remaining scale loss is exactly the one used in the merger bound. -/
theorem packet9_fieldTested_engineeringRatio_eq {r m : ℕ}
    (owner : Fin (m + 1) → Fin (r + 1)) {s c₁ cΓ θ : ℝ}
    (hs : 0 < s) (h₁ : 0 < c₁) (hΓ : 0 < cΓ) :
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    let d := ((m + 1 : ℕ) : ℝ) - 2
    (s / 2) ^ (-d) *
      (∏ i, s ^ ((item5AllocationSlots owner i).length : ℝ)) /
      (∏ i, if i ∈ Set.range owner then s ^ 2 else 1) *
      (((cΓ / c₁) * s ^ 2) ^ ((1 - θ) * (p : ℝ))) =
      (2 : ℝ) ^ d * (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))) := by
  intro p d
  have hcount : (∑ i, ((item5AllocationSlots owner i).length : ℝ)) = (m + 1 : ℕ) := by
    rw [← Nat.cast_sum, Item5BranchPlacementLabel.allocationLength_sum]
  rw [← Real.rpow_sum_of_pos hs, hcount, packet9_vacuumSourceSquare_prod,
    Real.div_rpow hs.le (by norm_num), Real.mul_rpow (div_nonneg hΓ.le h₁.le) (sq_nonneg _)]
  let q := (1 - θ) * (p : ℝ)
  change (s ^ (-d) / (2 : ℝ) ^ (-d) * s ^ ((m + 1 : ℕ) : ℝ) / (s ^ 2) ^ (p + 1)) *
      ((cΓ / c₁) ^ q * (s ^ 2 : ℝ) ^ q) = _
  have hP : (s ^ 2) ^ (p + 1) = s ^ (2 * ((p + 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_mul hs.le, Real.rpow_two, Real.rpow_natCast]
  rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), div_inv_eq_mul,
    hP, ← Real.rpow_two s, ← Real.rpow_mul hs.le]
  have he :
      s ^ (-d) * s ^ ((m + 1 : ℕ) : ℝ) * s ^ (2 * q) / s ^ (2 * ((p + 1 : ℕ) : ℝ)) =
      s ^ (-(2 * θ * (p : ℝ))) := by
    rw [← Real.rpow_add hs, ← Real.rpow_add hs, ← Real.rpow_sub hs]
    congr 1
    dsimp [d, q]
    push_cast
    ring
  calc
    _ = (2 : ℝ) ^ d * (cΓ / c₁) ^ q *
        (s ^ (-d) * s ^ ((m + 1 : ℕ) : ℝ) * s ^ (2 * q) /
          s ^ (2 * ((p + 1 : ℕ) : ℝ))) := by ring
    _ = _ := by rw [he]

/-- The output conversion cancels the order-dependent factor of two
in the canonical allocation count, leaving a fixed factor of one quarter. -/
theorem packet9_fieldTested_allocationFactor_eq {r : ℕ} (word : SourceWord)
    (owner : Fin word.length → Fin r) :
    (2 : ℝ) ^ ((word.length : ℝ) - 2) * item5InheritedAllocationFactor word owner =
      1 / 4 * ((word.length.factorial : ℝ)⁻¹ *
        ∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) := by
  unfold item5InheritedAllocationFactor
  rw [Real.rpow_sub (by norm_num : 0 < (2 : ℝ)), Real.rpow_natCast, Real.rpow_two]
  have hp : 0 < (2 : ℝ) ^ word.length := by positivity
  field_simp [hp.ne']
  ring

/-- In the tested successor units, the fixed-colour Wick factor is the
canonical colour factor multiplied by the pin price. The exterior
degree and the original allocation factorials are kept throughout. -/
theorem packet9_fieldTested_colorFactor_eq {r m : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (first : CoefficientRgEdge) (rest : List CoefficientRgEdge)
    (hw : rest.length = m) (owner : Fin (m + 1) → Fin (r + 1))
    {b s c₁ cΓ θ : ℝ} (ζ : ℂ) (hb : 0 < b) (hs : 0 < s)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hζ : ζ ≠ 0) :
    let word := first :: rest
    let alloc := owner ∘ Fin.cast (congrArg (· + 1) hw : word.length = m + 1)
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    let n i := (d.family.words i).length
    let g i := if i ∈ Set.range owner then b ^ n i / (n i).factorial * s ^ ((n i : ℝ) / 2)
      else sineBranchDegreeWeight b s (n i)
    let A : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization d.family * ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let E := (d.external.factorial : ℝ)⁻¹ * (b ^ d.external / d.external.factorial *
      (s / 2) ^ (-engineeringDimension d.external (m + 1))) * ‖A‖
    let L := ∏ i : {i : Fin (r + 1) // i ≠ owner 0},
      if i.val ∈ Set.range owner then (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ else c₁ / s
    (s / 2) ^ (2 - ((m + 1 : ℕ) : ℝ)) * E * ((cΓ * s) ^ (d.pairs - r) * L) *
        (∏ i, ‖ζ⁻¹ ^ (n i / 2)‖ * (g i)⁻¹) =
      item5InheritedColorFactor d word alloc b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ *
        ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
          (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ)))) := by
  subst m
  intro word alloc p n g A E L
  have hv : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  let w i := sineBranchDegreeWeight b s (n i)
  let e i := s ^ ((item5AllocationSlots owner i).length : ℝ)
  let f i := if i ∈ Set.range owner then s ^ 2 else 1
  let C i := ‖ζ⁻¹ ^ (n i / 2)‖ * (w i)⁻¹
  let gain := ((cΓ / c₁) * s ^ 2) ^ ((1 - θ) * (p : ℝ))
  let G := (cΓ * s) ^ (d.pairs - r) * (c₁ / s) ^ r
  let out := (s / 2) ^ (-(((rest.length + 1 : ℕ) : ℝ) - 2))
  let pin := (2 : ℝ) ^ (((rest.length + 1 : ℕ) : ℝ) - 2) *
    (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ)))
  have hg (i) : g i = w i * f i := by
    by_cases hi : i ∈ Set.range owner
    · simp only [g, f, ite_eq_left hi, w, sineBranchDegreeWeight]
      have hscale : s ^ ((n i : ℝ) / 2) = s ^ ((n i : ℝ) / 2 - 2) * s ^ 2 := by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs]
        congr 1
        ring
      rw [hscale]
      ring
    · simp only [g, f, ite_eq_right hi, mul_one, w]
  have hgEng (i) : b ^ n i / (n i).factorial *
      s ^ (-engineeringDimension (n i) (item5AllocationSlots owner i).length) = w i * e i := by
    have heq : s ^ (-engineeringDimension (n i) (item5AllocationSlots owner i).length) =
        s ^ ((n i : ℝ) / 2 - 2) * e i := by
      unfold e engineeringDimension
      rw [← Real.rpow_add hs]
      congr 1
      ring
    rw [heq]
    unfold w sineBranchDegreeWeight
    ring
  have hsplit (p' : Fin (r + 1) → ℝ) :
      (∏ i, ‖ζ⁻¹ ^ (n i / 2)‖ * (w i * p' i)⁻¹) = (∏ i, C i) / (∏ i, p' i) := by
    rw [div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_inv_rev]
    unfold C
    ac_rfl
  have hcanonical : item5InheritedColorFactor d word alloc b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ =
      E * G * ((∏ i, C i) / (∏ i, e i)) := by
    have hnorm (x : ℝ) : ‖ζ‖ * (x / ‖ζ‖) = x := by
      rw [mul_comm, div_mul_cancel₀ _ hv.ne']
    have ha : alloc = owner := rfl
    rw [ha]
    unfold item5InheritedColorFactor
    dsimp only
    simp only [hnorm]
    change E * G * (∏ i, (b ^ n i / (n i).factorial *
      s ^ (-engineeringDimension (n i) (item5AllocationSlots owner i).length))⁻¹) *
      (∏ i, ‖ζ⁻¹ ^ (n i / 2)‖) = _
    simp_rw [hgEng]
    rw [mul_assoc (E * G), ← Finset.prod_mul_distrib]
    congr 1
    rw [← hsplit e]
    exact Finset.prod_congr rfl fun i _ => mul_comm _ _
  have hL : L = (c₁ / s) ^ r * gain := packet9_parentLineBudget_eq_of_pins owner h₁ hΓ hs
  have hscale : out * (∏ i, e i) / (∏ i, f i) * gain = pin :=
    packet9_fieldTested_engineeringRatio_eq owner (θ := θ) hs h₁ hΓ
  have he : (∏ i, e i) ≠ 0 :=
    (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos hs _).ne'
  have hf : (∏ i, f i) ≠ 0 :=
    (Finset.prod_pos fun i _ => by unfold f; split <;> positivity).ne'
  have hout : (s / 2) ^ (2 - ((rest.length + 1 : ℕ) : ℝ)) = out := by
    unfold out
    congr 1
    ring
  rw [hout, hcanonical, hL]
  simp_rw [hg]
  rw [hsplit f]
  change _ = E * G * ((∏ i, C i) / (∏ i, e i)) * pin
  rw [← hscale]
  unfold G
  field_simp [he, hf] <;> ring

/-- Reindex the actual sourced child labels by their canonical positive-field
colour degree. This uses all labels in the mask and keeps the same
ordered source tests. -/
theorem packet9_fieldTestedCoverMask_sum_eq
    {r m : ℕ} (d : JetKernelOneStepColorDatum r) (i : Fin r)
    (U : SourceWord → Raw) (A : Fin m → CoefficientRgEdge → ℂ) (κ b s : ℝ) :
    (∑ l, if d.mask i l then packet9TestedCoverLabelMass U A κ b s l else 0) =
      ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then packet9TestedCoverLabelMass U A κ b s l else 0 := by
  let E := Equiv.arrowCongr (finCongr (d.length i)) (Equiv.refl JetLeg)
  refine Fintype.sum_equiv E _ _ fun l => ?_
  have hm : d.mask i l ↔ jetKernelOneStepWordColorMask (d.color i) (E l) := by
    unfold JetKernelOneStepColorDatum.mask jetKernelOneStepWordColorMask
    constructor
    · intro h t
      simpa [E] using h (Fin.cast (d.length i).symm t)
    · intro h t
      simpa [E] using h (Fin.cast (d.length i) t)
  exact if_congr hm (testedCoverLabelMass_cast (d.length i) l U A κ b s) rfl

/-- When a child receives the entire word, there are no sourced
nonroot pivots. The full-order coefficient summed over allocations
is exactly one quarter, uniformly in the source order. -/
theorem packet9_fieldTested_fullAllocation_sum {r : ℕ}
    (first : CoefficientRgEdge) (rest : List CoefficientRgEdge) (k : Fin (r + 1))
    (s c₁ cΓ θ : ℝ) :
    let word := first :: rest
    let p (owner : Fin word.length → Fin (r + 1)) :=
      (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} =>
        i.val ∈ Set.range owner)).card
    (∑ owner : Fin word.length → Fin (r + 1),
      if (item5AllocationSlots owner k).length = word.length then
        ((2 : ℝ) ^ ((word.length : ℝ) - 2) * (cΓ / c₁) ^ ((1 - θ) * (p owner : ℝ)) *
          s ^ (-(2 * θ * (p owner : ℝ)))) * item5InheritedAllocationFactor word owner else 0) = 1 / 4 := by
  intro word p
  let f (owner : Fin word.length → Fin (r + 1)) :=
    if (subword word owner k).length = word.length then
      (word.length.factorial : ℝ)⁻¹ * ∏ i, ((subword word owner i).length.factorial : ℝ) else 0
  calc
    _ = ∑ owner, (1 / 4 : ℝ) * f owner := by
      refine Finset.sum_congr rfl fun owner _ => ?_
      have hlen (i) : (subword word owner i).length = (item5AllocationSlots owner i).length := by
        rw [item5_subword_eq_allocationSlots, List.length_map]
      by_cases hfull : (item5AllocationSlots owner k).length = word.length
      · have howner (j : Fin word.length) : owner j = k := by
          by_contra hj
          have hzero := Item5BranchPlacementLabel.allocationLength_eq_zero_of_full owner hfull hj
          have hmem := item5AllocationSlots_mem owner (owner j) ⟨j, rfl⟩
          exact (List.length_pos_of_mem hmem).ne' hzero
        have hp : p owner = 0 := by
          apply Finset.card_eq_zero.mpr
          apply Finset.eq_empty_of_forall_notMem
          intro v hv
          obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hv).2
          exact v.property (hj.symm.trans ((howner j).trans (howner 0).symm))
        simp only [f, hlen, hfull, hp, ite_true, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one]
        exact packet9_fieldTested_allocationFactor_eq word owner
      · simp only [f, hlen, hfull, ite_false, mul_zero]
    _ = _ := by
      rw [← Finset.mul_sum]
      change (1 / 4 : ℝ) * (∑ owner, f owner) = _
      rw [item5_sourceAllocationWeight_fullOrder_sum word k, mul_one]

end TiltedIsing.Impl.RG.Weak51
end
