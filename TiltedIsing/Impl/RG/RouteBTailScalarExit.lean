-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBTailPeriod

/-! # The ordered scalar normalization in the Route B tail -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- Ordered tests and the common signed-read prefactor on the original
chronological scalar cutoff. The prefactor occurs once, outside the
rooted histories at all chronological switches. -/
theorem packet9_tailExitMass_le_weightedRooted
    {G : KernelChart} {m : ℕ} (P Y : Item5PrescribedExpansion G)
    (j : ℕ) (F : Item5Cutoff) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (lam : ℝ) {κ τ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) :
    let z := ((m + 1).factorial : ℂ) * (((lam ^ (m + 1))⁻¹ : ℝ) : ℂ)
    let R := fun (e : Fin (m + 1) → CoefficientRgEdge) =>
      Item5Observation.addressChronological P.toPrimitive Y.toPrimitive j
        (.scalar (e 0, List.ofFn (e ∘ Fin.succ)))
    let row : Option (Fin (j + 1)) → (e : PosWord) → Item5VacuumRootAddress (e.1 :: e.2) → ENNReal
      | none => Item5Observation.weightedVacuumRow P.toPrimitive
          (P.toPrimitive.replaceBefore Y.toPrimitive 0) j F κ τ false ∅
      | some t => Item5Observation.weightedVacuumRow
          (P.toPrimitive.replaceBefore Y.toPrimitive t.val)
          (P.toPrimitive.replaceBefore Y.toPrimitive (t.val + 1)) j F κ τ false ∅
    (∑' e, ‖z * ∏ i, A i (e i)‖ₑ * ∑ v ∈ (R e).select F, ‖(R e).coefficient v‖ₑ) ≤
      ‖z‖ₑ * ∑ t, ∑' r : ℕ, ∑' d : SourceRGVacuumColorDatum (r + 1), ∑' u : Pt,
        ∑' v : Item5VacuumRootedLabel d m,
          let out := (item5VacuumRootedLabelEquiv d u).symm v
          (∏ i, ‖A i (out.1.val i)‖ₑ) *
            row t (item5VacuumPinnedWord out.1) ⟨⟨r, d⟩, out.2⟩ := by
  intro z R row
  let test (e : PosWord) := ∏ i, ‖A i ((e.1 :: e.2).getD i.val (0, 0))‖ₑ
  let word (e : Fin (m + 1) → CoefficientRgEdge) := (e 0, List.ofFn (e ∘ Fin.succ))
  have htest (e : Fin (m + 1) → CoefficientRgEdge) : test (word e) = ∏ i, ‖A i (e i)‖ₑ := by
    have hw : (word e).1 :: (word e).2 = List.ofFn e := (List.ofFn_succ (f := e)).symm
    unfold test
    rw [hw]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem _ _ (show i.val < (List.ofFn e).length by
      simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]
  have hpinned {u : Pt} (p : Item5PinnedSources m u) :
      test (item5VacuumPinnedWord p) = ∏ i, ‖A i (p.val i)‖ₑ := htest p.val
  have h := packet9_testedChronologicalScalarMass_le_weightedRooted
    P.toPrimitive Y.toPrimitive j m F test hκ hτ
  change (∑' e, test (word e) * ∑ v ∈ (R e).select F, ‖(R e).coefficient v‖ₑ) ≤ _ at h
  have hz (e : Fin (m + 1) → CoefficientRgEdge) :
      ‖z * ∏ i, A i (e i)‖ₑ = ‖z‖ₑ * test (word e) := by
    rw [enorm_mul, htest]
    congr 1
    simp_rw [← ofReal_norm]
    rw [Complex.norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
  simp_rw [hz, mul_assoc]
  rw [ENNReal.tsum_mul_left]
  apply mul_le_mul_right
  simp only [hpinned] at h
  refine h.trans_eq ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  cases t <;> rfl

end TiltedIsing.Impl.RG.Weak51
end
