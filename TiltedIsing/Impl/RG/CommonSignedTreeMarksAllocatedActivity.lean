-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksAllocationFactor
import TiltedIsing.Impl.RG.FirstTreesPatternFubini

/-! # Absolute summation over allocated source multiplicities -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped BigOperators ENNReal

/-- Summing owner-labelled slots with the exact multiplicity factorial
gives the sum over child multiplicities, even when the weight couples
the child supports. -/
theorem tsum_allocated_multiplicities {A : Type*} [DecidableEq A] (s : ℕ)
    (weight : (Fin s → A →₀ ℕ) → ℝ≥0∞) :
    (∑' (m : ℕ) (w : Fin m → Fin s × A),
      let μ := (↑(List.ofFn w) : Multiset (Fin s × A)).toFinsupp
      ENNReal.ofReal ((∏ v ∈ μ.support, ((μ v).factorial : ℝ)) / (m.factorial : ℝ)) *
        weight (fun i => μ.curry i)) =
      ∑' ν, weight ν := by
  classical
  let f (μ : (Fin s × A) →₀ ℕ) := weight (fun i => μ.curry i)
  have regroup :
      (∑' (m : ℕ) (w : Fin m → Fin s × A),
        let μ := (↑(List.ofFn w) : Multiset (Fin s × A)).toFinsupp
        ENNReal.ofReal ((∏ v ∈ μ.support, ((μ v).factorial : ℝ)) / (m.factorial : ℝ)) * f μ) =
        ∑' (m : ℕ) (μ : (Fin s × A) →₀ ℕ),
          if μ.sum (fun _ k => k) = m then f μ else 0 :=
    tsum_congr (fun m : ℕ => tsum_sourceMultiplicity_factorial m f)
  change (∑' (m : ℕ) (w : Fin m → Fin s × A),
    let μ := (↑(List.ofFn w) : Multiset (Fin s × A)).toFinsupp
    ENNReal.ofReal ((∏ v ∈ μ.support, ((μ v).factorial : ℝ)) / (m.factorial : ℝ)) * f μ) = _
  rw [regroup, ENNReal.tsum_comm]
  have hdegree (μ : (Fin s × A) →₀ ℕ) :
      (∑' m : ℕ, if μ.sum (fun _ k => k) = m then f μ else 0) = f μ := by
    rw [tsum_eq_single (μ.sum fun _ k => k)]
    · simp
    · intro m hm
      simp [Ne.symm hm]
  simp_rw [hdegree]
  let E : (Σ _ : Fin s, A) ≃ Fin s × A := Equiv.sigmaEquivProd _ _
  let C : ((Fin s × A) →₀ ℕ) ≃ (Fin s → A →₀ ℕ) :=
    (Finsupp.domCongr E.symm).toEquiv.trans Finsupp.sigmaFinsuppEquivPiFinsupp
  have hC (μ : (Fin s × A) →₀ ℕ) (i : Fin s) : C μ i = μ.curry i := by
    ext a
    simp [C, E, Finsupp.sigmaFinsuppEquivPiFinsupp_apply, Finsupp.curry_apply]
  refine (tsum_congr fun μ => ?_).trans (C.tsum_eq weight)
  exact congrArg weight (funext fun i => (hC μ i).symm)

/-- Apply the multiplicity sum on the actual ordered-word allocation
carrier of the correction, before summing the Wick histories. -/
theorem tsum_allocated_word_multiplicities (s : ℕ)
    (weight : (Fin s → FirstBulkSourceMultiIndex) → ℝ≥0∞) :
    (∑' (l : Packet3.SourceWord) (owner : Fin l.length → Fin s),
      ENNReal.ofReal ‖(Packet3.sourceAllocationFactor owner : ℂ) *
        (∏ i, sourceWordFactor (Packet3.subword l owner i).get)‖ *
        weight (fun i => counts (Packet3.subword l owner i).get)) =
      ∑' ν, weight ν := by
  classical
  let inputRow (l : Packet3.SourceWord) :=
    ∑' owner : Fin l.length → Fin s,
      ENNReal.ofReal ‖(Packet3.sourceAllocationFactor owner : ℂ) *
        (∏ i, sourceWordFactor (Packet3.subword l owner i).get)‖ *
        weight (fun i => counts (Packet3.subword l owner i).get)
  change (∑' l, inputRow l) = _
  rw [← List.equivSigmaTuple.symm.tsum_eq inputRow]
  change (∑' v : Σ m : ℕ, Fin m → CoefficientRgEdge, inputRow (List.ofFn v.2)) = _
  rw [ENNReal.tsum_sigma (fun m (e : Fin m → CoefficientRgEdge) => inputRow (List.ofFn e))]
  refine (tsum_congr fun m => ?_).trans (tsum_allocated_multiplicities s weight)
  let row (w : Fin m → Fin s × CoefficientRgEdge) :=
    let μ := (↑(List.ofFn w) : Multiset (Fin s × CoefficientRgEdge)).toFinsupp
    ENNReal.ofReal ((∏ b ∈ μ.support, ((μ b).factorial : ℝ)) / (m.factorial : ℝ)) *
      weight (fun i => μ.curry i)
  rw [← ENNReal.tsum_fiberwise row (fun w k => (w k).2)]
  apply tsum_congr
  intro e
  let l := List.ofFn e
  change (∑' owner : Fin l.length → Fin s, _) =
    ∑' w : {w : Fin m → Fin s × CoefficientRgEdge // (fun k => (w k).2) = e}, row w.val
  let E : (Fin l.length → Fin s) ≃ {w : Fin m → Fin s × CoefficientRgEdge //
      (fun k => (w k).2) = e} :=
    { toFun := fun owner => ⟨fun k => (owner (Fin.cast List.length_ofFn.symm k), e k), rfl⟩
      invFun := fun w k => (w.val (Fin.cast List.length_ofFn k)).1
      left_inv := fun _ => by funext k; simp
      right_inv := fun w => by
        apply Subtype.ext
        funext k
        exact Prod.ext (by simp) (congrFun w.property k).symm }
  rw [← E.tsum_eq]
  apply tsum_congr
  intro owner
  have hWord : (fun k : Fin l.length => (owner k, l.get k)) =
        fun k => ((E owner).val (Fin.cast List.length_ofFn k)) := by
    funext k
    simp [E, l]
    exact congrArg e (Fin.ext rfl)
  have hList : (List.ofFn fun k : Fin l.length => (owner k, l.get k)) =
        List.ofFn (E owner).val := by
    rw [hWord, List.ofFn_congr (m := l.length) (n := m) List.length_ofFn]
    simp
  have hlen : l.length = m := List.length_ofFn
  have hFactor := sourceAllocationFactor_mul_prod_wordFactor l owner
  dsimp only at hFactor
  rw [hList] at hFactor
  simp only [hlen] at hFactor
  have hCounts (i : Fin s) := counts_subword_eq_curry l owner i
  simp only [hList] at hCounts
  change ENNReal.ofReal ‖(Packet3.sourceAllocationFactor owner : ℂ) *
    (∏ i, sourceWordFactor (Packet3.subword l owner i).get)‖ *
      (weight (fun i => counts (Packet3.subword l owner i).get)) = row (E owner).val
  rw [hFactor]
  simp only [row, hCounts, norm_div, norm_prod, Complex.norm_natCast]

/-- Product weights split into independent sums over the child
multiplicities. -/
theorem tsum_allocated_multiplicity_product {A : Type*} [DecidableEq A] (s : ℕ)
    (activity : Fin s → (A →₀ ℕ) → ℝ≥0∞) :
    (∑' (m : ℕ) (w : Fin m → Fin s × A),
      let μ := (↑(List.ofFn w) : Multiset (Fin s × A)).toFinsupp
      ENNReal.ofReal ((∏ v ∈ μ.support, ((μ v).factorial : ℝ)) / (m.factorial : ℝ)) *
        ∏ i, activity i (μ.curry i)) =
      ∏ i, ∑' ν, activity i ν :=
  (tsum_allocated_multiplicities s (fun ν => ∏ i, activity i (ν i))).trans
    (firstTreePiProduct_tsum s (fun _ => A →₀ ℕ) activity)

/-- Independent child activities on the actual source allocations. -/
theorem tsum_allocated_word_activity (s : ℕ)
    (activity : Fin s → FirstBulkSourceMultiIndex → ℝ≥0∞) :
    (∑' (l : Packet3.SourceWord) (owner : Fin l.length → Fin s),
      ENNReal.ofReal ‖(Packet3.sourceAllocationFactor owner : ℂ) *
        (∏ i, sourceWordFactor (Packet3.subword l owner i).get)‖ *
        ∏ i, activity i (counts (Packet3.subword l owner i).get)) =
      ∏ i, ∑' ν, activity i ν :=
  (tsum_allocated_word_multiplicities s (fun ν => ∏ i, activity i (ν i))).trans
    (firstTreePiProduct_tsum s (fun _ => FirstBulkSourceMultiIndex) activity)

end TiltedIsing.Impl.RG.P188

