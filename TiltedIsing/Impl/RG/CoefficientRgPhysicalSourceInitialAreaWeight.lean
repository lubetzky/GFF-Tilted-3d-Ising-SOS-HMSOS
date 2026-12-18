-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredSpatial
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialOrderedMoment
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointDiameter
import Mathlib.Tactic

/-! # The anchored contraction weight on a marked first-step support -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal

/-- The diameter weight of the physical contraction can be paid by the
tree weight on the original marked support. The root occurrence is
included even when the field tuple is empty (Theorem 5.13 [`thm:bulk-first-step`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceAnchoredAreaWeight_le_of_occurrenceSupport
    {n : ℕ} (v : Fin n → FieldOccurrence) (u : FieldOccurrence)
    {S : Finset FieldOccurrence} (hu : u ∈ S) (hv : ∀ i, v i ∈ S)
    {κ s b : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hb : κ * Real.sqrt s ≤ b) :
    sourceAnchoredAreaWeight κ s u.2 (fun i => (v i).2) ≤
      (s ^ 2)⁻¹ * Real.exp (b * anchoredTreeLength S) := by
  let w : Fin (n + 1) → FieldOccurrence := Fin.cons u v
  let L := anchoredTreeLength S
  have hw (i : Fin (n + 1)) : w i ∈ S := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [w] using hu
    · simpa [w] using hv j
  have hL : 0 ≤ L := (Real.sqrt_nonneg _).trans
    (initialEndpoint_stretchedDistance_le_support S u u hu hu)
  let z (i : Fin (n + 1)) := (w i).2
  have hfin : ∀ i j, ‖rgIntegerDisplacement (z i - z j)‖ ≤ L ^ 2 := by
    intro i j
    let δ := firstTreeOccurrencePosition (w i) - firstTreeOccurrencePosition (w j)
    have hdist : Real.sqrt ‖δ‖ ≤ L :=
      initialEndpoint_stretchedDistance_le_support S (w i) (w j) (hw i) (hw j)
    have hδ : ‖δ‖ ≤ L ^ 2 := by
      rw [← Real.sq_sqrt (norm_nonneg δ)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist _
    apply le_trans _ hδ
    rw [Prod.norm_def]
    have hδre : (rgIntegerDisplacement (z i - z j)).1 = δ.re := by
      simp [δ, z, rgIntegerDisplacement, firstTreeOccurrencePosition]
    have hδim : (rgIntegerDisplacement (z i - z j)).2 = δ.im := by
      simp [δ, z, rgIntegerDisplacement, firstTreeOccurrencePosition]
    rw [hδre, hδim, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (Complex.abs_re_le_norm δ) (Complex.abs_im_le_norm δ)
  have hd : (jetPositionDiameter z : ℝ) ≤ L ^ 2 := by
    have hle : jetPositionDiameter z ≤ Real.toNNReal (L ^ 2) := by
      unfold jetPositionDiameter
      exact Finset.sup_le fun ij _ => by
        change ‖rgIntegerDisplacement (z ij.1 - z ij.2)‖₊ ≤ Real.toNNReal (L ^ 2)
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (sq_nonneg L)]
        exact hfin ij.1 ij.2
    simpa only [Real.coe_toNNReal _ (sq_nonneg L)] using NNReal.coe_le_coe.mpr hle
  have he : Fin.cons u.2 (fun i => (v i).2) = z := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [z, w]
  rw [sourceAnchoredAreaWeight, he, jetPositionWeight]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg s))
  apply Real.exp_le_exp.mpr
  rw [Real.sqrt_mul hs]
  calc
    _ ≤ κ * Real.sqrt s * L := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hκ
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      simpa only [Real.sqrt_sq hL] using Real.sqrt_le_sqrt hd
    _ ≤ b * L := mul_le_mul_of_nonneg_right hb hL

/-- Negating every position preserves the spatial weight. -/
theorem jetPositionWeight_reflect (κ s : ℝ) {n : ℕ} (x : Fin n → ℤ × ℤ) :
    jetPositionWeight κ s (fun i => -x i) = jetPositionWeight κ s x := by
  have hdiam : jetPositionDiameter (fun i => -x i) = jetPositionDiameter x := by
    unfold jetPositionDiameter
    congr 1
    funext ij
    rw [neg_sub_neg]
    have hneg : rgIntegerDisplacement (x ij.2 - x ij.1) =
        -rgIntegerDisplacement (x ij.1 - x ij.2) := by
      rw [← neg_sub]
      simp [rgIntegerDisplacement]
    rw [hneg, nnnorm_neg]
  rw [jetPositionWeight, hdiam]
  rfl

/-- Reflecting the marked origin and the external positions preserves the
anchored spatial weight used by the one-edge estimates. -/
theorem sourceAnchoredAreaWeight_reflect (κ s : ℝ) {n : ℕ}
    (u : ℤ × ℤ) (x : Fin n → ℤ × ℤ) :
    sourceAnchoredAreaWeight κ s (-u) (fun i => -x i) = sourceAnchoredAreaWeight κ s u x := by
  have hcons : Fin.cons (α := fun _ => ℤ × ℤ) (-u) (fun i => -x i) = fun i => -((Fin.cons (α := fun _ => ℤ × ℤ) u x) i) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  simp only [sourceAnchoredAreaWeight, hcons, jetPositionWeight_reflect]

/-- The physical raw first-step derivative has bounded anchored area
mass on the common one-edge disc, in the weight used by the marked
Gaussian contraction. The scale factor is the one from the area weight,
and the degree factor retains the number of ordered presentations
(eq. (5.10) [`eq:source-marked-norm`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgFirstStepSourceField_singleEdgeAnchoredMass_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a b c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    {η κ s : ℝ} (hη : 0 < η) (hmargin : b.val + η ≤ a.val)
    (hκ : 0 ≤ κ) (hs : 0 < s) (hb : κ * Real.sqrt s ≤ b.val)
    (p : Fin 2 → ℝ × ℝ) (e : CoefficientRgEdge) (n : ℕ) :
    let u := firstTreePlanarOccurrence (blackVertex e.1)
    ∃ P : (Fin n → Fin 4) → (Fin n → ℤ × ℤ) → ℝ,
      (∀ α x, 0 ≤ P α x) ∧
      (∀ α x t, t ∈ Metric.ball (0 : ℂ) ((ρ : ℝ) / 2) →
        sourceAnchoredAreaWeight κ s (-u.2) x *
          ‖deriv (fun z : ℂ => coefficientRgFirstStepSourceField (F := {e}) w p
            (fun _ => z) n (fun i => (α i, JetMultiIndex.zero)) x) t‖ ≤ P α x) ∧
      (∑' α : Fin n → Fin 4, ∑' x : Fin n → ℤ × ℤ, ENNReal.ofReal (P α x)) ≤
        ENNReal.ofReal ((s ^ 2)⁻¹ / c.val ^ n) *
          (((2 : ℝ≥0∞) ^ n * (n.factorial : ℝ≥0∞)) *
            (ENNReal.ofReal (2 / (ρ : ℝ)) * firstBulkSourceMarkedNorm w a c ρ)) := by
  intro u
  obtain ⟨M, hM, hderiv, hmass⟩ :=
    coefficientRgFirstStepSourceField_singleEdgeOrderedMoment_of_markedNorm w a b c ρ hρ h
      0 hη hmargin p e n
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at hmass
  let C := (s ^ 2)⁻¹ / c.val ^ n
  have hC : 0 ≤ C := div_nonneg (inv_nonneg.mpr (sq_nonneg s)) (pow_nonneg c.property.le _)
  let B (S : Finset FieldOccurrence) :=
    M S * c.val ^ S.card *
      Real.exp (b.val * anchoredTreeLength (firstBulkSourceMarkedSupport S (Finsupp.single e 1)))
  let P (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) :=
    let v := initialEndpoint_originalTuple α (fun i => -x i)
    if Function.Injective v then C * B (Finset.univ.image v) else 0
  refine ⟨P, ?_, ?_, ?_⟩
  · intro α x
    dsimp only [P]
    split_ifs
    · exact mul_nonneg hC (mul_nonneg (mul_nonneg (hM _)
        (pow_nonneg c.property.le _)) (Real.exp_pos _).le)
    · exact le_rfl
  · intro α x t ht
    let v := initialEndpoint_originalTuple α (fun i => -x i)
    let S := Finset.univ.image v
    let T := firstBulkSourceMarkedSupport S (Finsupp.single e 1)
    let D := ‖deriv (fun z : ℂ => coefficientRgFirstStepSourceField (F := {e}) w p
      (fun _ => z) n (fun i => (α i, JetMultiIndex.zero)) x) t‖
    have hD : D ≤ if Function.Injective v then M S else 0 :=
      hderiv (fun i => (α i, JetMultiIndex.zero)) x t ht
    change sourceAnchoredAreaWeight κ s (-u.2) x * D ≤ if Function.Injective v then C * B S else 0
    by_cases hi : Function.Injective v
    · have hcard : S.card = n := by simp [S, Finset.card_image_of_injective _ hi]
      have hu : u ∈ T := (mem_firstBulkSourceMarkedSupport _ _ _).mpr
        (Or.inr ⟨e, by simp, by simp [u, firstBulkSourceEdgeOccurrences]⟩)
      have hv (i) : v i ∈ T := (mem_firstBulkSourceMarkedSupport _ _ _).mpr
        (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      have hw : sourceAnchoredAreaWeight κ s (-u.2) x ≤
          (s ^ 2)⁻¹ * Real.exp (b.val * anchoredTreeLength T) :=
        calc
          _ = sourceAnchoredAreaWeight κ s u.2 (fun i => -x i) := by
            simpa only [neg_neg] using sourceAnchoredAreaWeight_reflect κ s u.2 (fun i => -x i)
          _ ≤ _ := sourceAnchoredAreaWeight_le_of_occurrenceSupport v u hu hv hκ hs.le hb
      rw [ite_eq_left hi]
      change _ ≤ C * (M S * c.val ^ S.card * Real.exp (b.val * anchoredTreeLength T))
      rw [hcard]
      refine (mul_le_mul hw (by simpa only [ite_eq_left hi] using hD)
        (norm_nonneg _) (by positivity)).trans_eq ?_
      unfold C
      field_simp [c.property.ne']
    · have hz : D = 0 := le_antisymm (by simpa only [ite_eq_right hi] using hD) (norm_nonneg _)
      simp only [ite_eq_right hi, hz, mul_zero, le_rfl]
  · refine le_trans ?_ (mul_le_mul' le_rfl hmass)
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro α
    conv_rhs => rw [← (Equiv.neg (Fin n → ℤ × ℤ)).tsum_eq]
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro x
    let v := initialEndpoint_originalTuple α (fun i => -x i)
    let S := Finset.univ.image v
    change ENNReal.ofReal (P α x) ≤ ENNReal.ofReal C *
      (if Function.Injective v then ENNReal.ofReal (B S) else 0)
    by_cases hi : Function.Injective v
    · simp only [P, ← ENNReal.ofReal_mul hC, ite_eq_left hi, v, S, le_rfl]
    · simp only [P, ite_eq_right hi, ENNReal.ofReal_zero, mul_zero, le_rfl, v]

end TiltedIsing.Impl.RG
