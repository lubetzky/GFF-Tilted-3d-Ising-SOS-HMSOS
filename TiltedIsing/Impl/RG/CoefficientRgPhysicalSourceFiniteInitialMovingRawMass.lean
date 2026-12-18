-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingRawWeight
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesFermiSupport
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesFlavorCounting
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSupportCounting

/-! # Counting the centered raw first-step defect in the one-source norm -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal

/-- Ordered zero-jet first-step coefficients at the marked edge, with the
engineering, spatial and remainder weights of the running chart. -/
@[expose] noncomputable def torusFirstTrees_sourceRootedRawMass
    [LinearOrder FieldOccurrence]
    (E : TorusFirstTreesPlanarSourceEdge) (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (κ ρ s : ℝ) : ℝ≥0∞ :=
  let u := (firstTreePlanarOccurrence E.val.1).2
  ∑' k : ℕ, ∑' α : Fin (2*k+2) → Fin 4, ∑' x : Fin (2*k+2) → ℤ × ℤ,
    let i : SourceRGRawSourceIndex := ⟨k, (fun j => (α j, JetMultiIndex.zero)), x⟩
    ENNReal.ofReal (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i *
      ‖initialEndpoint_fermiKernel K p (2*k+2) α (fun j => x j + u)‖)

/-- The ordinary support mass pays the complete raw weighted sum.
The ordered multiplicity cancels the factorial and the two Fermi
choices per field are absorbed by `ρ ≤ 1/2`. The nonempty support
sector suffices because only positive even field degrees are present
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem torusFirstTrees_sourceRootedRawMass_le_of_supportMass
    [LinearOrder FieldOccurrence]
    (E : TorusFirstTreesPlanarSourceEdge) (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    {κ ρ s b : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hκ : 0 ≤ κ)
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1/2) (hb : κ * Real.sqrt s ≤ b) :
    let length (S : Finset FieldOccurrence) :=
      anchoredTreeLength (torusFirstTreesSourceOccurrenceSupport E ∪ S)
    torusFirstTrees_sourceRootedRawMass E K p κ ρ s ≤
      ∑' S : {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.Nonempty},
        ENNReal.ofReal (‖K S.val‖ * ((1 + 2*length S.val ^ 2) * Real.exp (b*length S.val))) := by
  intro length
  let u := (firstTreePlanarOccurrence E.val.1).2
  let mass (S : Finset FieldOccurrence) :=
    ENNReal.ofReal (‖K S‖ * ((1 + 2*length S^2) * Real.exp (b*length S)))
  let valid (S : Finset FieldOccurrence) := FirstTreePhysicalSupport S ∧ S.Nonempty
  let M (S : Finset FieldOccurrence) := if valid S then mass S else 0
  have horder (k : ℕ) :
      let n := 2*k+2
      (∑' α : Fin n → Fin 4, ∑' x : Fin n → ℤ × ℤ,
        let i : SourceRGRawSourceIndex := ⟨k, (fun j => (α j, JetMultiIndex.zero)), x⟩
        ENNReal.ofReal (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i *
          ‖initialEndpoint_fermiKernel K p n α (fun j => x j + u)‖)) ≤
        ∑' S : Finset FieldOccurrence, if S.card = n then M S else 0 := by
    intro n
    let degree := ρ^n / (n.factorial : ℝ)
    have hdegree : 0 ≤ degree := by dsimp [degree]; positivity
    let f (v : Fin n → FieldOccurrence) := if Function.Injective v then M (Finset.univ.image v) else 0
    have hbound (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) :
        let i : SourceRGRawSourceIndex := ⟨k, (fun j => (α j, JetMultiIndex.zero)), x⟩
        let y (j : Fin n) := x j + u
        ENNReal.ofReal (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i *
          ‖initialEndpoint_fermiKernel K p n α y‖) ≤
          ENNReal.ofReal degree * f (initialEndpoint_originalTuple α y) := by
      intro i y
      let v := initialEndpoint_originalTuple α y
      let S := Finset.univ.image v
      have hmem (j : Fin n) : v j ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have hS : valid S := by
        constructor
        · intro z hz
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
          have hj : (α j).val % 2 < 2 := Nat.mod_lt _ (by decide)
          change (initialEndpoint_originalColor (α j) : Fin 4) = 0 ∨
            initialEndpoint_originalColor (α j) = 1
          by_cases h : (α j).val % 2 = 0
          · exact Or.inl (Fin.ext h)
          · apply Or.inr
            apply Fin.ext
            change (α j).val % 2 = 1
            omega
        · exact ⟨v 0, hmem 0⟩
      have hx : (fun j => (v j).2 - u) = x := by funext j; exact add_sub_cancel_right _ _
      have hW := torusFirstTrees_sourceRootedRawWeight_le E k α v hmem hs hs₁ hκ hρ hb
      dsimp only at hW
      change sourceRGRawAnchoredRemainderWeight 0 κ ρ s
        (⟨k, (fun j => (α j, JetMultiIndex.zero)), fun j => (v j).2 - u⟩ : SourceRGRawSourceIndex) ≤
        degree * ((1 + 2*length S^2) * Real.exp (b*length S)) at hW
      rw [hx] at hW
      rw [initialEndpoint_fermiKernel_norm]
      change ENNReal.ofReal (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i *
        (if Function.Injective v then ‖K S‖ else 0)) ≤ ENNReal.ofReal degree * f v
      by_cases hi : Function.Injective v
      · have hf : f v = mass S := by
          unfold f
          rw [ite_eq_left hi]
          change M S = mass S
          exact ite_eq_left hS
        rw [ite_eq_left hi, hf, ← ENNReal.ofReal_mul hdegree]
        apply ENNReal.ofReal_le_ofReal
        exact (mul_le_mul_of_nonneg_right hW (norm_nonneg _)).trans_eq (by ac_rfl)
      · simp only [f, ite_eq_right hi, mul_zero, ENNReal.ofReal_zero, le_rfl]
    have htranslate (α : Fin n → Fin 4) :
        (∑' x : Fin n → ℤ × ℤ, f (initialEndpoint_originalTuple α (fun j => x j + u))) =
          ∑' x : Fin n → ℤ × ℤ, f (initialEndpoint_originalTuple α x) :=
      (Equiv.addRight (fun _ : Fin n => u)).tsum_eq (fun x => f (initialEndpoint_originalTuple α x))
    have hcounter : (∑' v, f v) =
        (n.factorial : ℝ≥0∞) * ∑' S : Finset FieldOccurrence, if S.card = n then M S else 0 := by
      rw [← initialEndpoint_injectiveTuple_tsum n M]
      apply tsum_congr
      intro v
      have him : Finset.univ.image v =
          @Finset.image (Fin n) FieldOccurrence (fun x y => Classical.propDecidable (x = y)) v Finset.univ := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
      by_cases hi : Function.Injective v <;> simp only [f, hi, ite_true, ite_false, him]
    have hF : (n.factorial : ℝ≥0∞) ≠ 0 := by simp [Nat.factorial_ne_zero]
    have hFtop : (n.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hd : ENNReal.ofReal degree * ((2 : ℝ≥0∞)^n * (n.factorial : ℝ≥0∞)) ≤ 1 := by
      rw [show ENNReal.ofReal degree = ENNReal.ofReal (ρ^n) / (n.factorial : ℝ≥0∞) by
        dsimp only [degree]
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]]
      calc
        _ = (2 : ℝ≥0∞)^n * ENNReal.ofReal (ρ^n) := by
          rw [div_eq_mul_inv]
          calc
            _ = ((2 : ℝ≥0∞)^n * ENNReal.ofReal (ρ^n)) *
                  ((n.factorial : ℝ≥0∞)⁻¹ * (n.factorial : ℝ≥0∞)) := by ac_rfl
            _ = _ := by rw [ENNReal.inv_mul_cancel hF hFtop, mul_one]
        _ ≤ 1 := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ)),
            ← ENNReal.ofReal_mul (by positivity), ← mul_pow, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (by positivity) (by linarith))
    calc
      _ ≤ ∑' α : Fin n → Fin 4, ∑' x : Fin n → ℤ × ℤ,
          ENNReal.ofReal degree * f (initialEndpoint_originalTuple α (fun j => x j + u)) :=
        ENNReal.tsum_le_tsum fun α => ENNReal.tsum_le_tsum (hbound α)
      _ = ENNReal.ofReal degree * ∑' α : Fin n → Fin 4,
          ∑' x : Fin n → ℤ × ℤ, f (initialEndpoint_originalTuple α x) := by
        simp only [ENNReal.tsum_mul_left, htranslate]
      _ ≤ ENNReal.ofReal degree * ((2 : ℝ≥0∞)^n * ∑' v, f v) :=
        mul_le_mul_of_nonneg_left (initialEndpoint_flavor_tsum_le n f) bot_le
      _ ≤ _ := by
        rw [hcounter, ← mul_assoc ((2 : ℝ≥0∞)^n), ← mul_assoc (ENNReal.ofReal degree)]
        exact mul_le_of_le_one_left bot_le hd
  unfold torusFirstTrees_sourceRootedRawMass
  refine le_trans (ENNReal.tsum_le_tsum horder) ?_
  rw [ENNReal.tsum_comm]
  have hone (S : Finset FieldOccurrence) :
      (∑' k, if S.card = 2*k+2 then M S else 0) ≤ M S := by
    by_cases h : ∃ k, S.card = 2*k+2
    · obtain ⟨k, hk⟩ := h
      rw [tsum_eq_single k]
      · rw [ite_eq_left hk]
      · intro j hj
        exact ite_eq_right (by omega)
    · have hzero (k : ℕ) : (if S.card = 2*k+2 then M S else 0) = 0 :=
        ite_eq_right (fun hk => h ⟨k, hk⟩)
      simp only [hzero, tsum_zero]
      exact bot_le
  refine (ENNReal.tsum_le_tsum hone).trans_eq ?_
  change (∑' S, M S) = ∑' S : ↥(Set.ofPred valid), mass S.val
  rw [tsum_subtype (Set.ofPred valid) mass]
  apply tsum_congr
  intro S
  by_cases hS : valid S <;> simp [M, Set.indicator, hS]

end TiltedIsing.Impl.RG
