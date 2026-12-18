-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityOuterAbsoluteMass
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialAreaWeight
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesFlavorCounting
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialUniform
import Mathlib.Tactic

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal

/-- The complete initial disc mass at the origin is controlled by the
source-rooted support mass. Counting ordered presentations cancels the
factorial, and the degree reserve pays for both Fermi labels per color. -/
theorem sourceRGRawInitial_discMass_le_of_rootedMass
    [LinearOrder FieldOccurrence] (r : Fin 3)
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    {a c B κ ρ s : ℝ} (hs : 0 < s) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (hc : 0 < c) (hB : 0 ≤ B) (hSpace : κ * Real.sqrt s ≤ a)
    (hDegree : 2 * ρ * Real.sqrt s ≤ c) :
    let E := hmsosSampledPlanarSourceEdge (0, r)
    let I := {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.Nonempty}
    let V := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
    let mass (i : HmsosSampledSourceCoefficient) :=
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖V i.1 i.2.1 i.2.2‖
    (∑' S : I, ENNReal.ofReal (‖K S.val‖ * c ^ S.val.card *
        Real.exp (a * anchoredTreeLength (torusFirstTreesSourceOccurrenceSupport E ∪ S.val)))) ≤
      ENNReal.ofReal B →
    Summable mass ∧ (∑' i, mass i) ≤ (s ^ 2)⁻¹ * B := by
  classical
  intro E I V mass hMass
  let root := torusFirstTreesBulkOccurrence E.val.1
  have hRoot : root.2 = 0 := by
    rw [torusFirstTrees_bulkOccurrence_coordinate_eq_planar]
    rfl
  let length (S : Finset FieldOccurrence) :=
    anchoredTreeLength (torusFirstTreesSourceOccurrenceSupport E ∪ S)
  let valid (S : Finset FieldOccurrence) := FirstTreePhysicalSupport S ∧ S.Nonempty
  let M (S : Finset FieldOccurrence) :=
    ENNReal.ofReal (‖K S‖ * c ^ S.card * Real.exp (a * length S))
  let A (S : Finset FieldOccurrence) := if valid S then M S else 0
  let C := (s ^ 2)⁻¹
  have hC : 0 ≤ C := by positivity
  have hNonneg (i : HmsosSampledSourceCoefficient) : 0 ≤ mass i := by
    dsimp [mass, hmsosSampledSourceDiscWeight, sourceAnchoredAreaWeight, jetPositionWeight]
    positivity
  have hRow (n : ℕ) :
      (∑' b : Fin n → JetLeg, ∑' x : Fin n → ℤ × ℤ,
        ENNReal.ofReal (mass ⟨n, b, x⟩)) ≤
        ENNReal.ofReal C * ∑' S : Finset FieldOccurrence, if S.card = n then A S else 0 := by
    by_cases hn : 2 ≤ n
    · let F (v : Fin n → FieldOccurrence) :=
        if Function.Injective v then A (Finset.univ.image v) else 0
      let Q (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) :=
        ENNReal.ofReal (mass ⟨n, (fun j => (α j, JetMultiIndex.zero)), x⟩)
      have hJets : Function.Injective (fun α : Fin n → Fin 4 =>
          fun j => (α j, JetMultiIndex.zero)) := by
        intro α β h
        funext j
        exact congrArg Prod.fst (congrFun h j)
      have hSumJets :
          (∑' b : Fin n → JetLeg, ∑' x, ENNReal.ofReal (mass ⟨n, b, x⟩)) =
            ∑' α, ∑' x, Q α x := by
        symm
        apply hJets.tsum_eq (f := fun b => ∑' x, ENNReal.ofReal (mass ⟨n, b, x⟩))
        intro b hb
        by_contra hRange
        have hNot : ¬∀ j, (b j).2 = JetMultiIndex.zero := by
          intro h
          exact hRange ⟨fun j => (b j).1, funext fun j => Prod.ext rfl (h j).symm⟩
        exact hb (by simp [mass, V, coefficientRgZeroJetRaw, hNot])
      let k := (ρ * Real.sqrt s / c) ^ n / (n.factorial : ℝ)
      have hk : 0 ≤ k := by dsimp [k]; positivity
      have hPoint (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) :
          Q α x ≤ ENNReal.ofReal (C * k) * F (initialEndpoint_originalTuple α (fun j => -x j)) := by
        let v := initialEndpoint_originalTuple α (fun j => -x j)
        let S := Finset.univ.image v
        have hv (j : Fin n) : v j ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ j)
        change Q α x ≤ ENNReal.ofReal (C*k) * F v
        have hNorm : ‖V n (fun j => (α j, JetMultiIndex.zero)) x‖ =
            if Function.Injective v then ‖K S‖ else 0 := by
          have hZero : 2 ≤ n ∧ ∀ j : Fin n, JetMultiIndex.zero = JetMultiIndex.zero :=
            ⟨hn, fun _ => rfl⟩
          unfold V coefficientRgZeroJetRaw
          rw [ite_eq_left hZero]
          change ‖initialEndpoint_orderedSupport K v * infraredFermiPhase p α x‖ = _
          rw [norm_mul, infraredFermiPhase_norm, mul_one, initialEndpoint_orderedSupport_norm]
          by_cases h : Function.Injective v
          · simp only [h, ite_true]
            apply congrArg (fun U => ‖K U‖)
            ext y
            simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
          · simp only [h, ite_false]
        by_cases hi : Function.Injective v
        · have hCard : S.card = n := by simp [S, Finset.card_image_of_injective _ hi]
          have hS : valid S := by
            constructor
            · intro z hz
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
              have hj : (α j).val % 2 < 2 := Nat.mod_lt _ (by decide)
              change (initialEndpoint_originalColor (α j) : Fin 4) = 0 ∨
                initialEndpoint_originalColor (α j) = 1
              by_cases h : (α j).val % 2 = 0
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Fin.ext (by change (α j).val % 2 = 1; omega))
            · exact ⟨v ⟨0, by omega⟩, hv _⟩
          have hRootMem : root ∈ torusFirstTreesSourceOccurrenceSupport E ∪ S :=
            Finset.mem_union_left _ (by simp [root, torusFirstTreesSourceOccurrenceSupport])
          have hArea := sourceAnchoredAreaWeight_le_of_occurrenceSupport v root hRootMem
            (fun j => Finset.mem_union_right _ (hv j)) hκ hs.le hSpace
          change sourceAnchoredAreaWeight κ s root.2 (fun j => -x j) ≤
            C * Real.exp (a * length S) at hArea
          rw [hRoot] at hArea
          have hArea' : sourceAnchoredAreaWeight κ s 0 x ≤ C * Real.exp (a * length S) :=
            (by simpa only [neg_zero] using (sourceAnchoredAreaWeight_reflect κ s 0 x).symm.le :
              sourceAnchoredAreaWeight κ s 0 x ≤ sourceAnchoredAreaWeight κ s 0 (fun j => -x j)).trans hArea
          have hOrder : jetWordOrder (fun j => (α j, JetMultiIndex.zero)) = 0 := by
            simp [jetWordOrder, JetMultiIndex.order, JetMultiIndex.zero]
          have hF : F v = M S := by
            change (if Function.Injective v then A S else 0) = M S
            rw [ite_eq_left hi]
            exact ite_eq_left hS
          rw [hF]
          simp only [Q, mass, hmsosSampledSourceDiscWeight, hNorm, hi, ite_true,
            hOrder, pow_zero, mul_one, M, ← ENNReal.ofReal_mul (mul_nonneg hC hk), hCard]
          apply ENNReal.ofReal_le_ofReal
          calc
            _ ≤ ((ρ * Real.sqrt s)^n / (n.factorial : ℝ)) *
                (C * Real.exp (a * length S)) * ‖K S‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hArea' (by positivity))
                (norm_nonneg _)
            _ = _ := by
              dsimp [k]
              rw [div_pow]
              field_simp [hc.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
        · simp [Q, mass, hNorm, hi, F]
      have hCount :
          (∑' v, F v) = (n.factorial : ℝ≥0∞) *
            ∑' S : Finset FieldOccurrence, if S.card = n then A S else 0 := by
        rw [← initialEndpoint_injectiveTuple_tsum n A]
        apply tsum_congr
        intro v
        have hImage : Finset.univ.image v =
            @Finset.image (Fin n) FieldOccurrence (fun x y => Classical.propDecidable (x = y))
              v Finset.univ := by
          ext y
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
        by_cases hi : Function.Injective v <;> simp only [F, hi, ite_true, ite_false, hImage]
      have hFactor : ENNReal.ofReal k * ((2 : ℝ≥0∞)^n * n.factorial) ≤ 1 := by
        have hNum : 0 ≤ ρ * Real.sqrt s / c := by positivity
        rw [show ENNReal.ofReal k =
            ENNReal.ofReal ((ρ * Real.sqrt s / c)^n) / (n.factorial : ℝ≥0∞) by
          dsimp only [k]
          rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]]
        rw [div_eq_mul_inv, show ENNReal.ofReal ((ρ * Real.sqrt s / c)^n) *
            (n.factorial : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)^n * n.factorial) =
            ((n.factorial : ℝ≥0∞)⁻¹ * n.factorial) *
              ((2 : ℝ≥0∞)^n * ENNReal.ofReal ((ρ * Real.sqrt s / c)^n)) by ac_rfl,
          ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (ENNReal.natCast_ne_top _), one_mul,
          ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ)),
          ← ENNReal.ofReal_mul (by positivity), ← mul_pow, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (pow_le_one₀ (by positivity) ?_)
        rw [← mul_div_assoc]
        exact (div_le_one hc).mpr (by simpa only [mul_assoc] using hDegree)
      rw [hSumJets]
      calc
        _ ≤ ∑' α : Fin n → Fin 4, ∑' x : Fin n → ℤ × ℤ,
            ENNReal.ofReal (C*k) * F (initialEndpoint_originalTuple α (fun j => -x j)) :=
          ENNReal.tsum_le_tsum fun α => ENNReal.tsum_le_tsum (hPoint α)
        _ = ENNReal.ofReal (C*k) * ∑' α : Fin n → Fin 4,
            ∑' x : Fin n → ℤ × ℤ, F (initialEndpoint_originalTuple α x) := by
          simp only [ENNReal.tsum_mul_left]
          congr 1
          exact tsum_congr fun α => (Equiv.neg (Fin n → ℤ × ℤ)).tsum_eq
            (fun x => F (initialEndpoint_originalTuple α x))
        _ ≤ ENNReal.ofReal (C*k) * ((2 : ℝ≥0∞)^n * ∑' v, F v) :=
          mul_le_mul_of_nonneg_left (initialEndpoint_flavor_tsum_le n F) bot_le
        _ ≤ _ := by
          rw [hCount, ENNReal.ofReal_mul hC, ← mul_assoc ((2 : ℝ≥0∞)^n),
            mul_assoc, ← mul_assoc (ENNReal.ofReal k)]
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hFactor
            (show 0 ≤ (∑' S, if S.card = n then A S else 0) from bot_le)
    · simp [mass, V, coefficientRgZeroJetRaw, hn]
  have hSum : (∑' i, ENNReal.ofReal (mass i)) ≤ ENNReal.ofReal (C * B) := by
    rw [ENNReal.tsum_sigma', ENNReal.ofReal_mul hC]
    simp only [ENNReal.tsum_prod']
    refine (ENNReal.tsum_le_tsum hRow).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
    have hA : (∑' S : Finset FieldOccurrence, A S) =
        ∑' S : I, M S.val := by
      change (∑' S, A S) = ∑' S : ↥(Set.ofPred valid), M S.val
      rw [tsum_subtype (Set.ofPred valid) M]
      apply tsum_congr
      intro S
      by_cases hS : valid S <;> simp [A, Set.indicator, hS]
    have hCard (S : Finset FieldOccurrence) :
        (∑' n, if S.card = n then A S else 0) = A S := by
      rw [tsum_eq_single S.card]
      · simp
      · intro j hj
        simp [Ne.symm hj]
    simp_rw [hCard]
    rw [hA]
    exact mul_le_mul_of_nonneg_left hMass bot_le
  have hSummable : Summable mass := by
    simpa only [ENNReal.toReal_ofReal (hNonneg _)] using
      ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSum)
  refine ⟨hSummable, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hNonneg hSummable] at hSum
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hB)).mp hSum

end TiltedIsing.Impl.RG
