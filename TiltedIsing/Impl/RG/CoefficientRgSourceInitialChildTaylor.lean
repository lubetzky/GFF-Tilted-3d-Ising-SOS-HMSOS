-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialAnalytic
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesFlavorCounting
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSupportNorm
import Mathlib.Tactic

/-! # Taylor coefficients of the actual initial sourced field -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal NNReal

/-- The Taylor coefficient of a marked child at the initial scale is
bounded by the coefficient at its own multiplicity and reflected physical
field support. Repeated source labels are counted with multiplicity;
a repeated fermion occurrence makes the child vanish
(Theorem 5.13 [`thm:bulk-first-step`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem norm_coefficientRgFirstStepSourceField_taylorReadout_le_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) {F : Finset CoefficientRgEdge}
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    {m : ℕ} (e : Fin m → F) :
    let occ := initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i)
    ‖coefficientRgSourceTaylorReadout
      (fun A : CoefficientRgFiniteSource F => coefficientRgFirstStepSourceField w p A n α x) e‖ ≤
      if 2 ≤ n ∧ (∀ i, (α i).2 = JetMultiIndex.zero) ∧ Function.Injective occ then
        ‖w (Finset.univ.image occ) (coefficientRgSourceTupleMultiIndex e)‖
      else 0 := by
  let : DecidableEq FieldOccurrence := LinearOrder.toDecidableEq
  intro occ
  by_cases hn : 2 ≤ n ∧ ∀ i, (α i).2 = JetMultiIndex.zero
  · by_cases hocc : Function.Injective occ
    · let S := Finset.univ.image occ
      have hS : S.Nonempty := ⟨occ ⟨0, by omega⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      let W : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ := fun _ k => w S k
      let t := initialEndpoint_orderingSign occ * infraredFermiPhase p (fun i => (α i).1) x
      have hfield : (fun A : CoefficientRgFiniteSource F =>
          coefficientRgFirstStepSourceField w p A n α x) =
          fun A => t • coefficientRgFirstStepUltravioletSource W F A := by
        funext A
        simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, ite_eq_left hn,
          coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport,
          coefficientRgFirstStepUltravioletSource, smul_eq_mul, t]
        change initialEndpoint_orderingSign occ * coefficientRgFirstStepSourcePart w A S *
          infraredFermiPhase p (fun i => (α i).1) x =
          (initialEndpoint_orderingSign occ * infraredFermiPhase p (fun i => (α i).1) x) *
            coefficientRgFirstStepSourcePart w A S
        ring
      have ht : ‖t‖ = 1 := by
        obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign occ hocc
        simp only [t, norm_mul, infraredFermiPhase_norm, mul_one, hσ]
        rcases Int.units_eq_one_or σ.sign with hs | hs <;> simp [hs]
      have hsum := coefficientRgFirstStepSourcePart_summable_of_markedNorm w a c ρ h S hS F
      have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
      obtain ⟨P, hp⟩ :=
        coefficientRgFirstStepUltravioletSource_hasFPowerSeriesOnBall_of_weightedCoefficients
          W F hr hsum
      have he : 2 ≤ n ∧ (∀ i, (α i).2 = JetMultiIndex.zero) ∧ Function.Injective occ :=
        ⟨hn.1, hn.2, hocc⟩
      rw [ite_eq_left he, hfield]
      have hb := norm_coefficientRgUltravioletTaylorReadout_le_of_weightedCoefficients W F hr hsum e
      unfold coefficientRgSourceTaylorReadout at hb ⊢
      rw [iteratedFDeriv_const_smul_apply' hp.analyticAt.contDiffAt]
      simp only [smul_apply, smul_eq_mul, norm_mul, ht, one_mul] at hb ⊢
      have hImage : S = @Finset.image (Fin n) FieldOccurrence
          (fun u v => instDecidableEqProd u v) occ Finset.univ := by
        ext u
        simp only [S, Finset.mem_image]
      rw [← hImage]
      exact hb
    · have hfield : (fun A : CoefficientRgFiniteSource F =>
          coefficientRgFirstStepSourceField w p A n α x) = fun _ => 0 := by
        funext A
        simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, ite_eq_left hn,
          coefficientRgTorusFirstStepOrderedBulkKernel]
        rw [initialEndpoint_orderedSupport_repeated _ _ hocc, zero_mul]
      simp [hfield, hocc, coefficientRgSourceTaylorReadout]
  · have hfield : (fun A : CoefficientRgFiniteSource F =>
        coefficientRgFirstStepSourceField w p A n α x) = fun _ => 0 := by
      funext A
      simp [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, hn]
    have he : ¬ (2 ≤ n ∧ (∀ i, (α i).2 = JetMultiIndex.zero) ∧ Function.Injective occ) :=
      fun he => hn ⟨he.1, he.2.1⟩
    simp [hfield, he, coefficientRgSourceTaylorReadout]

/-- Sum the initial running child's actual Taylor readout over its
ordered field positions with one field pinned. The weight retains the
entire marked first-step tree, including the physical sources of the
fixed tuple. The field factorial and flavor count are the exact costs
of the ordered lift. This estimate is uniform in the tuple positions
and in the chosen pinned field position (Theorem 5.13 [`thm:bulk-first-step`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem coefficientRgFirstStepSourceField_rootedTaylorMass_le_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) {F : Finset CoefficientRgEdge}
    (k : ℕ) (root : ℤ × ℤ) {m : ℕ} (e : Fin m → F) :
    let μ := coefficientRgSourceTupleMultiIndex e
    (∑' α : Fin (k + 1) → Fin 4, ∑' x : Fin (k + 1) → ℤ × ℤ,
      if x 0 = root then
        let S := Finset.univ.image (initialEndpoint_originalTuple α x)
        ENNReal.ofReal
          (‖coefficientRgSourceTaylorReadout
            (fun A : CoefficientRgFiniteSource F => coefficientRgFirstStepSourceField w p A
              (k + 1) (fun i => (α i, JetMultiIndex.zero)) (-x)) e‖ *
            (c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree μ *
              Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ))))
      else 0) ≤
      (2 : ℝ≥0∞) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ≥0∞) *
        (4 * firstBulkSourceMarkedNorm w a c ρ) := by
  classical
  intro μ
  let weight (S : Finset FieldOccurrence) :=
    c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree μ *
      Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ))
  let B (S : Finset FieldOccurrence) := ENNReal.ofReal (‖w S μ‖ * weight S)
  have hroot (v : FieldOccurrence) :
      (∑' S : Finset FieldOccurrence, if v ∈ S then B S else 0) ≤
        firstBulkSourceMarkedNorm w a c ρ := by
    unfold firstBulkSourceMarkedNorm
    refine le_trans ?_ (le_iSup _ v)
    apply ENNReal.tsum_le_tsum
    intro S
    by_cases hv : v ∈ S
    · rw [ite_eq_left hv]
      have hv' := (mem_firstBulkSourceMarkedSupport v S μ).mpr (Or.inl hv)
      refine (le_of_eq ?_).trans (ENNReal.le_tsum μ)
      simp only [hv', ite_true, B, weight]
      congr 1
      ring
    · simp [hv]
  calc
    _ ≤ ∑' α : Fin (k + 1) → Fin 4, ∑' x : Fin (k + 1) → ℤ × ℤ,
        if Function.Injective (initialEndpoint_originalTuple α x) ∧ x 0 = root then
          B (Finset.univ.image (initialEndpoint_originalTuple α x)) else 0 := by
      apply ENNReal.tsum_le_tsum
      intro α
      apply ENNReal.tsum_le_tsum
      intro x
      by_cases hr : x 0 = root
      · simp only [hr, and_true, ite_true]
        have hTaylor := norm_coefficientRgFirstStepSourceField_taylorReadout_le_of_markedNorm
          w a c ρ hρ h p (k + 1) (fun i => (α i, JetMultiIndex.zero)) (-x) e
        simp only [Pi.neg_apply, neg_neg, forall_const, true_and] at hTaylor
        by_cases hi : Function.Injective (initialEndpoint_originalTuple α x)
        · rw [ite_eq_left hi]
          have hle := hTaylor.trans (show (if 2 ≤ k + 1 ∧
              Function.Injective (initialEndpoint_originalTuple α x) then
                ‖w (Finset.univ.image (initialEndpoint_originalTuple α x)) μ‖ else 0) ≤
              ‖w (Finset.univ.image (initialEndpoint_originalTuple α x)) μ‖ by
              split <;> first | exact le_rfl | exact norm_nonneg _)
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hle (by positivity [c.property]))
        · rw [ite_eq_right (fun he => hi he.2)] at hTaylor
          simp [hi, norm_le_zero_iff.mp hTaylor]
      · simp [hr]
    _ ≤ (2 : ℝ≥0∞) ^ (k + 1) *
        ∑' v : Fin (k + 1) → FieldOccurrence,
          if Function.Injective v ∧ (v 0).2 = root then B (Finset.univ.image v) else 0 :=
      initialEndpoint_flavor_tsum_le (k + 1)
        (fun v => if Function.Injective v ∧ (v 0).2 = root then B (Finset.univ.image v) else 0)
    _ ≤ (2 : ℝ≥0∞) ^ (k + 1) * ((Nat.factorial (k + 1) : ℝ≥0∞) *
        ∑' S : Finset FieldOccurrence, if S.card = k + 1 then
          ∑' l : Fin 4, if (l, root) ∈ S then B S else 0 else 0) :=
      mul_le_mul' le_rfl (initialEndpoint_positionRoot_tuple_tsum_le k root B)
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul' le_rfl
      apply mul_le_mul' le_rfl
      calc
        _ ≤ ∑' S : Finset FieldOccurrence, ∑' l : Fin 4, if (l, root) ∈ S then B S else 0 :=
          ENNReal.tsum_le_tsum (fun S => by split <;> simp)
        _ = ∑' l : Fin 4, ∑' S : Finset FieldOccurrence, if (l, root) ∈ S then B S else 0 :=
          ENNReal.tsum_comm
        _ ≤ _ := by
          rw [tsum_fintype]
          exact (Finset.sum_le_sum fun l _ => hroot (l, root)).trans_eq (by simp)

end TiltedIsing.Impl.RG

end
