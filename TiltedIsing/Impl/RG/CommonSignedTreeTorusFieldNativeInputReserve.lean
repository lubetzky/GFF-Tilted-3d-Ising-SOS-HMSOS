-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionSectorEnvelope
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import Mathlib.Tactic

/-! # Complete native child-degree reserve for two labelled sources -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- One degree sequence bounds the ordinary child and every marked
child of source order one or two. The radius loss occurs only at
marked vertices and so is paid at most twice in an allocated row. -/
theorem emittedNative_inputReserve_of_sectorMass
    (U : SourceWord → Raw) (κ : ℝ) {ρ s x : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (hSector : ∀ {m : ℕ}, m ≤ 2 → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow U typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow U (fun i : Fin 0 => i.elim0) κ ρ s z) < x) :
    let J := Σ m : Fin 3, Fin m.val → Fin 3
    let total := ∑ u : J, ∑' z, correctionSectorRow U u.2 κ ρ s z
    let ordinary := ∑' z, correctionSectorRow U (fun i : Fin 0 => i.elim0) κ ρ s z
    ∃ (t : ℝ) (A : ℕ → ℝ), 0 < t ∧ t ≤ 1 ∧
      t = min 1 ((x-ordinary)/(1+total)) ∧ (∀ n, 0 ≤ A n) ∧
      Summable A ∧ (∑' n, A n) ≤ x ∧
      ∀ {m : ℕ}, m ≤ 2 → ∀ (typ : Fin m → Fin 3) n,
        let row := correctionRelativeSourceMass U (0 : Fin (n+2)) typ κ s
        Summable row ∧
          ((ρ * Real.sqrt s)^(n+2) / s^2) * (∑' z, row z) ≤ t⁻¹^m * A n := by
  intro I T O
  let F (n : ℕ) := (ρ * Real.sqrt s)^(n+2) / s^2
  let E (n : ℕ) := ρ^(n+2) * s^(((n+2 : ℕ) : ℝ)/2-2)
  have hF (n) : 0 < F n := by unfold F; positivity
  have hE (n) : F n = E n := by
    unfold F E
    rw [← initialOutgoingEngineering_eq _ hs, mul_pow]
    ring
  let row (i : I) (n : ℕ) := correctionRelativeSourceMass U (0 : Fin (n+2)) i.2 κ s
  let M (i : I) (n : ℕ) := F n * ∑' z, row i n z
  have hr₀ (i : I) (n) (z) : 0 ≤ row i n z := by
    unfold row correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  have hM₀ (i n) : 0 ≤ M i n := mul_nonneg (hF n).le (tsum_nonneg (hr₀ i n))
  have hMass (i : I) :
      (∀ n, Summable (row i n)) ∧ Summable (M i) ∧
        (∑' n, M i n) = ∑' z, correctionSectorRow U i.2 κ ρ s z := by
    have h : Summable (correctionSectorRow U i.2 κ ρ s) :=
      hSector (by have := i.1.isLt; omega) i.2
    have he (n) (z : CorrectionPositiveWord n i.1.val) :
        correctionSectorRow U i.2 κ ρ s ⟨n,z⟩ = F n * row i n z := by
      rw [hE]
      rfl
    have h' : Summable (fun u : Σ n, CorrectionPositiveWord n i.1.val => F u.1 * row i u.1 u.2) :=
      h.congr fun u => he u.1 u.2
    have hFib := (summable_sigma_of_nonneg (fun u : Σ n, CorrectionPositiveWord n i.1.val =>
      mul_nonneg (hF u.1).le (hr₀ i u.1 u.2))).mp h'
    have heq (n) : (∑' z, F n * row i n z) = M i n := by rw [tsum_mul_left]
    refine ⟨fun n => (summable_mul_left_iff (hF n).ne').mp (hFib.1 n),
      hFib.2.congr heq, ?_⟩
    rw [h.tsum_sigma]
    exact tsum_congr fun n => (heq n).symm.trans (tsum_congr fun z => (he n z).symm)
  let ordinary := M (⟨0, fun j => j.elim0⟩ : I)
  let marked (n : ℕ) := ∑ i : I, M i n
  have hMarked : Summable marked := summable_sum fun i _ => (hMass i).2.1
  have hMarked₀ (n) : 0 ≤ marked n := Finset.sum_nonneg fun i _ => hM₀ i n
  have hMarkedTotal : 0 ≤ ∑' n, marked n := tsum_nonneg hMarked₀
  have hOne (i n) : M i n ≤ marked n := Finset.single_le_sum (f := fun i : I => M i n)
    (fun i _ => hM₀ i n) (Finset.mem_univ i)
  have hOrd' : (∑' n, ordinary n) < x :=
    (hMass ⟨0, fun j => j.elim0⟩).2.2.trans_lt hOrd
  let t := min 1 ((x - ∑' n, ordinary n) / (1 + ∑' n, marked n))
  let A (n : ℕ) := ordinary n + t * marked n
  have hT : 0 < t := lt_min one_pos (div_pos (sub_pos.mpr hOrd')
    (by positivity [hMarkedTotal]))
  have ht₁ : t ≤ 1 := min_le_left _ _
  have hA (n) : 0 ≤ A n := add_nonneg (hM₀ _ _) (mul_nonneg hT.le (hMarked₀ n))
  have hAs : Summable A := (hMass ⟨0, fun j => j.elim0⟩).2.1.add (hMarked.mul_left t)
  have hTot : (∑' n, marked n) = T := by
    unfold marked T
    rw [Summable.tsum_finsetSum (fun i _ => (hMass i).2.1)]
    apply Finset.sum_congr rfl
    intro i _
    exact (hMass i).2.2
  refine ⟨t,A,hT,ht₁,?_,hA,hAs,?_,?_⟩
  · unfold t
    rw [hTot, (hMass ⟨0, fun j => j.elim0⟩).2.2]
    rfl
  · dsimp only [A]
    rw [Summable.tsum_add (hMass ⟨0, fun j => j.elim0⟩).2.1 (hMarked.mul_left t), tsum_mul_left]
    have h := (le_div_iff₀ (by positivity [hMarkedTotal] :
      0 < 1 + ∑' n, marked n)).mp (min_le_right 1 ((x - ∑' n, ordinary n) / (1 + ∑' n, marked n)))
    change t * (1 + ∑' n, marked n) ≤ _ at h
    linarith
  · intro m hm typ n
    let i : I := ⟨⟨m, by omega⟩, typ⟩
    refine ⟨(hMass i).1 n, ?_⟩
    change M i n ≤ t⁻¹^m * A n
    by_cases h₀ : m = 0
    · subst m
      have hi : i = ⟨0, fun j => j.elim0⟩ := by
        have ht : typ = fun j : Fin 0 => j.elim0 := funext fun j => j.elim0
        subst typ
        rfl
      rw [hi, pow_zero, one_mul]
      exact le_add_of_nonneg_right (mul_nonneg hT.le (hMarked₀ n))
    · have hInv : 1 ≤ t⁻¹ := (one_le_inv₀ hT).2 ht₁
      calc
        M i n ≤ marked n := hOne i n
        _ ≤ t⁻¹ * A n := by
          apply (le_inv_mul_iff₀ hT).2
          exact le_add_of_nonneg_left (hM₀ _ _)
        _ ≤ t⁻¹^m * A n :=
          mul_le_mul_of_nonneg_right (by
            simpa only [pow_one] using pow_le_pow_right₀ hInv (show 1 ≤ m by omega)) (hA n)

end TiltedIsing.Impl.RG.Packet3

