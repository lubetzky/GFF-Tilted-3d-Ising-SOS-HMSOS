-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumCount
public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumPower
import Mathlib.Tactic

/-! # The colour and history capacities of the bulk vacuum sum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

/-- In a field-free colour datum, the norm of an ordinary child is taken
with the mask that selected that child's contracted colour word. -/
@[expose] noncomputable def bulkVacuumOrdinaryDegree {p : Fin 2 → ℝ × ℝ}
    (V : JetKernel p) (κ s : ℝ) {r : ℕ} (d : SourceRGVacuumColorDatum r) (i : Fin r) : ℝ :=
  (V.maskedDegreeNorm κ s (d.degree i)
    (fun α => d.mask i (fun j => α (Fin.cast (d.length i) j)))).toReal

/-- The two colour capacities and the labelled tree count turn the
spatial bound for individual connected histories into a complete-degree
bound. Masks remain inside the ordinary child until the colour sum,
whereas a marked child can use a uniform spatial budget over colours.
The estimate includes the unary connected order and retains the
factorial of the ordered source allocation. -/
theorem bulkVacuumDegreeRows_mass_le_of_historyMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (V : JetKernel p) (e : SourceWord) (he : e ≠ [])
    {κ ρ s Cgram Cint Cpoint w : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (hg : 0 < Cgram) (hi : 0 ≤ Cint) (hp : 0 ≤ Cpoint) (hw : 0 ≤ w)
    (hV : V.FiniteAt κ ρ s) (hReserve : 4 * Real.sqrt Cgram ≤ ρ)
    (B A : ℕ → ℝ) (hB : ∀ f, 0 ≤ B f)
    (hOrdinary : ∀ n,
      (ρ * Real.sqrt s) ^ (n + 2) * (V.degreeNorm κ s n).toReal / s ^ 2 ≤ A n)
    (hMarked : ∀ n, (8 * Real.sqrt (Cgram * s)) ^ (n + 2) * B n ≤ A n)
    (r : ℕ) (owner : Fin e.length → Fin (r + 1)) (degree : Fin (r + 1) → ℕ) :
    let M := Finset.univ.image owner
    let lam := max (Cpoint / Cgram) (Cint / Cgram)
    let q := (∑ i, (degree i + 2)) / 2
    let rawMass (d : SourceRGVacuumColorDatum (r + 1)) :=
      ∏ i, if i ∈ M then B (degree i) else bulkVacuumOrdinaryDegree V κ s d i
    let spatial := (Cgram * s) ^ (q - r) *
      ((Cpoint * s ^ 3) ^ (M.card - 1) * (Cint * s) ^ (r + 1 - M.card))
    let row (a : BulkVacuumDegreeRows (r := r) degree) :=
      w * ‖bulkVacuumBBFRow g U e ⟨r, a.1.val, owner, a.2.1, a.2.2⟩‖
    (∀ (d : {d : SourceRGVacuumColorDatum (r + 1) // d.degree = degree})
        (h : JetKernelOneStepWickHistories d.val.family.blackVertex d.val.family.whiteVertex),
      Summable (fun z => row ⟨d, z, h⟩) ∧ (∑' z, row ⟨d, z, h⟩) ≤
        sourceAllocationFactor owner * (spatial * rawMass d.val) /
          (((r + 1).factorial : ℝ) * (s ^ 2) ^ r)) →
    Summable row ∧ (∑' a, row a) ≤ sourceAllocationFactor owner * lam ^ r * ∏ i, A (degree i) := by
  intro M lam q rawMass spatial row hHist
  let I := {d : SourceRGVacuumColorDatum (r + 1) // d.degree = degree}
  let J (d : I) := JetKernelOneStepWickHistories d.val.family.blackVertex d.val.family.whiteVertex
  have hrow₀ (a) : 0 ≤ row a := mul_nonneg hw (norm_nonneg _)
  have hDJ (d : I) : Summable (fun a : BulkVacuumOccurrences d.val × J d => row ⟨d, a⟩) := by
    apply (Equiv.prodComm (J d) (BulkVacuumOccurrences d.val)).summable_iff.mp
    exact (summable_prod_of_nonneg fun (a : J d × BulkVacuumOccurrences d.val) =>
      hrow₀ ⟨d, a.2, a.1⟩).mpr ⟨fun h => (hHist d h).1, Summable.of_finite⟩
  have hsum : Summable row :=
    (summable_sigma_of_nonneg hrow₀).mpr ⟨hDJ, Summable.of_finite⟩
  refine ⟨hsum, ?_⟩
  have hA (n) : 0 ≤ A n :=
    (div_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg) (sq_nonneg s)).trans (hOrdinary n)
  have halloc := (sourceAllocationFactor_le_one owner).1
  have hlam : 0 ≤ lam := (div_nonneg hp hg.le).trans (le_max_left _ _)
  by_cases hn : Nonempty I
  · obtain ⟨d₀⟩ := hn
    have heven : (∑ i, (degree i + 2)) = q + q := by
      have h := d₀.val.sum_degree_eq
      have hd := congrArg (fun d : Fin (r + 1) → ℕ => ∑ i, (d i + 2)) d₀.property
      dsimp only at h hd
      dsimp only [q]
      omega
    have hq : r ≤ q := by
      have hb : (∑ _ : Fin (r + 1), (2 : ℕ)) ≤ ∑ i, (degree i + 2) :=
        Finset.sum_le_sum (fun i _ => Nat.le_add_left 2 (degree i))
      have hc : (∑ _ : Fin (r + 1), (2 : ℕ)) = (r + 1) * 2 := by simp
      rw [hc, heven] at hb
      omega
    have hlen : 0 < e.length := List.length_pos_iff.mpr he
    have hM : M.Nonempty := ⟨owner ⟨0, hlen⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hMcard : M.card ≤ r + 1 := by simpa using M.card_le_univ
    have hMpos : 0 < M.card := Finset.card_pos.mpr hM
    let f (i : Fin (r + 1)) := degree i + 2
    let N (i : Fin (r + 1)) :=
      if i ∈ M then (2 : ℝ) ^ (f i) * B (degree i) else (V.degreeNorm κ s (degree i)).toReal
    let L := (∏ i, (4 : ℝ) ^ f i)
    let a := sourceAllocationFactor owner * (spatial * L / (s ^ 2) ^ r)
    have hspatial : 0 ≤ spatial := by unfold spatial; positivity
    have ha : 0 ≤ a := by unfold a L; positivity
    have hMass (d : I) :
        (∑' a : BulkVacuumOccurrences d.val × J d, row ⟨d, a⟩) ≤ a * rawMass d.val := by
      rw [← (Equiv.prodComm (J d) (BulkVacuumOccurrences d.val)).tsum_eq]
      change (∑' u : J d × BulkVacuumOccurrences d.val, row ⟨d, u.2, u.1⟩) ≤ _
      have hs' : Summable (fun u : J d × BulkVacuumOccurrences d.val => row ⟨d, u.2, u.1⟩) :=
        (hDJ d).prod_symm
      rw [hs'.tsum_prod, tsum_fintype]
      let c := sourceAllocationFactor owner * (spatial * rawMass d.val) /
        (((r + 1).factorial : ℝ) * (s ^ 2) ^ r)
      have hc : 0 ≤ c := by
        unfold c rawMass bulkVacuumOrdinaryDegree
        apply div_nonneg (mul_nonneg halloc (mul_nonneg hspatial _)) (by positivity)
        exact Finset.prod_nonneg fun i _ => by split_ifs <;> positivity [hB (degree i)]
      calc
        _ ≤ ∑ _ : J d, c := Finset.sum_le_sum (fun h _ => (hHist d h).2)
        _ ≤ ((r + 1).factorial : ℝ) * L * c := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hc
          have h := sourceRGVacuumHistories_card_le d.val
          rw [Fintype.card_eq_nat_card]
          dsimp only [J, L, f]
          exact_mod_cast (by simpa only [d.property] using h)
        _ = _ := by
          unfold a c
          have hf : ((r + 1).factorial : ℝ) ≠ 0 := by positivity
          field_simp
    rw [hsum.tsum_sigma, tsum_fintype]
    refine (Finset.sum_le_sum (fun d _ => hMass d)).trans ?_
    rw [← Finset.mul_sum]
    have hColour := sourceRGVacuumDegreeFiber_mixedColorMass_le degree V hV hρ hs
      M (fun i => B (degree i)) (fun i _ => hB _)
    change (∑ d : I, rawMass d.val) ≤ ∏ i, N i at hColour
    refine (mul_le_mul_of_nonneg_left hColour ha).trans ?_
    let line := (Cpoint / Cgram) ^ (M.card - 1) * (Cint / Cgram) ^ (r + 1 - M.card)
    have hLine : 0 ≤ line := by unfold line; positivity
    have hScale := sourceRGVacuum_pinnedScaleFactor_eq M hM hq f heven hs hg Cint Cpoint N
    have hEq : a * (∏ i, N i) = sourceAllocationFactor owner * (line *
        ∏ i, ((4 * Real.sqrt (Cgram * s)) ^ (f i) * N i) /
          (if i ∈ M then 1 else s ^ 2)) := by
      dsimp only [a]
      rw [mul_assoc]
      rw [show spatial * L / (s ^ 2) ^ r * (∏ i, N i) =
        spatial * (∏ i, (4 : ℝ) ^ (f i) * N i) / (s ^ 2) ^ r by
          rw [Finset.prod_mul_distrib]
          dsimp only [L]
          ring]
      exact congrArg (sourceAllocationFactor owner * ·) hScale
    rw [hEq]
    have hLine' : line ≤ lam ^ r := by
      unfold line
      have hPoint : Cpoint / Cgram ≤ lam := le_max_left _ _
      have hInt : Cint / Cgram ≤ lam := le_max_right _ _
      refine (mul_le_mul (pow_le_pow_left₀ (div_nonneg hp hg.le) hPoint _)
        (pow_le_pow_left₀ (div_nonneg hi hg.le) hInt _)
        (by positivity) (pow_nonneg hlam _)).trans_eq ?_
      rw [← pow_add, show M.card - 1 + (r + 1 - M.card) = r by omega]
    have hDegree (i : Fin (r + 1)) :
        ((4 * Real.sqrt (Cgram * s)) ^ (f i) * N i) / (if i ∈ M then 1 else s ^ 2) ≤
          A (degree i) := by
      by_cases h : i ∈ M
      · simp only [h, ite_true, div_one, N]
        rw [← mul_assoc, ← mul_pow, show 4 * Real.sqrt (Cgram * s) * 2 =
          8 * Real.sqrt (Cgram * s) by ring]
        exact hMarked _
      · simp only [h, ite_false, N]
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) ?_ _) ENNReal.toReal_nonneg) (sq_nonneg s)).trans
          (hOrdinary _)
        rw [Real.sqrt_mul hg.le, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hReserve (Real.sqrt_nonneg _)
    rw [mul_assoc (sourceAllocationFactor owner) (lam ^ r)]
    apply mul_le_mul_of_nonneg_left _ halloc
    apply mul_le_mul hLine' (Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => hDegree i))
    · exact Finset.prod_nonneg fun i _ => by unfold N; split_ifs <;> positivity [hB (degree i)]
    · positivity
    · unfold N
      split_ifs <;> positivity [hB (degree i)]
  · let : IsEmpty I := not_nonempty_iff.mp hn
    rw [hsum.tsum_sigma, tsum_empty]
    exact mul_nonneg (mul_nonneg halloc (pow_nonneg hlam _)) (Finset.prod_nonneg (fun i _ => hA _))

end TiltedIsing.Impl.RG.Packet3

