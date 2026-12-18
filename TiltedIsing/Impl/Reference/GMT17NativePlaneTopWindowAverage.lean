-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowFinite
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourDeterminant
import Mathlib.Tactic

/-! # The signed bare determinant average with the full input mask -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical

/-- The full incoming diameter in restored word coordinates. -/
noncomputable def planeTopContourDiameter {s m : ℕ} {degree : Fin s → ℕ}
    (q : PlaneTopContourDatum degree m) : ℝ :=
  Metric.diam (Set.range fun b => realPosition (q.1 b).1)

theorem planeTopContourDiameter_permute {s m : ℕ} {degree : Fin s → ℕ}
    (p : Equiv.Perm (PlaneSlot degree)) (q : PlaneTopContourDatum degree m) :
    planeTopContourDiameter (planeTopContourPermute p q) = planeTopContourDiameter q := by
  unfold planeTopContourDiameter
  congr 1
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨p.symm b, rfl⟩
  · rintro ⟨b, rfl⟩
    refine ⟨p b, ?_⟩
    simp [planeTopContourPermute]

private theorem planeTopClippedContour_support_finite {s m : ℕ}
    {degree : Fin (s + 1) → ℕ} (C : Leg → Leg → ℂ) (offset : PlaneSlot degree → Position)
    (weight : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (hroot : ∀ w, (w 0).1 ≠ 0 → weight w = 0) (d : ℝ) :
    (Function.support fun q : PlaneTopContourDatum degree m =>
      if planeTopContourDiameter q < d then planeTopContourTerm C offset weight (fun _ => 1) q
      else 0).Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge d
  let U : Finset (PlaneTopContourDatum degree m) :=
    (Fintype.piFinset (fun _ : PlaneSlot degree => (topReadoutBox N) ×ˢ (Finset.univ : Finset (Fin 4)))) ×ˢ
      Finset.univ
  refine U.finite_toSet.subset ?_
  intro q hq
  change (if planeTopContourDiameter q < d then _ else (0 : ℂ)) ≠ 0 at hq
  have hc : planeTopContourDiameter q < d := by
    by_contra hn
    exact hq (ite_eq_right hn)
  have hr : (planeTopContourOutput q 0).1 = 0 := by
    by_contra hn
    simp [hc, planeTopContourTerm, hroot _ hn] at hq
  have he : planeTopInputDiameter (planeTopContourWick q) (planeTopContourOutput q) =
      planeTopContourDiameter q := by
    simp only [planeTopInputDiameter, planeTopContourWick_restore, planeTopContourDiameter]
  apply Finset.mem_coe.mpr
  refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun b => ?_, Finset.mem_univ _⟩
  refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
  have hb := planeTopInput_mem_box (planeTopContourWick q) (planeTopContourOutput q) 0 hr hN
    (he.symm ▸ hc) b
  simpa only [planeTopContourWick_restore] using hb

/-- The rooted clipped plane word admits the same signed determinant
average as the full word. The clipping predicate stays on the full
incoming site set, so it commutes with every vertex permutation. -/
theorem planeTopRestoredBareContour_clipped_tsum {s m : ℕ}
    {degree : Fin (s + 1) → ℕ} (C : Leg → Leg → ℂ) (hskew : ∀ a b, C a b = -C b a)
    (offset : PlaneSlot degree → Position)
    (hinj : ∀ i, Function.Injective (fun b => offset ⟨i, b⟩))
    (weight : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (hroot : ∀ w, (w 0).1 ≠ 0 → weight w = 0) (d : ℝ) :
    (∑' q : PlaneTopContourDatum degree m,
      if planeTopContourDiameter q < d then
        weight (planeTopContourOutput q) *
          (planeExternalSign (planeTopContourWick q) *
            planeConnectedPfaffian C (planeTopContourWick q) (planeTopContourOutput q)) *
          ∏ i, planeTopRestoredBareContour (fun b => offset ⟨i, b⟩) 0 (fun b => q.1 ⟨i, b⟩)
      else 0) =
    ∑' q : PlaneTopContourDatum degree m,
      if planeTopContourDiameter q < d
      then planeTopContourTerm C offset weight (fun _ => 1) q else 0 := by
  let G (σ : ∀ i, Equiv.Perm (Fin (2 * (degree i + 1)))) (q : PlaneTopContourDatum degree m) :=
    if planeTopContourDiameter q < d then planeTopContourTerm C offset weight σ q else 0
  let e (σ : ∀ i, Equiv.Perm (Fin (2 * (degree i + 1)))) :=
    planeTopContourPermute (m := m) (Equiv.sigmaCongrRight σ)
  have he (σ : ∀ i, Equiv.Perm (Fin (2 * (degree i + 1)))) :
      G σ = G (fun _ => 1) ∘ e σ := by
    funext q
    simp only [G, Function.comp_apply, e, planeTopContourDiameter_permute,
      planeTopContourTerm_permute C hskew offset weight σ q]
  have hs : Summable (G (fun _ => 1)) :=
    summable_of_hasFiniteSupport (planeTopClippedContour_support_finite C offset weight hroot d)
  have hrows (σ : ∀ i, Equiv.Perm (Fin (2 * (degree i + 1)))) : Summable (G σ) := by
    rw [he σ]
    exact (e σ).summable_iff.mpr hs
  have hex (q : PlaneTopContourDatum degree m) :
      (if planeTopContourDiameter q < d then
        weight (planeTopContourOutput q) *
          (planeExternalSign (planeTopContourWick q) *
            planeConnectedPfaffian C (planeTopContourWick q) (planeTopContourOutput q)) *
          ∏ i, planeTopRestoredBareContour (fun b => offset ⟨i, b⟩) 0 (fun b => q.1 ⟨i, b⟩)
       else 0) =
      (∏ i, ((2 * (degree i + 1)).factorial : ℂ)⁻¹) * ∑ σ, G σ q := by
    by_cases h : planeTopContourDiameter q < d
    · simp only [G, ite_eq_left h]
      exact planeTopContourTerm_eq_determinants C offset hinj weight q
    · simp [G, h]
  simp_rw [hex]
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun σ _ => hrows σ)]
  have ht (σ : ∀ i, Equiv.Perm (Fin (2 * (degree i + 1)))) :
      (∑' q, G σ q) = ∑' q, G (fun _ => 1) q := by
    rw [he σ]
    exact (e σ).tsum_eq _
  simp_rw [ht]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul]
  simp only [Fintype.card_perm, Fintype.card_fin, Nat.cast_prod]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  have hfac (i : Fin (s + 1)) : ((2 * (degree i + 1)).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  simp only [inv_mul_cancel₀ (hfac _), Finset.prod_const_one, one_mul, G]

end TiltedIsing.Impl.Reference.GMT17Native
