-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Tactic

/-! # Boundary reconstruction away from a completely aligned spectrum

 Mixing two unequal signed momenta preserves
reciprocal conservation and moves them into the interior of the low
ball. Continuity then recovers their original boundary values.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Signed momentum in the Euclidean complex chart. -/
@[expose] noncomputable def jetSignedComplex (α : Fin 4) (q : ℂ) : ℂ := jetLabelSign α • q

/-- Changing the black/white sign twice is the identity. -/
@[simp] theorem jetSignedComplex_self (α : Fin 4) (q : ℂ) :
    jetSignedComplex α (jetSignedComplex α q) = q := by
  fin_cases α <;> simp [jetSignedComplex, jetLabelSign]

/-- The black/white sign preserves the Euclidean radius. -/
@[simp] theorem jetSignedComplex_norm (α : Fin 4) (q : ℂ) :
    ‖jetSignedComplex α q‖ = ‖q‖ := by
  fin_cases α <;> simp [jetSignedComplex, jetLabelSign]

/-- Complex signed totals and the existing real momentum total coincide. -/
theorem jetQuasiMomentum_complex {n : ℕ} (α : Fin n → Fin 4) (q : Fin n → ℂ) :
    jetQuasiMomentum α (fun i => ((q i).re, (q i).im)) =
      ((∑ i, jetSignedComplex (α i) (q i)).re,
        (∑ i, jetSignedComplex (α i) (q i)).im) := by
  ext <;> simp [jetQuasiMomentum, jetSignedComplex, Prod.fst_sum, Prod.snd_sum]

/-- Every physical spectrum containing two distinct signed momenta
is recovered, including points on the closed low-ball boundary. -/
theorem JetKernel.LowEquivalent.symbol_eq_of_signed_ne
    {p : Fin 2 → ℝ × ℝ} {R κ ρ s : ℝ} {K L : JetKernel p}
    (h : K.LowEquivalent R L) (hR : 0 < R) (hRπ : R < Real.pi)
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℂ)
    (hq : JetPhysicalCarrier p R α (fun i => ((q i).re, (q i).im)))
    (hne : ∃ i j, jetSignedComplex (α i) (q i) ≠ jetSignedComplex (α j) (q j)) :
    K.symbol (n + 1) α (fun i => ((q i).re, (q i).im)) =
      L.symbol (n + 1) α (fun i => ((q i).re, (q i).im)) := by
  obtain ⟨i, j, hij⟩ := hne
  have hijn : i ≠ j := by intro he; subst j; exact hij rfl
  let π := Equiv.swap i j
  let r := fun a => jetSignedComplex (α a) (q a)
  let qt := fun (t : ℝ) (a : Fin (n + 2)) =>
    jetSignedComplex (α a) ((1 - t) • r a + t • r (π a))
  have hqn (a : Fin (n + 2)) : ‖q a‖ ≤ R := by
    simpa only [← jetComplexCoordinates_norm, Complex.eta] using hq.1 a
  have hqt (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      JetPhysicalCarrier p R α (fun a => ((qt t a).re, (qt t a).im)) := by
    have hnorm (a : Fin (n + 2)) : ‖qt t a‖ ≤ R := by
      rw [show qt t a = jetSignedComplex (α a) ((1 - t) • r a + t • r (π a)) from rfl,
        jetSignedComplex_norm]
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
        Real.norm_of_nonneg ht.1.le]
      have hr (b : Fin (n + 2)) : ‖r b‖ ≤ R := by simpa [r] using hqn b
      nlinarith [mul_le_mul_of_nonneg_left (hr a) (show 0 ≤ 1 - t by linarith [ht.2]),
        mul_le_mul_of_nonneg_left (hr (π a)) ht.1.le]
    refine ⟨fun a => by
      simpa only [← jetComplexCoordinates_norm, Complex.eta] using hnorm a, ?_⟩
    have hsum : (∑ a, jetSignedComplex (α a) (qt t a)) = ∑ a, r a := by
      simp only [qt, jetSignedComplex_self, Finset.sum_add_distrib, ← Finset.smul_sum]
      rw [Equiv.sum_comp π r]
      module
    rw [jetPhysicalMomentum_sum, jetQuasiMomentum_complex, hsum]
    have hc := hq.2
    rw [jetPhysicalMomentum_sum, jetQuasiMomentum_complex] at hc
    exact hc
  have hinterior (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : ∃ a, ‖qt t a‖ < R := by
    refine ⟨i, ?_⟩
    change ‖jetSignedComplex (α i) ((1 - t) • r i + t • r (π i))‖ < R
    rw [jetSignedComplex_norm]
    apply norm_combo_lt_of_ne (by simpa [r] using hqn i)
      (by simpa [r] using hqn (π i)) ?_ (by linarith [ht.2]) ht.1 (by ring)
    simpa [π, r] using hij
  have hcont : Continuous (fun t : ℝ => fun a : Fin (n + 2) =>
      ((qt t a).re, (qt t a).im)) := by
    unfold qt jetSignedComplex
    fun_prop
  have hcK := (hK.symbol_continuous hκ hρ hs n α).comp hcont
  have hcL := (hL.symbol_continuous hκ hρ hs n α).comp hcont
  have heq : Set.Ioo (0 : ℝ) 1 ⊆
      {t | K.symbol (n + 1) α (fun a => ((qt t a).re, (qt t a).im)) =
        L.symbol (n + 1) α (fun a => ((qt t a).re, (qt t a).im))} := by
    intro t ht
    exact h.symbol_eq_of_interior hR hRπ hK hL hκ hρ hs n α (qt t)
      (hqt t ht) (hinterior t ht)
  have hz : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, by norm_num⟩
  have hh := (closure_minimal heq (isClosed_eq hcK hcL)) hz
  have hqt0 : qt 0 = q := by
    funext a
    simp [qt, r]
  change K.symbol (n + 1) α (fun a => ((qt 0 a).re, (qt 0 a).im)) =
    L.symbol (n + 1) α (fun a => ((qt 0 a).re, (qt 0 a).im)) at hh
  simpa only [hqt0] using hh

end TiltedIsing.Impl.RG
