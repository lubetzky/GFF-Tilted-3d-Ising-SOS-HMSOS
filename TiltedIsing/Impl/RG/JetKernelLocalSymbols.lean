-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOnsiteSymbol
import Mathlib.Tactic

/-! # Exact symbols of local endpoints (§5.4.1 [`sec:infrared-scales`]) -/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- With distinct field labels, an on-site determinant selects exactly
one derivative word. -/
theorem jetWordDelta_sameLabels {n : ℕ} (α : Fin n → Fin 4)
    (hα : Function.Injective α) (r m : Fin n → JetMultiIndex) :
    jetWordDelta (fun i => (α i, r i)) (fun i => (α i, m i)) =
      if m = r then 1 else 0 := by
  have he : (fun i j => if (α i, m i) = (α j, r j) then (1 : ℂ) else 0) =
      Matrix.diagonal (fun i => if m i = r i then (1 : ℂ) else 0) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [Matrix.diagonal, h, hα.eq_iff]
  rw [jetWordDelta, he, Matrix.det_diagonal]
  by_cases h : m = r
  · subst m
    simp
  · rw [if_neg h]
    have hn : ∃ i, m i ≠ r i := by
      by_contra hh
      push_neg at hh
      exact h (funext hh)
    obtain ⟨i, hi⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- An on-site monomial has zero symbol at every other degree. -/
theorem JetKernel.onsite_symbol_of_degree_ne (p : Fin 2 → ℝ × ℝ)
    (d : ℕ) (hd : 2 ≤ d) (he : Even d) (b : Fin d → JetLeg)
    (hb : InfraredBalancedLabels (fun i => (b i).1))
    (hm : jetWordMomentum p b = 0) (c : ℂ) (n : ℕ) (hn : n + 1 ≠ d)
    (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ) :
    (JetKernel.onsite p d hd he b hb hm c).symbol n α q = 0 := by
  simp [JetKernel.symbol, JetKernel.onsite, hn]

/-- With distinct field labels, the local symbol is its literal jet
multiplier. This includes arbitrary real external momenta. -/
theorem JetKernel.onsite_symbol_sameLabels (p : Fin 2 → ℝ × ℝ)
    (n : ℕ) (hd : 2 ≤ n + 1) (he : Even (n + 1))
    (α : Fin (n + 1) → Fin 4) (hα : Function.Injective α)
    (r : Fin (n + 1) → JetMultiIndex)
    (hb : InfraredBalancedLabels α)
    (hm : jetWordMomentum p (fun i => (α i, r i)) = 0)
    (c : ℂ) (q : Fin (n + 1) → ℝ × ℝ) :
    (JetKernel.onsite p (n + 1) hd he (fun i => (α i, r i)) hb hm c).symbol n α q =
      c * jetWordMultiplier α r q := by
  rw [(JetKernel.onsite_isOnsite p (n + 1) hd he _ hb hm c).symbol_eq]
  simp only [JetKernel.onsite_value, forall_const, ite_true,
    jetWordDelta_sameLabels α hα r, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp

/-- Field labels of the canonical same-flavor quadratic. -/
@[expose] def jetQuadraticLabels (w : Fin 2) : Fin 2 → Fin 4 :=
  ![jetBlackLabel w, jetWhiteLabel w]

/-- The same-flavor quadratic labels are distinct. -/
theorem jetQuadraticLabels_injective (w : Fin 2) :
    Function.Injective (jetQuadraticLabels w) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [jetQuadraticLabels, jetBlackLabel, jetWhiteLabel]

/-- Derivative word of the local quadratic. -/
@[expose] def jetQuadraticDerivatives (m : JetMultiIndex) : Fin 2 → JetMultiIndex :=
  ![JetMultiIndex.zero, m]

/-- The unpinned local quadratic has exactly its expected symbol. -/
theorem jetLocalQuadratic_symbol (p : Fin 2 → ℝ × ℝ) (w : Fin 2)
    (m : JetMultiIndex) (c : ℂ) (q : Fin 2 → ℝ × ℝ) :
    (jetLocalQuadratic p w m c).symbol 1 (jetQuadraticLabels w) q =
      c * jetLegMultiplier (jetWhiteLabel w) m (q 1) := by
  have hb : (fun i => (jetQuadraticLabels w i, jetQuadraticDerivatives m i)) =
      jetQuadraticWord w m := by funext i; fin_cases i <;> rfl
  have hα : (fun i => (jetQuadraticWord w m i).1) = jetQuadraticLabels w := by
    funext i; fin_cases i <;> rfl
  have hh := JetKernel.onsite_symbol_sameLabels p 1 (by decide) (by decide)
    (jetQuadraticLabels w) (jetQuadraticLabels_injective w)
    (jetQuadraticDerivatives m)
    (by rw [← hα]; exact jetQuadraticWord_balanced w m)
    (by rw [hb]; exact jetQuadraticWord_momentum p w m) c q
  simp only [hb] at hh
  have hmul : jetWordMultiplier (jetQuadraticLabels w) (jetQuadraticDerivatives m) q =
      jetLegMultiplier (jetWhiteLabel w) m (q 1) := by
    unfold jetWordMultiplier
    rw [Fin.prod_univ_two]
    simp [jetQuadraticLabels, jetQuadraticDerivatives]
  rw [hmul] at hh
  exact hh

/-- The local quartic has the constant symbol λ. -/
theorem jetLocalQuartic_symbol (p : Fin 2 → ℝ × ℝ) (c : ℂ)
    (q : Fin 4 → ℝ × ℝ) :
    (jetLocalQuartic p c).symbol 3 id q = c := by
  have hh := JetKernel.onsite_symbol_sameLabels p 3 (by decide) (by decide)
    id Function.injective_id (fun _ => JetMultiIndex.zero)
    jetQuarticWord_balanced (jetQuarticWord_momentum p) c q
  unfold jetLocalQuartic jetQuarticWord
  simpa only [jetWordMultiplier, id_eq, jetLegMultiplier_zero,
    Finset.prod_const_one, mul_one] using hh

/-- With a white derivative multiplier, the corrected coefficient is
+i v, giving symbol +v q exactly. -/
theorem jetLocalSlope_symbol (p : Fin 2 → ℝ × ℝ) (w : Fin 2)
    (a : Fin 2) (v : ℂ) (q : Fin 2 → ℝ × ℝ) :
    (jetLocalQuadratic p w (JetMultiIndex.unit a) (Complex.I * v)).symbol 1
      (jetQuadraticLabels w) q = v * (jetMomentumCoordinate (q 1) a : ℂ) := by
  rw [jetLocalQuadratic_symbol, jetLegMultiplier_white_unit]
  calc
    _ = -(Complex.I * Complex.I) * (v * (jetMomentumCoordinate (q 1) a : ℂ)) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

end TiltedIsing.Impl.RG
