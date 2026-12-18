-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceTorusReconstruction
import Mathlib.Tactic

/-!
# Periodizing a Fourier symbol without aliasing

The radius in the proof of Lemma 5.19 [`lem:all-order-reference-sampling`] is less than one reciprocal-lattice spacing, not
necessarily less than half a spacing. Thus a single central-chart lift is insufficient.
The nine translates below give its genuine periodization on the two-dimensional torus.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Set
open scoped FourierTransform

/-- The nine possible translates of a symbol supported in (-1,1)²,
for representatives in [-1/2,1/2]² (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
noncomputable def referencePeriodize (f : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  ∑ a ∈ ({-1, 0, 1} : Finset ℤ), ∑ b ∈ ({-1, 0, 1} : Finset ℤ),
    f ![x 0 + a, x 1 + b]

/-- Torus periodization of the compact spectral symbol. -/
noncomputable def referencePeriodizedTorus (f : (Fin 2 → ℝ) → ℂ)
    (x : UnitAddTorus (Fin 2)) : ℂ :=
  referencePeriodize f (fun i => infraredCentralRep (x i))

private theorem periodize_expand (f : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) :
    referencePeriodize f x =
      f ![x 0 - 1, x 1 - 1] + f ![x 0 - 1, x 1] + f ![x 0 - 1, x 1 + 1] +
      (f ![x 0, x 1 - 1] + f ![x 0, x 1] + f ![x 0, x 1 + 1]) +
      (f ![x 0 + 1, x 1 - 1] + f ![x 0 + 1, x 1] + f ![x 0 + 1, x 1 + 1]) := by
  norm_num [referencePeriodize, sub_eq_add_neg] <;> ring

/-- Periodization has matching values on the identified opposite faces. -/
theorem referencePeriodize_faces (f : (Fin 2 → ℝ) → ℂ)
    (hz : ∀ x, (∃ i, 1 ≤ |x i|) → f x = 0) (y : ℝ) :
    referencePeriodize f ![-(1/2 : ℝ), y] = referencePeriodize f ![1/2, y] ∧
    referencePeriodize f ![y, -(1/2 : ℝ)] = referencePeriodize f ![y, 1/2] := by
  have hleft (t : ℝ) : f ![-(3/2 : ℝ), t] = 0 := hz _ ⟨0, by norm_num⟩
  have hright (t : ℝ) : f ![(3/2 : ℝ), t] = 0 := hz _ ⟨0, by norm_num⟩
  have hbottom (t : ℝ) : f ![t, -(3/2 : ℝ)] = 0 := hz _ ⟨1, by norm_num⟩
  have htop (t : ℝ) : f ![t, (3/2 : ℝ)] = 0 := hz _ ⟨1, by norm_num⟩
  constructor <;> simp only [periodize_expand, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] <;> norm_num <;>
    simp only [hleft, hright, hbottom, htop, zero_add, add_zero] <;> abel

/-- On the closed central square the torus definition equals the nine-translate formula. -/
theorem referencePeriodizedTorus_coe (f : (Fin 2 → ℝ) → ℂ)
    (hz : ∀ x, (∃ i, 1 ≤ |x i|) → f x = 0)
    (x : Fin 2 → ℝ) (hx : ∀ i, x i ∈ Icc (-(1/2 : ℝ)) (1/2)) :
    referencePeriodizedTorus f (fun i => (x i : UnitAddCircle)) = referencePeriodize f x := by
  have hrep (i : Fin 2) : infraredCentralRep (x i : UnitAddCircle) =
      if x i = -(1/2 : ℝ) then 1/2 else x i := by
    split_ifs with h
    · rw [h]
      have he : ((-(1/2 : ℝ)) : UnitAddCircle) = ((1/2 : ℝ) : UnitAddCircle) := by
        have hh := AddCircle.coe_add_period (1 : ℝ) (-(1/2 : ℝ))
        norm_num at hh
        exact hh.symm
      change infraredCentralRep (-((1/2 : ℝ) : UnitAddCircle)) = _
      rw [he]
      exact infraredCentralRep_coe (by norm_num) le_rfl
    · exact infraredCentralRep_coe (lt_of_le_of_ne (hx i).1 (Ne.symm h)) (hx i).2
  unfold referencePeriodizedTorus
  have he (v : Fin 2 → ℝ) : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [he (fun i => infraredCentralRep (x i : UnitAddCircle))]
  simp only [hrep]
  by_cases h0 : x 0 = -(1/2 : ℝ) <;> by_cases h1 : x 1 = -(1/2 : ℝ)
  · simp only [h0, h1, ↓reduceIte]
    rw [← (referencePeriodize_faces f hz (1/2)).1,
      ← (referencePeriodize_faces f hz (-(1/2))).2]
    congr 1
    ext i; fin_cases i <;> simp [h0, h1]
  · simp only [h0, h1, ↓reduceIte]
    rw [← (referencePeriodize_faces f hz (x 1)).1]
    congr 1
    ext i; fin_cases i <;> simp [h0]
  · simp only [h0, h1, ↓reduceIte]
    rw [← (referencePeriodize_faces f hz (x 0)).2]
    congr 1
    ext i; fin_cases i <;> simp [h1]
  · simp only [h0, h1, ↓reduceIte]
    rw [← he x]

/-- The nine translates make the periodic symbol continuous at the chart seams. -/
theorem referencePeriodizedTorus_continuous {f : (Fin 2 → ℝ) → ℂ}
    (hf : Continuous f) (hz : ∀ x, (∃ i, 1 ≤ |x i|) → f x = 0) :
    Continuous (referencePeriodizedTorus f) := by
  let Q : (Fin 2 → Icc (-(1/2 : ℝ)) (1/2)) → UnitAddTorus (Fin 2) :=
    fun x i => ((x i).1 : UnitAddCircle)
  have hQc : Continuous Q := by
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp (continuous_apply i))
  have hQs : Function.Surjective Q := by
    intro x
    let y := fun i => AddCircle.equivIoc 1 (-(1/2 : ℝ)) (x i)
    refine ⟨fun i => ⟨(y i).1, (y i).2.1.le, by have := (y i).2.2; linarith⟩, ?_⟩
    funext i
    exact (AddCircle.equivIoc 1 (-(1/2 : ℝ))).symm_apply_apply (x i)
  rw [(Topology.IsQuotientMap.of_surjective_continuous hQs hQc).continuous_iff]
  have heq : referencePeriodizedTorus f ∘ Q =
      fun x => referencePeriodize f (fun i => (x i).1) := by
    funext x
    exact referencePeriodizedTorus_coe f hz _ (fun i => (x i).2)
  rw [heq]
  unfold referencePeriodize
  fun_prop

/-- There is only the zero reciprocal term at zero, even if the spectral support extends
beyond the half-spacing central chart. -/
theorem referencePeriodizedTorus_zero (f : (Fin 2 → ℝ) → ℂ)
    (hz : ∀ x, (∃ i, 1 ≤ |x i|) → f x = 0) :
    referencePeriodizedTorus f 0 = f 0 := by
  have hc := referencePeriodizedTorus_coe f hz (0 : Fin 2 → ℝ)
    (fun _ => by constructor <;> norm_num)
  change referencePeriodizedTorus f 0 = referencePeriodize f 0 at hc
  rw [hc, periodize_expand]
  have hz0 (x y : ℝ) (h : 1 ≤ |x| ∨ 1 ≤ |y|) : f ![x, y] = 0 := by
    rcases h with h | h
    · exact hz _ ⟨0, h⟩
    · exact hz _ ⟨1, h⟩
  norm_num only [Pi.zero_apply, zero_sub, zero_add] at *
  simp only [hz0 (-1) (-1) (by norm_num), hz0 (-1) 0 (by norm_num),
    hz0 (-1) 1 (by norm_num), hz0 0 (-1) (by norm_num), hz0 0 1 (by norm_num),
    hz0 1 (-1) (by norm_num), hz0 1 0 (by norm_num), hz0 1 1 (by norm_num), zero_add, add_zero]
  congr 1
  ext i; fin_cases i <;> rfl

/-- Fourier reconstruction of the genuine periodization is the analytic no-alias identity.
The summability premise belongs only to this helper; for graph amplitudes it is supplied
by their Schwartz decay (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem referencePeriodizedTorus_tsum_of_summable {f : (Fin 2 → ℝ) → ℂ}
    (hf : Continuous f) (hz : ∀ x, (∃ i, 1 ≤ |x i|) → f x = 0)
    (hs : Summable (UnitAddTorus.mFourierCoeff (referencePeriodizedTorus f))) :
    ∑' n, UnitAddTorus.mFourierCoeff (referencePeriodizedTorus f) n = f 0 := by
  let F : C(UnitAddTorus (Fin 2), ℂ) := ⟨_, referencePeriodizedTorus_continuous hf hz⟩
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := F) hs 0
  have heq : (∑' n, UnitAddTorus.mFourierCoeff (referencePeriodizedTorus f) n) = F 0 := by
    simpa [F, UnitAddTorus.mFourier] using h.tsum_eq
  exact heq.trans (referencePeriodizedTorus_zero f hz)

end TiltedIsing.Impl.RG
