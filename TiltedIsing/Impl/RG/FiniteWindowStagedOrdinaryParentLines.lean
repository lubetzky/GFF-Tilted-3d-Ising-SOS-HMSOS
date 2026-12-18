-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarCentralTreeChart
import TiltedIsing.Impl.RG.ReferencePlanarNoncentralTreeMass

/-! # Haar mass of the ordinary parent lines of a mixed tree -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- Integrate exactly one parent line per ordinary vertex. An absent
ordinary parent represents a fixed direction vertex, whose position is
included in the line offset. The decreasing rank is the original tree rank
restricted to ordinary vertices. -/
theorem stagedOrdinaryParentLines_lintegral {G : Type*} [MeasurableSpace G] [AddCommGroup G]
    [MeasurableAdd₂ G] [MeasurableSub₂ G] [MeasurableNeg G]
    (μ : Measure G) [SigmaFinite μ] [μ.IsAddRightInvariant] [μ.IsNegInvariant]
    {r : ℕ} (p : Fin r → Option (Fin r)) (rank : Fin r → ℕ)
    (hp : ∀ i j, p i = some j → rank j < rank i)
    (d : Fin r → G) (forward : Fin r → Bool)
    (F : Fin r → G → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    let Δ (y : Fin r → G) (i : Fin r) :=
      if forward i then y i + (d i - (p i).elim 0 y) else (p i).elim 0 y + (d i - y i)
    (∫⁻ y, ∏ i, F i (Δ y i) ∂Measure.pi (fun _ : Fin r => μ)) =
      ∏ i, ∫⁻ x, F i x ∂μ := by
  classical
  intro Δ
  let I := {i : Fin (r + 1) // i ≠ 0}
  let e : Fin r ≃ I := finSuccAboveEquiv 0
  let E := MeasurableEquiv.piCongrLeft (fun _ : I => G) e
  let R : Fin (r + 1) → ℕ := Fin.cons 0 (fun i => rank i + 1)
  let parent (i : I) : Fin (r + 1) := (p (e.symm i)).elim 0 Fin.succ
  have he (i : Fin r) : (e i).val = i.succ := Fin.succAbove_zero_apply i
  have hR (i : I) : R i.val = rank (e.symm i) + 1 := by
    have h := he (e.symm i)
    rw [e.apply_symm_apply] at h
    simp only [h, R, Fin.cons_succ]
  have hr : ∀ i, i ≠ (0 : Fin (r + 1)) → R 0 < R i := by
    intro i hi
    rw [hR ⟨i, hi⟩]
    exact Nat.zero_lt_succ _
  have hParent (i : I) : R (parent i) < R i.val := by
    rw [hR i]
    cases h : p (e.symm i) with
    | none => simp [parent, h, R]
    | some j =>
      simpa only [parent, h, Option.elim_some, R, Fin.cons_succ, Nat.add_lt_add_iff_right] using
        hp (e.symm i) j h
  let Q := Measure.pi (fun _ : I => μ)
  let M := Measure.pi (fun _ : Fin r => μ)
  have hE : MeasurePreserving E M Q := measurePreserving_piCongrLeft (fun _ : I => μ) e
  let x (v : I → G) (j : Fin (r + 1)) := if hj : j ≠ 0 then v ⟨j, hj⟩ else 0
  let D (v : I → G) (i : I) :=
    if forward (e.symm i) then v i + (d (e.symm i) - x v (parent i))
    else x v (parent i) + (d (e.symm i) - v i)
  have hD : MeasurePreserving D Q Q :=
    referencePlanar_measurePreserving_orientedTreeCoordinates μ 0 0 R hr parent hParent
      (fun i => d (e.symm i)) (fun i => forward (e.symm i))
  have hX (y : Fin r → G) (i : Fin r) : x (E y) (parent (e i)) = (p i).elim 0 y := by
    cases h : p i with
    | none => simp [x, parent, h]
    | some j =>
      have hEq : parent (e i) = j.succ := by simp [parent, h]
      rw [hEq]
      have he' : (⟨j.succ, Fin.succ_ne_zero j⟩ : I) = e j := Subtype.ext (he j).symm
      simp only [x, dite_eq_left (Fin.succ_ne_zero j), he', h, Option.elim_some]
      exact MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ : I => G) y j
  let H (v : I → G) := ∏ i, F (e.symm i) (v i)
  have hH : Measurable H :=
    Finset.measurable_prod _ fun i _ => (hF (e.symm i)).comp (measurable_pi_apply i)
  calc
    _ = ∫⁻ y, H (D (E y)) ∂M := by
      apply lintegral_congr
      intro y
      refine Fintype.prod_equiv e _ _ fun i => ?_
      simp only [D, e.symm_apply_apply, hX]
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
    _ = ∫⁻ v, H v ∂Q := (hD.comp hE).lintegral_comp hH
    _ = ∏ i : I, ∫⁻ z, F (e.symm i) z ∂μ :=
      referencePlanar_lintegral_pi_prod μ _ (fun i => hF (e.symm i))
    _ = _ := Fintype.prod_equiv e.symm _ _ (fun _ => rfl)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
