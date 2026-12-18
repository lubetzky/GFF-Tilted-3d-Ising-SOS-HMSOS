-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCanonicalPressureAffinity
import Mathlib.Tactic

/-! # The canonical affinity bound survives finite-window local convergence -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Filter Topology MeasureTheory
open scoped Classical

/-- The orientation cylinder probability is the sum of the real matching
probabilities in the associated restriction fiber. -/
theorem coefficientRgCanonicalCylinderMass_eq_fiberSum
    {T : RGTorusShape} (P : PMF (RGTorusPerfectEdgeMatching T))
    (S : Finset HexVertex) (η : {v : HexVertex // v ∈ S} → Fin 3) :
    coefficientRgCanonicalCylinderMass P S η =
      ∑ M ∈ Finset.univ.filter (fun M : RGTorusPerfectEdgeMatching T =>
        (fun v : {v : HexVertex // v ∈ S} =>
          rgTorusPerfectMatchingOrientationAt M
            (quotientHex (rgPeriodLattice T.basis) v.1)) = η), (P M).toReal := by
  classical
  unfold coefficientRgCanonicalCylinderMass coefficientRgPMFEventMass
  have hne (M : RGTorusPerfectEdgeMatching T) :
      (if coefficientRgTorusOrientationCylinder M S η then P M else 0) ≠ ⊤ :=
    by split <;> simp [PMF.apply_ne_top]
  rw [ENNReal.toReal_sum (fun M _ => hne M)]
  rw [Finset.sum_filter]
  have huniv : @Finset.univ (RGTorusPerfectEdgeMatching T) (Fintype.ofFinite _) =
      Finset.univ := by ext M; simp
  rw [huniv]
  apply Finset.sum_congr rfl
  intro M _
  have hiff : coefficientRgTorusOrientationCylinder M S η ↔
      (fun v : {v : HexVertex // v ∈ S} =>
        rgTorusPerfectMatchingOrientationAt M (quotientHex (rgPeriodLattice T.basis) v.1)) =
        η := by rw [funext_iff]; rfl
  by_cases h : coefficientRgTorusOrientationCylinder M S η <;> simp [h, ← hiff]

/-- Project the actual equal-density affinity bound onto a fixed finite
orientation window (the proof of Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem coefficientRgCanonicalWindowAffinity_lower_of_density
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {U : Set (ℝ × ℝ)} {NP : ℕ}
    (data : CoefficientRgCanonicalPressureTailData F hβ hξ U NP)
    (T : RGTorusShape) (hT : T ∈ F.tori) (hne : Nonempty (RGTorusPerfectEdgeMatching T))
    (hsize : NP ≤ (T.scale : ℕ))
    {u v : ℝ × ℝ} (hu : u ∈ U) (hv : v ∈ U)
    (hd : ∀ i : Fin 3, Transfer.lozengeOrientationDensity (data.law u hu) i =
      Transfer.lozengeOrientationDensity (data.law v hv) i)
    (S : Finset HexVertex) :
    Real.exp (-2 * data.pressure_error_constant) ≤
      ∑ η : {v : HexVertex // v ∈ S} → Fin 3, Real.sqrt
        (coefficientRgCanonicalCylinderMass
          (coefficientRgCanonicalLaw F hβ hξ T hT (data.weights u hu) hne) S η *
         coefficientRgCanonicalCylinderMass
          (coefficientRgCanonicalLaw F hβ hξ T hT (data.weights v hv) hne) S η) := by
  let P := coefficientRgCanonicalLaw F hβ hξ T hT (data.weights u hu) hne
  let Q := coefficientRgCanonicalLaw F hβ hξ T hT (data.weights v hv) hne
  let f (M : RGTorusPerfectEdgeMatching T) (a : {x : HexVertex // x ∈ S}) : Fin 3 :=
    rgTorusPerfectMatchingOrientationAt M (quotientHex (rgPeriodLattice T.basis) a.1)
  have h := coefficientRgAffinity_le_fiberSums f (fun M => (P M).toReal) (fun M => (Q M).toReal)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
  change _ ≤ ∑ η : {v : HexVertex // v ∈ S} → Fin 3,
    Real.sqrt (coefficientRgCanonicalCylinderMass P S η * coefficientRgCanonicalCylinderMass Q S η)
  refine (coefficientRgCanonicalLaw_affinity_lower_of_density data T hT hne hsize hu hv hd).trans
    (h.trans_eq ?_)
  apply Finset.sum_congr rfl
  intro η _
  rw [coefficientRgCanonicalCylinderMass_eq_fiberSum, coefficientRgCanonicalCylinderMass_eq_fiberSum]
  congr 1
  apply congrArg₂ (· * ·)
  all_goals
    apply Finset.sum_congr
    · ext M
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    · intros
      rfl

/-- Joint convergence along one torus sequence preserves the finite-window
affinity bound, since the window has finitely many patterns. The two
laws are the canonical laws in the same pressure chart (the proof of Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem coefficientRgCanonicalLimitWindowAffinity_lower_of_convergence
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {U : Set (ℝ × ℝ)} {NP : ℕ}
    (data : CoefficientRgCanonicalPressureTailData F hβ hξ U NP)
    (T : ℕ+ → RGTorusShape) (hT : ∀ n, T n ∈ F.tori)
    (ht : Tendsto (fun n => ((T n).scale : ℕ)) atTop atTop)
    (hne : ∀ n, Nonempty (RGTorusPerfectEdgeMatching (T n)))
    {u v : ℝ × ℝ} (hu : u ∈ U) (hv : v ∈ U)
    (hd : ∀ i : Fin 3, Transfer.lozengeOrientationDensity (data.law u hu) i =
      Transfer.lozengeOrientationDensity (data.law v hv) i)
    (S : Finset HexVertex)
    (hlocal : ∀ (r : ℝ × ℝ) (hr : r ∈ U), r = u ∨ r = v →
      ∀ η : {x : HexVertex // x ∈ S} → Fin 3,
        Tendsto (fun n =>
          coefficientRgCanonicalCylinderMass
            (coefficientRgCanonicalLaw F hβ hξ (T n) (hT n)
              (data.weights r hr) (hne n)) S η) atTop
          (𝓝 ((data.law r hr).measure.real
            {M | ∀ x : {x : HexVertex // x ∈ S}, M.val x.1 = η x}))) :
    Real.exp (-2 * data.pressure_error_constant) ≤
      ∑ η : {x : HexVertex // x ∈ S} → Fin 3, Real.sqrt
        ((data.law u hu).measure.real
          {M | ∀ x : {x : HexVertex // x ∈ S}, M.val x.1 = η x} *
         (data.law v hv).measure.real
          {M | ∀ x : {x : HexVertex // x ∈ S}, M.val x.1 = η x}) := by
  have hlim := tendsto_finsetSum (Finset.univ : Finset ({x : HexVertex // x ∈ S} → Fin 3))
    (fun η _ => (Real.continuous_sqrt.tendsto _).comp
      ((hlocal u hu (Or.inl rfl) η).mul (hlocal v hv (Or.inr rfl) η)))
  apply ge_of_tendsto hlim
  filter_upwards [ht.eventually_ge_atTop NP] with n hn
  exact coefficientRgCanonicalWindowAffinity_lower_of_density
    data (T n) (hT n) (hne n) hn hu hv hd S

/-! ## Statement

The projection records the actual orientation at each vertex in a fixed
window. Each finite fiber is the corresponding canonical cylinder
event. Projection increases affinity. Both local limits use the same
tori and fixed RG completion, so the finite inequality applies along the cofinal tail
before passing to the limit.
-/

end TiltedIsing.Impl.RG
