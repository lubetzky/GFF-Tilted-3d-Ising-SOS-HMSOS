-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredPivot
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryReindex
import Mathlib.Tactic

/-! # Summation over physical marked pivots -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- Complete occurrence configurations, with a site accompanying the history,
are enumerated by the marked pivot displacement and the relative configurations.
The accompanying site is translated by the same displacement
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
@[expose] noncomputable def sourceRGMarkedPivotSiteEquiv
    {r N : ℕ} {H : Type*} (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length) :
    ((ℤ × ℤ) ×
      (((JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot ×
        {x : Fin (r + 1) → ℤ × ℤ // x root = 0}) × (ℤ × ℤ)) × H)) ≃
      (((Fin N → JetLeg × (ℤ × ℤ)) × (ℤ × ℤ)) × H) :=
  let spatial := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ) a root pivot
  let global := (Equiv.prodComm _ _).trans
    ((spatial.symm.prodCongr (Equiv.refl _)).trans
      (pinnedTranslationEquiv ((a.words root).get (pivot root))))
  let sites : ((ℤ × ℤ) × (ℤ × ℤ)) ≃ ((ℤ × ℤ) × (ℤ × ℤ)) :=
    { toFun := fun tu => (tu.1, tu.2 + tu.1)
      invFun := fun tu => (tu.1, tu.2 - tu.1)
      left_inv := fun tu => Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv := fun tu => Prod.ext rfl (sub_add_cancel _ _) }
  { toFun := fun ⟨t, ⟨yx, u⟩, h⟩ => ((global (t, yx), (sites (t, u)).2), h)
    invFun := fun ⟨⟨z, u⟩, h⟩ =>
      let v := global.symm z
      (v.1, (v.2, (sites.symm (v.1, u)).2), h)
    left_inv := by
      rintro ⟨t, ⟨yx, u⟩, h⟩
      change (let v := global.symm (global (t, yx)); (v.1, (v.2, u + t - v.1), h)) = _
      rw [global.symm_apply_apply]
      change (t, (yx, u + t - t), h) = _
      rw [add_sub_cancel_right]
    right_inv := by
      rintro ⟨⟨z, u⟩, h⟩
      change ((global (global.symm z), u - (global.symm z).1 + (global.symm z).1), h) = _
      rw [global.apply_symm_apply, sub_add_cancel] }

/-- Physical root summation spends the marked endpoint mass once. Ordinary
endpoint budgets can be factored out as a single common multiplier.
The scale factor is retained in the mass at the marked endpoint
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCenteredPivotSum_of_markedMass
    {m : ℕ} {Y : Type*} (pivot : Fin m) (κ s : ℝ)
    (K : (Fin m → JetLeg × (ℤ × ℤ)) → ℝ)
    (F : (ℤ × ℤ) × Y → ℝ) (hF : ∀ u, 0 ≤ F u) (C : ℝ) :
    let mass (z : Fin m → JetLeg × (ℤ × ℤ)) :=
      (s ^ 2)⁻¹ * K z * jetPositionWeight κ s (Fin.cons (0 : ℤ × ℤ) (fun j => (z j).2))
    let massAt (t : ℤ × ℤ) (y : {y : Fin m → JetLeg × (ℤ × ℤ) // (y pivot).2 = 0}) :=
      (s ^ 2)⁻¹ * K (fun j => ((y.val j).1, (y.val j).2 + t)) *
        jetPositionWeight κ s (Fin.cons (-t) (fun j => (y.val j).2))
    Summable mass →
    (∀ t, (Summable (fun y => F (t, y)) ∧ (∑' y, F (t, y)) ≤ C * ∑' y, massAt t y)) →
    Summable F ∧ (∑' u, F u) ≤ C * ∑' z, mass z := by
  intro mass massAt hmass hfiber
  obtain ⟨_, hN, hNsum⟩ := sourceRGCenteredPivotMass_of_markedMass pivot κ s
    (fun z => (s ^ 2)⁻¹ * K z) (by
      simpa only [mass, mul_comm] using hmass)
  have hAt (t : ℤ × ℤ) (y : {y : Fin m → JetLeg × (ℤ × ℤ) // (y pivot).2 = 0}) :
      massAt t y = jetPositionWeight κ s (Fin.cons (-t) (fun j => (y.val j).2)) *
        ((s ^ 2)⁻¹ * K (fun j => ((y.val j).1, (y.val j).2 + t))) := mul_comm _ _
  have hN' : Summable (fun t => ∑' y, massAt t y) := by simpa only [hAt] using hN
  have hsum : (∑' t, ∑' y, massAt t y) = ∑' z, mass z := by
    have hMass (z : Fin m → JetLeg × (ℤ × ℤ)) :
        mass z = jetPositionWeight κ s (Fin.cons 0 (fun j => (z j).2)) * ((s ^ 2)⁻¹ * K z) :=
      mul_comm _ _
    simpa only [hAt, hMass] using hNsum
  obtain ⟨hS, hBound⟩ := sourceRGCenteredPivotSum_of_fiber F hF _ hN' C hfiber
  exact ⟨hS, hBound.trans_eq (congrArg (C * ·) hsum)⟩

end TiltedIsing.Impl.RG
