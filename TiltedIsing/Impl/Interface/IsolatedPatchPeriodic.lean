-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ExpandedFootprint

/-! # Periodicity and fixed ends of isolated component reconstructions

The proof of Lemma 3.24 [`lem:interface-components`] and §3.3.6 [`sec:interface-perturbed-projected-history`] reconstruct selected whole components
in stage order. Finite repatching preserves the physical periods and
has a common finite slab cutoff. No no-bubble or energy identity is
assumed in these geometric helper results.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+}

/-- The lift of a transverse support is invariant under every physical
period, including when the support wraps around its transverse torus. -/
theorem axisSupportLift_add_physicalPeriod (i : Fin 3)
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i)) (c : Cube) (p : Square) :
    axisPlanePoint i (c + physicalPeriods n Θ₁ Θ₂ p) ∈ axisSupportLift i D ↔
      axisPlanePoint i c ∈ axisSupportLift i D := by
  have he : (QuotientAddGroup.mk (axisPlanePoint i
      (c + physicalPeriods n Θ₁ Θ₂ p)) : AxisSquareTorus n Θ₁ Θ₂ i) =
      QuotientAddGroup.mk (axisPlanePoint i c) := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine ⟨p, ?_⟩
    change axisPlanePoint i (physicalPeriods n Θ₁ Θ₂ p) = _
    fin_cases i <;> ext <;> simp [axisPlanePoint]
  change (QuotientAddGroup.mk _ : AxisSquareTorus n Θ₁ Θ₂ i) ∈ D ↔
    (QuotientAddGroup.mk _ : AxisSquareTorus n Θ₁ Θ₂ i) ∈ D
  rw [he]

/-- Enlarging the finite slab cutoff preserves its configurations. -/
theorem interfaceTiltedConfigs_mono {a b : ℕ} (hab : a ≤ b)
    {σ : Cube → Bool} (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ a) :
    σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ b := by
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  refine ⟨hσ.1, ?_, ?_⟩
  · intro c hc
    apply hσ.2.1 c
    unfold TiltedIsing.InBottomSlab at *
    linarith
  · intro c hc
    apply hσ.2.2 c
    unfold TiltedIsing.InTopSlab at *
    linarith

/-- A rebased finite patch equals the selected state on a retained
support, even if the new reference differs elsewhere. -/
theorem rebaseAxisDefectPatch_eq_on_support {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ)) (hF : AxisDefectFamilySeparated F)
    (τ' : Cube → Bool) (d : AxisTorusDefect n Θ₁ Θ₂ i τ) (hd : d ∈ F)
    (c : Cube) (hc : axisPlanePoint i c ∈ axisSupportLift i d.support) :
    rebaseAxisDefectPatch F hF τ' c = d.configuration c := by
  rw [rebaseAxisDefectPatch, if_pos ⟨d, hd, hc⟩]
  exact combineAxisDefectFamily_eq_on_support F hF d hd c hc

/-- Repatching finitely many periodic fixed-end states over a periodic
fixed-end reference again has the same physical periods and fixed ends.
The common cutoff is obtained from a finite maximum, without a bound on
individual transition heights (§3.3.6 [`sec:interface-perturbed-projected-history`]). -/
theorem rebaseAxisDefectPatch_periodic {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ)) (hF : AxisDefectFamilySeparated F)
    (τ' : PeriodicTorusSurface n Θ₁ Θ₂) :
    ∃ M : ℕ, rebaseAxisDefectPatch F hF τ'.1 ∈
      TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  let cutoff := fun d : AxisTorusDefect n Θ₁ Θ₂ i τ => d.periodicBubbleFree.choose
  let M := max τ'.property.choose (F.sup cutoff)
  have hnew : τ'.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    interfaceTiltedConfigs_mono (le_max_left _ _) τ'.property.choose_spec
  have hstate (d : AxisTorusDefect n Θ₁ Θ₂ i τ) (hd : d ∈ F) :
      d.configuration ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    interfaceTiltedConfigs_mono
      ((Finset.le_sup (f := cutoff) hd).trans (le_max_right _ _))
      d.periodicBubbleFree.choose_spec.1
  have hp (c : Cube) (p : Square) :
      rebaseAxisDefectPatch F hF τ'.1 (c + physicalPeriods n Θ₁ Θ₂ p) =
        rebaseAxisDefectPatch F hF τ'.1 c := by
    by_cases hc : ∃ d ∈ F, axisPlanePoint i c ∈ axisSupportLift i d.support
    · obtain ⟨d, hd, hc⟩ := hc
      rw [rebaseAxisDefectPatch_eq_on_support F hF _ d hd c hc,
        rebaseAxisDefectPatch_eq_on_support F hF _ d hd _
          ((axisSupportLift_add_physicalPeriod i d.support c p).mpr hc)]
      apply spin_eq_of_period n Θ₁ Θ₂ M d.configuration (hstate d hd)
      apply (mem_physicalLattice n Θ₁ Θ₂ _).mp
      exact ⟨-p, by simp⟩
    · have hs : ¬ ∃ d ∈ F, axisPlanePoint i
          (c + physicalPeriods n Θ₁ Θ₂ p) ∈ axisSupportLift i d.support := by
        rintro ⟨d, hd, hdc⟩
        exact hc ⟨d, hd, (axisSupportLift_add_physicalPeriod i d.support c p).mp hdc⟩
      rw [rebaseAxisDefectPatch, if_neg hs, rebaseAxisDefectPatch, if_neg hc]
      apply spin_eq_of_period n Θ₁ Θ₂ M τ'.1 hnew
      apply (mem_physicalLattice n Θ₁ Θ₂ _).mp
      exact ⟨-p, by simp⟩
  refine ⟨M, ?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩
    constructor
    · simpa [physicalPeriods, sub_eq_add_neg, Prod.mk_add_mk] using hp (x, y, z) (1, 0)
    · simpa [physicalPeriods, sub_eq_add_neg, Prod.mk_add_mk] using hp (x, y, z) (0, 1)
  · intro c hc
    by_cases hs : ∃ d ∈ F, axisPlanePoint i c ∈ axisSupportLift i d.support
    · obtain ⟨d, hd, hs⟩ := hs
      rw [rebaseAxisDefectPatch_eq_on_support F hF _ d hd c hs]
      exact (hstate d hd).2.1 c hc
    · rw [rebaseAxisDefectPatch, if_neg hs]
      exact hnew.2.1 c hc
  · intro c hc
    by_cases hs : ∃ d ∈ F, axisPlanePoint i c ∈ axisSupportLift i d.support
    · obtain ⟨d, hd, hs⟩ := hs
      rw [rebaseAxisDefectPatch_eq_on_support F hF _ d hd c hs]
      exact (hstate d hd).2.2 c hc
    · rw [rebaseAxisDefectPatch, if_neg hs]
      exact hnew.2.2 c hc

variable {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- Every stage of a raw whole-component restriction lies in the same
tilted sector. This supplies fixed ends and physical periodicity for
isolated projection estimates; it does not claim independent deletion. -/
theorem interfaceRestrictedStages_periodic
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    (∃ M : ℕ, interfaceRestrictedIntermediate X.lower X.verticalDefects keep ∈
      TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) ∧
    (∃ M : ℕ, interfaceRestrictedOutput X.lower X.verticalDefects keep ∈
      TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) ∧
    (∃ M : ℕ, interfaceRestrictedInterface X keep ∈
      TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) := by
  have hH := rebaseAxisDefectPatch_periodic
    (interfaceRetainedOuterDefects X.lower X.verticalDefects keep)
    (interfaceRetainedOuterDefects_separated X.lower X.verticalDefects keep) φ
  have hHe : rebaseAxisDefectPatch
      (interfaceRetainedOuterDefects X.lower X.verticalDefects keep)
      (interfaceRetainedOuterDefects_separated X.lower X.verticalDefects keep) φ.1 =
      interfaceRestrictedIntermediate X.lower X.verticalDefects keep := by
    funext c
    exact rebaseAxisDefectPatch_eq_of_reference_eq _ _ _ _ rfl
  rw [hHe] at hH
  have hS := rebaseAxisDefectPatch_periodic
    (interfaceRetainedInnerDefects X.lower X.verticalDefects keep)
    (interfaceRetainedInnerDefects_separated X.lower X.verticalDefects keep) ⟨_, hH⟩
  have hI := rebaseAxisDefectPatch_periodic
    (interfaceRetainedVerticalDefects X keep)
    (interfaceRetainedVerticalDefects_separated X keep) ⟨_, hS⟩
  exact ⟨hH, hS, hI⟩

end
end TiltedIsing.Impl.Interface
