-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityHmsosTransport

/-! # Source HMSOS activity determined by the intrinsic torus footprint

Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]; the proof of Lemma 4.10 [`lem:periodic-locality`]. This uses the `periodicHmsosDefectActivity`, with both transverse monotonicities.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable
local instance g101HmsosActivityTransverseEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- The source periodic HMSOS activity is invariant under intrinsic local
height transport, with no large-period or embedded-support hypothesis. -/
theorem periodicHmsosDefectActivity_eq_of_localHeight {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (K : ℤ) (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hheight : ∀ x,
      QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D →
      ψ.height (x + (K, K)) = φ.height x + K) :
    periodicHmsosDefectActivity φ β D =
      periodicHmsosDefectActivity ψ β (periodicLocalitySupportTranslation K D) := by
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let h := φ.quotientHeight
  let g := ψ.quotientHeight
  have hh : HMSOSLocalMonotonicity (sosSpin h.val) := by
    rw [show sosSpin h.val = φ.sortSpin from φ.quotientHeight_spin]
    exact hmsosLocalMonotonicity_of_monotone3 φ.sortSpin φ.sortSpin_monotone
  have hg : HMSOSLocalMonotonicity (sosSpin g.val) := by
    rw [show sosSpin g.val = ψ.sortSpin from ψ.quotientHeight_spin]
    exact hmsosLocalMonotonicity_of_monotone3 ψ.sortSpin ψ.sortSpin_monotone
  have heq : ∀ x ∈ nbhd1 (quotientSupportLift Q
      (periodicLocalitySupportTranslation K D : Set (TransverseTorus n Θ₁ Θ₂))),
      (quotientDiagonalShiftHeight Q (-K) h).val x = g.val x := by
    intro x hx
    have hx2 : x ∈ nbhd2 (quotientSupportLift Q
        (periodicLocalitySupportTranslation K D : Set (TransverseTorus n Θ₁ Θ₂))) :=
      (show sqStarDistToSet x (quotientSupportLift Q
        (periodicLocalitySupportTranslation K D : Set (TransverseTorus n Θ₁ Θ₂))) ≤ 1 from hx).trans
          (by norm_num)
    have hN := nbhd2_mem_periodicFootprintNeighborhood _ x hx2
    have hhe := periodicReference_localHeight_inverse φ ψ D K hheight x hN
    change φ.height (x + (-K, -K)) - -K = ψ.height x
    omega
  have hs : quotientDiagonalShiftSupport Q (-K) (D : Set (TransverseTorus n Θ₁ Θ₂)) =
      (periodicLocalitySupportTranslation K D : Set (TransverseTorus n Θ₁ Θ₂)) :=
    quotientDiagonalShiftSupport_eq_periodicTranslation K D
  change quotientHmsosDefectActivity β Q h (D : Set (TransverseTorus n Θ₁ Θ₂)) =
    quotientHmsosDefectActivity β Q g
      (periodicLocalitySupportTranslation K D : Set (TransverseTorus n Θ₁ Θ₂))
  calc
    _ = quotientHmsosDefectActivity β Q (quotientDiagonalShiftHeight Q (-K) h)
        (quotientDiagonalShiftSupport Q (-K) (D : Set (TransverseTorus n Θ₁ Θ₂))) :=
      quotientHmsosDefectActivity_diagonalShift β Q (-K) h _
    _ = quotientHmsosDefectActivity β Q (quotientDiagonalShiftHeight Q (-K) h)
        (periodicLocalitySupportTranslation K D : Set (TransverseTorus n Θ₁ Θ₂)) := by rw [hs]
    _ = _ := quotientHmsosDefectActivity_eq_of_localHeight β Q _ g _ heq
      (diagonalShiftHeight_localMonotonicity (-K) h.val hh) hg

end
end TiltedIsing.Impl.RG
