-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalHmsosQuotientHeights
public import TiltedIsing.Impl.Sos.PeriodicFiberHmsosPartition
public import TiltedIsing.Impl.Transfer.PhysicalSosMatchingFibers

/-! # Actual physical fibers and retained quotient states
§6.2.3 [`sec:hmsos-rooting`]. The reference is the actual sorted graph; all carriers
retain the original periods and both unsorted monotonicities. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section

/-- Coordinatewise monotonicity in the two surface conventions. -/
theorem physicalHmsos_monotoneSurface_of_monotone3 (σ : Cube → Bool)
    (hσ : Monotone3 σ) : IsMonotoneSurface σ := by
  have ha (i : Fin 3) : AntitoneIn i σ := by
    intro c
    cases hc : σ (stepCube c i)
    · simp
    · have hh := hσ (stepCube c i) i hc
      have he : stepCube c i - TiltedIsing.unitVec i = c := by
        fin_cases i <;> ext <;> simp [stepCube,setCubeCoord,cubeCoord,TiltedIsing.unitVec]
      rw [he] at hh
      simp [hh]
  exact ⟨ha 0,ha 1,ha 2⟩

/-- The actual sorted reference of a physical height, §6.2.3 [`sec:hmsos-rooting`]. -/
def physicalHmsosReferenceOfHeight {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) : PeriodicFootprintReference n Θ₁ Θ₂ where
  spin := rootingT1Config H.1
  monotone := (rootingT1_surface_conditions n Θ₁ Θ₂ H.1
    (physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ H.2)).1
  ends := (rootingT1_surface_conditions n Θ₁ Θ₂ H.1
    (physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ H.2)).2.1
  periodic := by
    intro c γ hγ
    obtain ⟨a,rfl⟩ := hγ
    obtain ⟨K,hK⟩ := rootingT1_mem_tiltedConfigs_exists n Θ₁ Θ₂ H.1
      (physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ H.2)
    exact tiltedConfigs_periodic_physicalPeriod hK a c

/-- The complete physical preimage of a specified monotone reference,
with no cutoff (§6.2.3 [`sec:hmsos-rooting`]). -/
abbrev PhysicalHmsosReferenceFiber {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :=
  {H : PhysicalHmsosHeightClass n Θ₁ Θ₂ // rootingT1Config H.1 = φ.spin}

/-- The charge height of an actual occupied graph is the original height. -/
theorem physicalHmsos_columnHeight_occupied (H : Square → ℤ) (x : Square) :
    TiltedIsing.columnHeight (occupiedCubeConfiguration H) x = H x := by
  rw [← charge_column_eq_columnHeight]
  exact charge_graphColumn (H x)

/-- Physical height graphs are actual HMSOS surfaces, §6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalHmsos_occupied_surface {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) : IsHMSOSSurface (occupiedCubeConfiguration H.1) := by
  constructor
  · intro x z
    rw [physicalHmsos_columnHeight_occupied]
    rfl
  · intro x y
    simp only [physicalHmsos_columnHeight_occupied]
    exact H.2.2 (x,y)

/-- Every complete physical preimage determines a retained quotient state,
§6.2.3 [`sec:hmsos-rooting`]. The slab needed by the finite infrastructure is derived
from the input height and is then forgotten. -/
def physicalHmsosReferenceFiber_toQuotient {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (H : PhysicalHmsosReferenceFiber φ) :
    {q : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight //
      HMSOSLocalMonotonicity q.1} := by
  let K := (SosSorting.physicalSosSlab n Θ₁ Θ₂ H.1.1 H.1.2.1).choose
  have hK := (SosSorting.physicalSosSlab n Θ₁ Θ₂ H.1.1 H.1.2.1).choose_spec
  have hφK : φ.spin ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ K := by
    rw [← H.2]
    exact (sorting_periodic n Θ₁ Θ₂ K _ hK 0).2.1
  let ψ : SosPeriodicMonotoneReference n Θ₁ Θ₂ K :=
    ⟨φ.spin,hφK,physicalHmsos_monotoneSurface_of_monotone3 _ φ.monotone⟩
  let F : HmsosOuterFiber n Θ₁ Θ₂ K ψ.1 :=
    ⟨⟨occupiedCubeConfiguration H.1.1,hK,physicalHmsos_occupied_surface H.1⟩,H.2⟩
  have hr := periodicFiber_rotated_mem n Θ₁ Θ₂ K ψ F
  let σ := axisRotatedConfig 0 (occupiedCubeConfiguration H.1.1)
  have hp : IsQuotientPeriodicConfig (periodicFootprintQuotient n Θ₁ Θ₂) σ := by
    intro p c
    obtain ⟨a,rfl⟩ := (transversePeriodEquiv n Θ₁ Θ₂).surjective p
    have hs := tiltedConfigs_periodic_physicalPeriod hK a (footprintSortCube c)
    rw [← footprintSortCube_period n Θ₁ Θ₂ a] at hs
    exact hs
  have hc (x : Square) : charge (column σ x) = φ.quotientHeight.1 x := by
    have hs := tetris_fiber_sorted 0 (occupiedCubeConfiguration H.1.1)
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ K _ hK 0) (0,x.1,x.2)
    rw [show tetris 0 (occupiedCubeConfiguration H.1.1) = φ.spin from H.2] at hs
    have he := congrArg charge hs
    rw [charge_sorted _ (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ K _ hK 0 _)] at he
    have hcol : column σ x = fiber 0 (occupiedCubeConfiguration H.1.1) (0,x.1,x.2) := rfl
    have href := congrFun φ.quotientHeight_spin (x.1,x.2,0)
    have hfun : column φ.sortSpin x = (fun z => decide (z < φ.quotientHeight.1 x)) := by
      funext z
      exact (congrFun φ.quotientHeight_spin (x.1,x.2,z)).symm
    rw [hcol]
    rw [← he]
    change charge (column φ.sortSpin x) = _
    rw [hfun,charge_graphColumn]
  refine ⟨⟨σ,hp,hr.2.1,hc⟩,?_⟩
  constructor
  · intro c
    change decide (c.2.1 < H.1.1 (c.2.2,c.1+1)) ≤ decide (c.2.1 < H.1.1 (c.2.2,c.1))
    have hm := H.1.2.2 (c.2.2,c.1)
    simp only [Bool.le_iff_imp,decide_eq_true_eq]
    exact fun h => lt_of_lt_of_le h hm
  · intro c
    change decide (c.2.1+1 < H.1.1 (c.2.2,c.1)) ≤ decide (c.2.1 < H.1.1 (c.2.2,c.1))
    simp only [Bool.le_iff_imp,decide_eq_true_eq]
    omega

end
end TiltedIsing.Impl.Transfer
