-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.FirstFiberUniformBudget
public import TiltedIsing.Impl.Interface.ReplacementPatch
public import TiltedIsing.Impl.Interface.ColumnDisplacement

/-! # Actual lower histories as quotient SOS references

The proof of Proposition 3.25 [`prop:interface-positive-budget`] varies the reference over the final surfaces of lower
histories. This module constructs their height-offset reference data
from the actual physical periods, rather than assuming a compatible
quotient height as a further premise.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

/-- A periodic graph surface has exactly the prescribed height offsets. -/
theorem quotientHeight_of_periodic_graph (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (hg : IsGraphConfiguration σ)
    (hp : ∀ (p : Q.periods) (c : Cube), σ (c + quotientPhysicalPeriod Q p) = σ c) :
    ∀ (x : Square) (p : Q.periods),
      TiltedIsing.columnHeight σ (x + (p.val : Square)) =
        TiltedIsing.columnHeight σ x + Q.heightOffset p := by
  intro x p
  have he (z : ℤ) :
      decide (z + Q.heightOffset p < TiltedIsing.columnHeight σ (x + p.val)) =
        decide (z < TiltedIsing.columnHeight σ x) := by
    calc
      _ = σ ((x.1,x.2,z) + quotientPhysicalPeriod Q p) := by
        simpa [quotientPhysicalPeriod, Prod.add_def] using
          (hg (x+p.val) (z+Q.heightOffset p)).symm
      _ = σ (x.1,x.2,z) := hp p _
      _ = _ := hg x z
  have h₁ := he (TiltedIsing.columnHeight σ x)
  have h₂ := he (TiltedIsing.columnHeight σ x - 1)
  simp only [decide_eq_decide] at h₁ h₂
  omega

/-- The actual graph reference over the generic physical quotient. -/
def quotientHeightOfGraph (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (hg : IsGraphConfiguration σ)
    (hp : ∀ (p : Q.periods) (c : Cube), σ (c + quotientPhysicalPeriod Q p) = σ c) :
    QuotientPeriodicHeight Q :=
  ⟨TiltedIsing.columnHeight σ,quotientHeight_of_periodic_graph Q σ hg hp⟩

/-- The constructed reference has the original spin on every cube. -/
theorem sosSpin_quotientHeightOfGraph (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (hg : IsGraphConfiguration σ)
    (hp : ∀ (p : Q.periods) (c : Cube), σ (c + quotientPhysicalPeriod Q p) = σ c) :
    sosSpin (quotientHeightOfGraph Q σ hg hp).val = σ := by
  funext c
  exact (hg (c.1,c.2.1) c.2.2).symm

/-- Physical periodicity of a torus surface for every generic
quotient period, including arbitrary integer combinations of generators. -/
theorem tiltedConfigs_quotientPhysicalPeriod {n Θ₁ Θ₂ : ℕ+}
    (σ : PeriodicTorusSurface n Θ₁ Θ₂)
    (p : (tiltedTorusQuotientCarrier n Θ₁ Θ₂).periods) (c : Cube) :
    σ.val (c + quotientPhysicalPeriod (tiltedTorusQuotientCarrier n Θ₁ Θ₂) p) =
      σ.val c := by
  obtain ⟨M,hM⟩ := σ.property
  symm
  apply spin_eq_of_period n Θ₁ Θ₂ M σ.val hM
  apply (mem_physicalLattice n Θ₁ Θ₂ _).mp
  rw [add_sub_cancel_left, ← interface_quotientPhysicalPeriods]
  exact ⟨p,rfl⟩

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.val}

/-- The SOS reference of a lower history with its actual height offsets. -/
def interfaceLowerHistoryReference (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    QuotientPeriodicHeight (tiltedTorusQuotientCarrier n Θ₁ Θ₂) :=
  quotientHeightOfGraph _ h.finalSurface
    (graphConfiguration_of_verticalAntitone h.finalSurface
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ h.finalSurface
        h.finalPeriodic.choose_spec 2) h.finalSos)
    (tiltedConfigs_quotientPhysicalPeriod ⟨h.finalSurface,h.finalPeriodic⟩)

/-- No graph model replaces the final lower-history state. -/
theorem interfaceLowerHistoryReference_spin (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosSpin (interfaceLowerHistoryReference h).val = h.finalSurface :=
  sosSpin_quotientHeightOfGraph _ _ _ _

/-- Physical footprints of the constructed reference are the actual
lower-history footprints, on every support. -/
theorem interfaceLowerHistoryReference_footprint (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (D : Set (TransverseQuotientSites (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
    thirdStageQuotientFootprint (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (interfaceLowerHistoryReference h) D =
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      thirdStageFootprint (tiltedTorusQuotientCarrier n Θ₁ Θ₂) h.finalSurface D :=
  congrArg (fun σ => quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
    thirdStageFootprint (tiltedTorusQuotientCarrier n Θ₁ Θ₂) σ D)
      (interfaceLowerHistoryReference_spin h)

end
end TiltedIsing.Impl.Interface
