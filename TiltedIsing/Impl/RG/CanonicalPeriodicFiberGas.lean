-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicGasNode

/-! # The actual complete periodic HMSOS configuration partition

Proposition 3.8 [`prop:periodic-fiber`]; §4.1.1 [`sec:canonical-extension`]. This uses the full quotient one-step
configuration fiber, retaining both HMSOS monotonicities. No support,
wrapping class or excess cutoff is discarded.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG.CanonicalPeriodicGas
open TiltedIsing.Impl.RG TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos Set
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n Θ₁ Θ₂ : ℕ+}
local instance fiberGasSiteEq : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- The unrestricted periodic configuration partition of §4.1.1 [`sec:canonical-extension`],
with its actual excess Boltzmann weight and two retained monotonicities. -/
def physicalPartition (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ) : ENNReal :=
  ∑' σ : {s : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight //
      HMSOSLocalMonotonicity s.val},
    ENNReal.ofReal (quotientFiberBoltzmannWeight β _ φ.quotientHeight σ.val)

/-- The retained-weight representation of the same actual spin sum. -/
theorem physicalPartition_eq_retained (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ) :
    physicalPartition φ β =
      ∑' σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight,
        periodicFiberRetainedWeight (fun _ _ => True) β _ φ.quotientHeight σ.val := by
  classical
  let S : Set (QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight) :=
    {s | HMSOSLocalMonotonicity s.val}
  have hh := tsum_subtype S (fun σ =>
    ENNReal.ofReal (quotientFiberBoltzmannWeight β _ φ.quotientHeight σ))
  change (∑' σ : S, ENNReal.ofReal (quotientFiberBoltzmannWeight β _ φ.quotientHeight σ.val)) = _
  rw [hh]
  apply tsum_congr
  intro σ
  simp only [Set.indicator,S,Set.mem_setOf_eq]
  unfold periodicFiberRetainedWeight
  have hc : PeriodicFiberRetained (fun _ _ => True) σ.val ↔ HMSOSLocalMonotonicity σ.val := by
    simp only [PeriodicFiberRetained,HMSOSLocalMonotonicity,implies_true,and_true]
  rw [hc]
  split_ifs <;> rfl

/-- Membership in the finite quotient gas, before specializing its lattice. -/
theorem fiberGas_mem (Q : FiniteTransverseQuotient)
    (F : Finset (Finset (TransverseQuotientSites Q))) :
    F ∈ quotientFiberHardCoreFamilies Q ↔
      (∀ D ∈ F, IsQuotientConnectedSupport Q D) ∧ QuotientActualSupportsCompatible F := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  change F ∈ (quotientFiberConnectedSupports Q).powerset.filter _ ↔ _
  rw [Finset.mem_filter,Finset.mem_powerset]
  constructor
  · rintro ⟨hF,hsep⟩
    refine ⟨?_,hsep⟩
    intro D hD
    have hh := hF hD
    change D ∈ Finset.univ.filter (IsQuotientConnectedSupport Q) at hh
    exact (Finset.mem_filter.mp hh).2
  · rintro ⟨hF,hsep⟩
    refine ⟨?_,hsep⟩
    intro D hD
    change D ∈ Finset.univ.filter (IsQuotientConnectedSupport Q)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hF D hD⟩

/-- The exact support-family conditions coincide for the fiber and the
geometric coefficient gas, including noncontractible supports. -/
theorem family_mem_fiberGas_iff (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :
    F ∈ quotientFiberHardCoreFamilies (periodicFootprintQuotient n Θ₁ Θ₂) ↔
      IsCompatibleDefectFamily F := by
  classical
  have hconn (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
      IsQuotientConnectedSupport (periodicFootprintQuotient n Θ₁ Θ₂) D ↔
        PeriodicSupportConnected D := by
    change (D.Nonempty ∧ ((quotientSupportGraph (periodicFootprintQuotient n Θ₁ Θ₂)).induce
      (D : Set (TransverseTorus n Θ₁ Θ₂))).Connected) ↔ PeriodicSupportConnected D
    rw [← periodicSupportConnected_iff_quotientGraph]
    exact ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩
  have hsep (D E : Finset (TransverseTorus n Θ₁ Θ₂)) :
      (∀ v ∈ D, ∀ w ∈ E, ¬ quotientSqStarAdj (periodicFootprintQuotient n Θ₁ Θ₂) v w) ↔
        periodicMixedCompatible D E := by
    refine ⟨?_,fun h v hv w hw => periodicMixedCompatible_quotient h v w hv hw⟩
    intro h x hx y hy hxy
    apply h (QuotientAddGroup.mk x) hx (QuotientAddGroup.mk y) hy
    rcases hxy with he | he
    · exact Or.inl (congrArg QuotientAddGroup.mk he)
    · exact Or.inr ⟨x,y,rfl,rfl,he⟩
  apply (fiberGas_mem (periodicFootprintQuotient n Θ₁ Θ₂) F).trans
  unfold IsCompatibleDefectFamily
  constructor
  · rintro ⟨hc,hs⟩
    refine ⟨fun D hD => hconn D |>.mp ?_,?_⟩
    · exact hc D hD
    · intro D hD E hE hne
      exact (hsep D E).mp (hs D hD E hE hne)
  · rintro ⟨hc,hs⟩
    refine ⟨?_,?_⟩
    · intro D hD
      exact (hconn D).mpr (hc D hD)
    · intro D hD E hE hne
      exact (hsep D E).mpr (hs hD hE hne)

/-- Local activity in the retained-gas theorem is exactly the already proved periodic constrained HMSOS activity. -/
theorem retainedActivity_eq (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    (∑' σ : PeriodicFiberQuotientDefect (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight D,
      periodicFiberRetainedWeight (fun _ _ => True) β _ φ.quotientHeight σ.val.val) =
      periodicHmsosDefectActivity φ β D := by
  apply tsum_congr
  intro σ
  unfold periodicFiberRetainedWeight
  have hc : PeriodicFiberRetained (fun _ _ => True) σ.val.val ↔
      HMSOSLocalMonotonicity σ.val.val := by
    simp only [PeriodicFiberRetained,HMSOSLocalMonotonicity,implies_true,and_true]
  rw [hc]
  split_ifs <;> rfl

end
end TiltedIsing.Impl.RG.CanonicalPeriodicGas
