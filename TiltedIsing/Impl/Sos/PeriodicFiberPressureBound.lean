-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.Sos.PeriodicFiberConstraintDischarge
public import TiltedIsing.Impl.Tetris.QuotientPositiveBudget
public import TiltedIsing.Impl.Tetris.QuotientFiberSummability
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import TiltedIsing.Impl.Tetris.CompatibleFamily
/-!
# Pressure bound for periodic HMSOS fibers
The fixed reference consists of quotient dots and direction-labelled arrows. Count its three
normal classes, then apply the uniform quotient positive-budget estimate
(the proof of Proposition 3.8 [`prop:periodic-fiber`]).
-/
@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Lozenge
noncomputable local instance quotientSitesDecidableEq (Q : FiniteTransverseQuotient) :
    DecidableEq (TransverseQuotientSites Q) := Classical.decEq _
private noncomputable instance pressureQuotientSitesFintype (Q : FiniteTransverseQuotient) :
    Fintype (TransverseQuotientSites Q) := by
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  exact Fintype.ofFinite _
/-- The source area of the fixed tilted reference cell, `N₀=n(n+Θ₁+Θ₂)`
(the proof of Proposition 3.8 [`prop:periodic-fiber`]). -/
def periodicFiberPressureArea (n Θ₁ Θ₂ : ℕ+) : ℕ :=
  (n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ))
/-- The transverse quotient attached to the physical periods for first-coordinate sorting. -/
noncomputable def periodicFiberPressureQuotient (n Θ₁ Θ₂ : ℕ+) : FiniteTransverseQuotient :=
  periodicHmsosFiberQuotient n Θ₁ Θ₂
/-- The reference height in that transverse quotient. -/
noncomputable def periodicFiberPressureHeight (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :
    QuotientPeriodicHeight (periodicFiberPressureQuotient n Θ₁ Θ₂) :=
  periodicHmsosFiberReferenceHeight n Θ₁ Θ₂ M φ
/-- The whole finite reference surface: all dot and arrow plaquettes of the quotient reference. -/
noncomputable def periodicFiberPressureWindow (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :=
  quotientReferenceWindowAll (periodicFiberPressureQuotient n Θ₁ Θ₂)
    (periodicFiberPressureHeight n Θ₁ Θ₂ M φ)
/-- The one-step quotient hard-core-gas partition function of the full reference surface. -/
noncomputable def periodicFiberPressurePartition (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) : ENNReal :=
  ∑' σ : QuotientOneStepFiber (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ M φ),
    ENNReal.ofReal (quotientFiberBoltzmannWeight β
      (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ M φ) σ)
/-- The induced simple graph on a finite quotient support. -/
abbrev QuotientSupportGraphOn (Q : FiniteTransverseQuotient)
    (U : Finset (TransverseQuotientSites Q)) :=
  (quotientSupportGraph Q).induce (U : Set (TransverseQuotientSites Q))
/-- A nonempty quotient polymer support, including wrapped and whole-torus supports. -/
def IsQuotientConnectedSupport (Q : FiniteTransverseQuotient)
    (D : Finset (TransverseQuotientSites Q)) : Prop :=
  D.Nonempty ∧ ((quotientSupportGraph Q).induce (D : Set _)).Connected
/-- The finite sites of one connected component of a quotient support. -/
noncomputable def quotientSupportComponentFinset (Q : FiniteTransverseQuotient)
    (U : Finset (TransverseQuotientSites Q))
    (c : (QuotientSupportGraphOn Q U).ConnectedComponent) :
    Finset (TransverseQuotientSites Q) := by
  classical
  exact (Finset.univ.filter fun x : {v : TransverseQuotientSites Q // v ∈ U} =>
    (QuotientSupportGraphOn Q U).connectedComponentMk x = c).image Subtype.val
/-- The finite family of connected components of a quotient support. -/
noncomputable def quotientSupportComponentFamily (Q : FiniteTransverseQuotient)
    (U : Finset (TransverseQuotientSites Q)) :
    Finset (Finset (TransverseQuotientSites Q)) := by
  classical
  exact Finset.univ.image (quotientSupportComponentFinset Q U)
private theorem mem_quotientSupportComponentFinset (Q : FiniteTransverseQuotient)
    (U : Finset (TransverseQuotientSites Q))
    (c : (QuotientSupportGraphOn Q U).ConnectedComponent)
    (x : TransverseQuotientSites Q) :
    x ∈ quotientSupportComponentFinset Q U c ↔
      ∃ hx : x ∈ U, (QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hx⟩ = c := by
  classical
  simp [quotientSupportComponentFinset]
private theorem quotientSupportComponentFinset_subset (Q : FiniteTransverseQuotient)
    (U : Finset (TransverseQuotientSites Q))
    (c : (QuotientSupportGraphOn Q U).ConnectedComponent) :
    quotientSupportComponentFinset Q U c ⊆ U := by
  intro x hx
  exact (mem_quotientSupportComponentFinset Q U c x).mp hx |>.choose
private theorem quotientSupportComponentFinset_nonempty (Q : FiniteTransverseQuotient)
    (U : Finset (TransverseQuotientSites Q))
    (c : (QuotientSupportGraphOn Q U).ConnectedComponent) :
    (quotientSupportComponentFinset Q U c).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := c.exists_rep
  refine ⟨x.1, (mem_quotientSupportComponentFinset Q U c x.1).mpr ?_⟩
  change (QuotientSupportGraphOn Q U).connectedComponentMk x = c at hx
  exact ⟨x.2, hx⟩
private theorem quotientSupportComponentFamily_union (Q : FiniteTransverseQuotient)
    (U : Finset (TransverseQuotientSites Q)) :
    (quotientSupportComponentFamily Q U).biUnion id = U := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩
    rcases Finset.mem_image.mp hC with ⟨c, -, rfl⟩
    exact quotientSupportComponentFinset_subset Q U c hxC
  · intro hx
    let c := (QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hx⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨quotientSupportComponentFinset Q U c, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
    · exact (mem_quotientSupportComponentFinset Q U c x).mpr ⟨hx, rfl⟩
private theorem quotientSupportComponentFinset_connected (Q : FiniteTransverseQuotient)
    (U : Finset (TransverseQuotientSites Q))
    (c : (QuotientSupportGraphOn Q U).ConnectedComponent) :
    ((quotientSupportGraph Q).induce
      (quotientSupportComponentFinset Q U c : Set (TransverseQuotientSites Q))).Connected := by
  classical
  let C := quotientSupportComponentFinset Q U c
  haveI : Nonempty {v : TransverseQuotientSites Q // v ∈ C} := by
    obtain ⟨x, hx⟩ := quotientSupportComponentFinset_nonempty Q U c
    exact ⟨⟨x, hx⟩⟩
  refine ⟨?_⟩
  intro a b
  obtain ⟨haU, hca⟩ := (mem_quotientSupportComponentFinset Q U c a.1).mp a.2
  obtain ⟨hbU, hcb⟩ := (mem_quotientSupportComponentFinset Q U c b.1).mp b.2
  let a' : {x : {v : TransverseQuotientSites Q // v ∈ U} // x ∈ c} :=
    ⟨⟨a.1, haU⟩, by simpa [hca]⟩
  let b' : {x : {v : TransverseQuotientSites Q // v ∈ U} // x ∈ c} :=
    ⟨⟨b.1, hbU⟩, by simpa [hcb]⟩
  have hab' : c.toSimpleGraph.Reachable a' b' :=
    SimpleGraph.ConnectedComponent.connected_toSimpleGraph c |>.preconnected a' b'
  obtain ⟨p⟩ := hab'
  let f : c → {z : TransverseQuotientSites Q // z ∈ C} := fun z =>
    ⟨z.1.1, (mem_quotientSupportComponentFinset Q U c z.1.1).mpr
      ⟨z.1.2, by change z.1 ∈ c; exact z.2⟩⟩
  let hf : c.toSimpleGraph →g
      (quotientSupportGraph Q).induce (C : Set (TransverseQuotientSites Q)) := {
    toFun := f
    map_rel' := by
      intro a b hab
      have hsite : a.1.1 ≠ b.1.1 := by
        intro heq
        have heq' : a = b := Subtype.ext (Subtype.ext heq)
        have hval := congrArg (fun z : c => z.1.1) heq'
        exact hab.1 hval
      exact ⟨hsite, hab.2⟩
  }
  have hfa : f a' = a := by
    apply Subtype.ext
    rfl
  have hfb : f b' = b := by
    apply Subtype.ext
    rfl
  have hpath := (p.map hf).reachable
  have hfa' : hf a' = a := by simpa [hf, f] using hfa
  have hfb' : hf b' = b := by simpa [hf, f] using hfb
  rw [hfa', hfb'] at hpath
  exact hpath
private theorem quotientSupportComponentFamily_compatible (Q : FiniteTransverseQuotient)
    (U : Finset (TransverseQuotientSites Q)) :
    QuotientActualSupportsCompatible (quotientSupportComponentFamily Q U) := by
  classical
  intro A hA B hB hne x hx y hy hxy
  rcases Finset.mem_image.mp hA with ⟨c, -, rfl⟩
  rcases Finset.mem_image.mp hB with ⟨d, -, rfl⟩
  obtain ⟨hxU, hcx⟩ := (mem_quotientSupportComponentFinset Q U c x).mp hx
  obtain ⟨hyU, hdy⟩ := (mem_quotientSupportComponentFinset Q U d y).mp hy
  have hcd : c ≠ d := by
    intro h
    exact hne (by simpa [h])
  by_cases hEq : x = y
  · subst y
    exact hcd (hcx.symm.trans hdy)
  · have hadj : (QuotientSupportGraphOn Q U).Adj ⟨x, hxU⟩ ⟨y, hyU⟩ :=
      ⟨hEq, hxy⟩
    have hcomp := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    exact hcd (hcx.symm.trans (hcomp.trans hdy))
private theorem quotientAdjacent_mem_support_of_union (Q : FiniteTransverseQuotient)
    (F : Finset (Finset (TransverseQuotientSites Q)))
    (hsep : QuotientActualSupportsCompatible F) {A : Finset (TransverseQuotientSites Q)}
    (hA : A ∈ F) {x y : TransverseQuotientSites Q} (hx : x ∈ A)
    (hy : y ∈ F.biUnion id) (hxy : quotientSqStarAdj Q x y) : y ∈ A := by
  classical
  obtain ⟨B, hB, hyB⟩ := Finset.mem_biUnion.mp hy
  by_cases hBA : B = A
  · simpa [hBA] using hyB
  · have hAB : A ≠ B := fun h => hBA h.symm
    exact False.elim (hsep A hA B hB hAB x hx y hyB hxy)
private theorem quotientSupportComponentFinset_eq_of_family_piece
    (Q : FiniteTransverseQuotient)
    (F : Finset (Finset (TransverseQuotientSites Q)))
    (hconn : ∀ A ∈ F,
      ((quotientSupportGraph Q).induce (A : Set (TransverseQuotientSites Q))).Connected)
    (hsep : QuotientActualSupportsCompatible F) {A : Finset (TransverseQuotientSites Q)}
    (hA : A ∈ F) {x : TransverseQuotientSites Q} (hxA : x ∈ A)
    (c : (QuotientSupportGraphOn Q (F.biUnion id)).ConnectedComponent)
    (hxc : (QuotientSupportGraphOn Q (F.biUnion id)).connectedComponentMk
      ⟨x, Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩⟩ = c) :
    quotientSupportComponentFinset Q (F.biUnion id) c = A := by
  classical
  let U := F.biUnion id
  have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩
  ext y
  constructor
  · intro hy
    obtain ⟨hyU, hyc⟩ := (mem_quotientSupportComponentFinset Q U c y).mp hy
    have hxmem : (⟨x, hxU⟩ : {z // z ∈ U}) ∈ c := by
      change (QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hxU⟩ = c
      exact hxc
    have hymem : (⟨y, hyU⟩ : {z // z ∈ U}) ∈ c := by
      change (QuotientSupportGraphOn Q U).connectedComponentMk ⟨y, hyU⟩ = c
      exact hyc
    have hreach := c.reachable_of_mem_supp hxmem hymem
    obtain ⟨p⟩ := hreach
    have hwalk : ∀ {u v : {z // z ∈ U}},
        (QuotientSupportGraphOn Q U).Walk u v → u.1 ∈ A → v.1 ∈ A := by
      intro u v p
      induction p with
      | nil => intro hu; exact hu
      | @cons u v w hadj p ih =>
        intro hu
        have hadj' : quotientSqStarAdj Q u.1 v.1 := hadj.2
        have hvA := quotientAdjacent_mem_support_of_union Q F hsep hA hu v.2 hadj'
        exact ih hvA
    exact hwalk p hxA
  · intro hyA
    have hyU : y ∈ U := Finset.mem_biUnion.mpr ⟨A, hA, hyA⟩
    let hf : QuotientSupportGraphOn Q A →g QuotientSupportGraphOn Q U := {
      toFun := fun z => ⟨z.1, Finset.mem_biUnion.mpr ⟨A, hA, z.2⟩⟩
      map_rel' := by
        intro a b hab
        simpa using hab
    }
    have hreachA : (QuotientSupportGraphOn Q A).Reachable ⟨x, hxA⟩ ⟨y, hyA⟩ :=
      (hconn A hA).preconnected ⟨x, hxA⟩ ⟨y, hyA⟩
    have hreach : (QuotientSupportGraphOn Q U).Reachable ⟨x, hxU⟩ ⟨y, hyU⟩ := by
      have hmap := hreachA.map hf
      have hfx : hf ⟨x, hxA⟩ = ⟨x, hxU⟩ := by
        apply Subtype.ext
        simp [hf]
      have hfy : hf ⟨y, hyA⟩ = ⟨y, hyU⟩ := by
        apply Subtype.ext
        simp [hf]
      rw [hfx, hfy] at hmap
      exact hmap
    have hcomponents := SimpleGraph.ConnectedComponent.sound hreach
    exact (mem_quotientSupportComponentFinset Q U c y).mpr
      ⟨hyU, hcomponents.symm.trans hxc⟩
private theorem quotientSupportComponentFamily_eq_of_connectedSeparated
    (Q : FiniteTransverseQuotient)
    (F : Finset (Finset (TransverseQuotientSites Q)))
    (hnonempty : ∀ A ∈ F, A.Nonempty)
    (hconn : ∀ A ∈ F,
      ((quotientSupportGraph Q).induce (A : Set (TransverseQuotientSites Q))).Connected)
    (hsep : QuotientActualSupportsCompatible F) :
    quotientSupportComponentFamily Q (F.biUnion id) = F := by
  classical
  let U := F.biUnion id
  ext A
  constructor
  · intro hA
    rcases Finset.mem_image.mp hA with ⟨c, -, hcA⟩
    obtain ⟨x, hxC⟩ := quotientSupportComponentFinset_nonempty Q U c
    have hxU := quotientSupportComponentFinset_subset Q U c hxC
    obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hxU
    obtain ⟨hxUC, hxc⟩ := (mem_quotientSupportComponentFinset Q U c x).mp hxC
    have hBC := quotientSupportComponentFinset_eq_of_family_piece Q F hconn hsep hB hxB c hxc
    exact (hcA.symm.trans hBC) ▸ hB
  · intro hA
    obtain ⟨x, hxA⟩ := hnonempty A hA
    have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩
    let c := (QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hxU⟩
    have hxc : (QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hxU⟩ = c := rfl
    have hAC := quotientSupportComponentFinset_eq_of_family_piece Q F hconn hsep hA hxA c hxc
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hAC⟩
/-- Enumerate every member of a finite quotient support family exactly once. -/
noncomputable def quotientSupportFamilyEnum (Q : FiniteTransverseQuotient)
    (F : Finset (Finset (TransverseQuotientSites Q))) :
    Fin (Fintype.card {A // A ∈ F}) → Finset (TransverseQuotientSites Q) := by
  classical
  exact fun i => ((Fintype.equivFin {A // A ∈ F}).symm i).1
private theorem quotientSupportFamilyEnum_mem (Q : FiniteTransverseQuotient)
    (F : Finset (Finset (TransverseQuotientSites Q)))
    (i : Fin (Fintype.card {A // A ∈ F})) : quotientSupportFamilyEnum Q F i ∈ F :=
  (Fintype.equivFin {A // A ∈ F}).symm i |>.2
private theorem quotientSupportFamilyEnum_injective (Q : FiniteTransverseQuotient)
    (F : Finset (Finset (TransverseQuotientSites Q))) :
    Function.Injective (quotientSupportFamilyEnum Q F) := by
  intro i j hij
  have hsub : ((Fintype.equivFin {A // A ∈ F}).symm i : {A // A ∈ F}) =
      (Fintype.equivFin {A // A ∈ F}).symm j := by
    apply Subtype.ext
    exact hij
  exact (Fintype.equivFin {A // A ∈ F}).symm.injective hsub
private theorem quotientSupportFamilyEnum_union (Q : FiniteTransverseQuotient)
    (F : Finset (Finset (TransverseQuotientSites Q))) :
    (Finset.univ : Finset (Fin (Fintype.card {A // A ∈ F}))).biUnion
        (quotientSupportFamilyEnum Q F) = F.biUnion id := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, -, hxi⟩
    exact Finset.mem_biUnion.mpr ⟨quotientSupportFamilyEnum Q F i,
      quotientSupportFamilyEnum_mem Q F i, hxi⟩
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
    let e := Fintype.equivFin {A // A ∈ F}
    let i := e ⟨A, hA⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    simpa [quotientSupportFamilyEnum, e, i] using hxA
private theorem quotientSupportFamilyEnum_pairwiseSeparated (Q : FiniteTransverseQuotient)
    (F : Finset (Finset (TransverseQuotientSites Q)))
    (hsep : QuotientActualSupportsCompatible F) :
    QuotientPairwiseSeparatedSupports Q (fun i =>
      (quotientSupportFamilyEnum Q F i : Set (TransverseQuotientSites Q))) := by
  intro i j hij x hx y hy hxy
  have hi := quotientSupportFamilyEnum_mem Q F i
  have hj := quotientSupportFamilyEnum_mem Q F j
  have hDne : quotientSupportFamilyEnum Q F i ≠ quotientSupportFamilyEnum Q F j := by
    intro hEq
    exact hij (quotientSupportFamilyEnum_injective Q F hEq)
  exact hsep _ hi _ hj hDne x hx y hy hxy
/-- All nonempty connected supports of the quotient graph, including supports that wrap around
the quotient or equal the whole quotient. -/
noncomputable def quotientFiberConnectedSupports (Q : FiniteTransverseQuotient) :
    Finset (Finset (TransverseQuotientSites Q)) := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype (Finset (TransverseQuotientSites Q)) := inferInstance
  exact Finset.univ.filter (IsQuotientConnectedSupport Q)
/-- Compatible families of all quotient connected supports. -/
noncomputable def quotientFiberHardCoreFamilies (Q : FiniteTransverseQuotient) :
    Finset (Finset (Finset (TransverseQuotientSites Q))) := by
  classical
  exact (quotientFiberConnectedSupports Q).powerset.filter QuotientActualSupportsCompatible
/-- The all-support hard-core gas on quotient polymers. -/
noncomputable def quotientFiberHardCoreGasSum (β : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) : ENNReal := by
  classical
  exact ∑ F ∈ quotientFiberHardCoreFamilies Q,
    ∏ D ∈ F, quotientDefectActivity β Q h (D : Set (TransverseQuotientSites Q))
private theorem quotientSupportComponentFamily_nonempty_member (Q : FiniteTransverseQuotient)
    (U : Finset (TransverseQuotientSites Q)) {D : Finset (TransverseQuotientSites Q)}
    (hD : D ∈ quotientSupportComponentFamily Q U) : D.Nonempty := by
  rcases Finset.mem_image.mp hD with ⟨c, -, rfl⟩
  exact quotientSupportComponentFinset_nonempty Q U c
private theorem quotientSupportComponentFamily_connected_member (Q : FiniteTransverseQuotient)
    (U : Finset (TransverseQuotientSites Q)) {D : Finset (TransverseQuotientSites Q)}
    (hD : D ∈ quotientSupportComponentFamily Q U) :
    ((quotientSupportGraph Q).induce (D : Set (TransverseQuotientSites Q))).Connected := by
  rcases Finset.mem_image.mp hD with ⟨c, -, rfl⟩
  exact quotientSupportComponentFinset_connected Q U c
private theorem quotientSupportComponentFamily_valid (Q : FiniteTransverseQuotient)
    (U : Finset (TransverseQuotientSites Q)) :
    quotientSupportComponentFamily Q U ∈ quotientFiberHardCoreFamilies Q := by
  classical
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powerset.mpr
    intro D hD
    change D ∈ Finset.univ.filter (IsQuotientConnectedSupport Q)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨quotientSupportComponentFamily_nonempty_member Q U hD,
      quotientSupportComponentFamily_connected_member Q U hD⟩
  · exact quotientSupportComponentFamily_compatible Q U
private theorem quotientFiberHardCoreFamily_union_components (Q : FiniteTransverseQuotient)
    {F : Finset (Finset (TransverseQuotientSites Q))}
    (hF : F ∈ quotientFiberHardCoreFamilies Q) :
    quotientSupportComponentFamily Q (F.biUnion id) = F := by
  classical
  have hvalid := Finset.mem_filter.mp hF
  have hsub : F ⊆ quotientFiberConnectedSupports Q := Finset.mem_powerset.mp hvalid.1
  have hnonempty : ∀ A ∈ F, A.Nonempty := by
    intro A hA
    have hconnA := hsub hA
    have hconnA' : IsQuotientConnectedSupport Q A := by
      simpa [quotientFiberConnectedSupports] using hconnA
    exact hconnA'.1
  have hconn : ∀ A ∈ F,
      ((quotientSupportGraph Q).induce (A : Set (TransverseQuotientSites Q))).Connected := by
    intro A hA
    have hconnA := hsub hA
    have hconnA' : IsQuotientConnectedSupport Q A := by
      simpa [quotientFiberConnectedSupports] using hconnA
    exact hconnA'.2
  exact quotientSupportComponentFamily_eq_of_connectedSeparated Q F hnonempty hconn hvalid.2
private noncomputable def quotientSupportComponentsEquiv (Q : FiniteTransverseQuotient) :
    Finset (TransverseQuotientSites Q) ≃
      {F : Finset (Finset (TransverseQuotientSites Q)) //
        F ∈ quotientFiberHardCoreFamilies Q} where
  toFun U := ⟨quotientSupportComponentFamily Q U,
    quotientSupportComponentFamily_valid Q U⟩
  invFun F := F.1.biUnion id
  left_inv U := quotientSupportComponentFamily_union Q U
  right_inv F := by
    apply Subtype.ext
    exact quotientFiberHardCoreFamily_union_components Q F.2
/-- A quotient-fiber state with exact support `D`. -/
abbrev PeriodicFiberQuotientDefect (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) :=
  {σ : QuotientOneStepFiber Q h //
    quotientFiberDefectSupport Q h σ = (D : Set (TransverseQuotientSites Q))}
/-- An admissible quotient modification with exact support `D`. -/
abbrev PeriodicFiberQuotientPatch (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) :=
  {σ : Cube → Bool // IsQuotientModification Q σ h (D : Set (TransverseQuotientSites Q))}
private theorem quotientFiberDefectSupportFinset_coe (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h) :
    (quotientFiberDefectSupportFinset Q h σ : Set (TransverseQuotientSites Q)) =
      quotientFiberDefectSupport Q h σ := by
  ext v
  simp [quotientFiberDefectSupportFinset, quotientFiberDefectSupport]
/-- The exact-support quotient fiber and the modification carrier are equivalent; in particular,
the source's actual activity counts precisely the quotient patches used by the polymer gas. -/
private noncomputable def quotientFiberDefectModificationEquiv
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Finset (TransverseQuotientSites Q)) :
    PeriodicFiberQuotientDefect Q h D ≃ PeriodicFiberQuotientPatch Q h D where
  toFun σ := by
    refine ⟨σ.1.1, ?_⟩
    refine ⟨σ.1.2.1, σ.1.2.2.1, σ.1.2.2.2, ?_⟩
    have hLift := quotientFiberDefectSupport_lift Q h σ.1
    rw [quotientFiberDefectSupportFinset_coe] at hLift
    rw [σ.2] at hLift
    exact hLift
  invFun σ := by
    refine ⟨⟨σ.1, ⟨σ.2.1, σ.2.2.1, σ.2.2.2.1⟩⟩, ?_⟩
    ext v
    change quotientSiteRepresentative Q v ∈ PlaneDiffSupport σ.1 h.1 ↔ v ∈ D
    rw [σ.2.2.2.2]
    simp [quotientSupportLift, quotientSiteRepresentative_spec]
  left_inv σ := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv σ := by
    apply Subtype.ext
    rfl
private theorem quotientSupportFamilyEnum_union_set (Q : FiniteTransverseQuotient)
    (F : Finset (Finset (TransverseQuotientSites Q))) :
    (F.biUnion id : Set (TransverseQuotientSites Q)) =
      ⋃ i, (quotientSupportFamilyEnum Q F i : Set (TransverseQuotientSites Q)) := by
  ext x
  simp only [Finset.mem_coe, Finset.mem_biUnion, Set.mem_iUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨A, hA, hxA⟩
    let e := Fintype.equivFin {A // A ∈ F}
    refine ⟨e ⟨A, hA⟩, ?_⟩
    change x ∈ quotientSupportFamilyEnum Q F (e ⟨A, hA⟩)
    simpa [quotientSupportFamilyEnum, e] using hxA
  · rintro ⟨i, hi⟩
    exact ⟨quotientSupportFamilyEnum Q F i,
      quotientSupportFamilyEnum_mem Q F i, hi⟩
private def quotientFinFamilyUnion {k : ℕ} {α : Type*} [DecidableEq α]
    (D : Fin k → Finset α) : Finset α := Finset.univ.biUnion D
private theorem quotientFinFamily_union_coe {k : ℕ} (Q : FiniteTransverseQuotient)
    (D : Fin k → Finset (TransverseQuotientSites Q)) :
    ((quotientFinFamilyUnion D : Finset (TransverseQuotientSites Q)) :
        Set (TransverseQuotientSites Q)) = ⋃ i, (D i : Set (TransverseQuotientSites Q)) := by
  ext x
  simp [quotientFinFamilyUnion]
private noncomputable def quotientFiberFamilyPatchConfig {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Finset (TransverseQuotientSites Q))
    (I : ∀ i, PeriodicFiberQuotientDefect Q h (D i)) : Fin k → Cube → Bool :=
  fun i => (quotientFiberDefectModificationEquiv Q h (D i) (I i)).1
private noncomputable def quotientFiberFamilyCombinedConfig {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Finset (TransverseQuotientSites Q))
    (I : ∀ i, PeriodicFiberQuotientDefect Q h (D i)) : Cube → Bool :=
  combineQuotientPatches Q h (fun i => (D i : Set (TransverseQuotientSites Q)))
    (quotientFiberFamilyPatchConfig Q h D I)
private theorem quotientFiberFamilyCombinedConfig_modification {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Finset (TransverseQuotientSites Q))
    (I : ∀ i, PeriodicFiberQuotientDefect Q h (D i))
    (hsep : QuotientPairwiseSeparatedSupports Q (fun i =>
      (D i : Set (TransverseQuotientSites Q)))) :
    IsQuotientModification Q (quotientFiberFamilyCombinedConfig Q h D I) h
    ((quotientFinFamilyUnion D : Finset (TransverseQuotientSites Q)) :
        Set (TransverseQuotientSites Q)) := by
  classical
  have hins := quotient_polymer_insertion Q h
    (fun i => (D i : Set (TransverseQuotientSites Q)))
    (quotientFiberFamilyPatchConfig Q h D I) hsep
    (fun i => (quotientFiberDefectModificationEquiv Q h (D i) (I i)).2)
  simpa [quotientFiberFamilyCombinedConfig, quotientFinFamily_union_coe] using hins.1
private theorem quotientFiberFixedFamily_decomposition {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Finset (TransverseQuotientSites Q))
    (hsep : QuotientPairwiseSeparatedSupports Q (fun i =>
      (D i : Set (TransverseQuotientSites Q))))
    (σ : PeriodicFiberQuotientDefect Q h (quotientFinFamilyUnion D)) :
    ∃! I : Fin k → Cube → Bool,
      (∀ i, IsQuotientModification Q (I i) h (D i : Set (TransverseQuotientSites Q))) ∧
        combineQuotientPatches Q h (fun i => (D i : Set (TransverseQuotientSites Q))) I =
          σ.1.1 := by
  classical
  let U := quotientFinFamilyUnion D
  let Dset : Fin k → Set (TransverseQuotientSites Q) := fun i => D i
  let hU : (U : Set (TransverseQuotientSites Q)) = ⋃ i, Dset i :=
    quotientFinFamily_union_coe Q D
  let hmod : PeriodicFiberQuotientPatch Q h U :=
    quotientFiberDefectModificationEquiv Q h U σ
  have hmod' : IsQuotientModification Q σ.1.1 h (⋃ i, Dset i) := by
    simpa [hmod, hU, quotientFiberDefectModificationEquiv] using hmod.2
  exact quotient_polymer_unique_decomposition Q h Dset σ.1.1 hsep hmod'
private noncomputable def quotientFiberFixedFamilyEquiv {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Finset (TransverseQuotientSites Q))
    (hconn : ∀ i,
      ((quotientSupportGraph Q).induce (D i : Set (TransverseQuotientSites Q))).Connected)
    (hsep : QuotientPairwiseSeparatedSupports Q (fun i =>
      (D i : Set (TransverseQuotientSites Q)))) :
    PeriodicFiberQuotientDefect Q h (quotientFinFamilyUnion D) ≃
      ∀ i, PeriodicFiberQuotientDefect Q h (D i) := by
  classical
  let U := quotientFinFamilyUnion D
  let Dset : Fin k → Set (TransverseQuotientSites Q) := fun i => D i
  let hU : (U : Set (TransverseQuotientSites Q)) = ⋃ i, Dset i :=
    quotientFinFamily_union_coe Q D
  let toFun (σ : PeriodicFiberQuotientDefect Q h U) :
      ∀ i, PeriodicFiberQuotientDefect Q h (D i) := by
    let dec := quotientFiberFixedFamily_decomposition Q h D hsep σ
    let I := Classical.choose dec
    have hI := (Classical.choose_spec dec).1
    exact fun i => (quotientFiberDefectModificationEquiv Q h (D i)).symm
      ⟨I i, hI.1 i⟩
  let fromFun (I : ∀ i, PeriodicFiberQuotientDefect Q h (D i)) :
      PeriodicFiberQuotientDefect Q h U := by
    have hmod := quotientFiberFamilyCombinedConfig_modification Q h D I hsep
    exact (quotientFiberDefectModificationEquiv Q h U).symm
      ⟨quotientFiberFamilyCombinedConfig Q h D I, hmod⟩
  refine
    { toFun := toFun
      invFun := fromFun
      left_inv := ?_
      right_inv := ?_ }
  · intro σ
    apply Subtype.ext
    apply Subtype.ext
    let dec := quotientFiberFixedFamily_decomposition Q h D hsep σ
    let I := Classical.choose dec
    exact (Classical.choose_spec dec).1.2
  · intro I
    funext i
    apply Subtype.ext
    apply Subtype.ext
    let σ := fromFun I
    let dec := quotientFiberFixedFamily_decomposition Q h D hsep σ
    let J := Classical.choose dec
    have hJ := Classical.choose_spec dec
    let mods : ∀ j, PeriodicFiberQuotientPatch Q h (D j) := fun j =>
      quotientFiberDefectModificationEquiv Q h (D j) (I j)
    let patches : Fin k → Cube → Bool := fun j => (mods j).1
    have hpatch : ∀ j, IsQuotientModification Q (patches j) h (Dset j) := fun j =>
      mods j |>.2
    have hI : (fun j => patches j) = J := by
      apply hJ.2
      exact ⟨hpatch, rfl⟩
    have hi := congrFun hI i
    convert hi.symm using 1
    · let dec' := quotientFiberFixedFamily_decomposition Q h D hsep (fromFun I)
      have hdec' : dec' = dec := Subsingleton.elim _ _
      have hchoice : Classical.choose dec' i = J i := by
        rw [hdec']
      simpa [toFun, fromFun, σ, dec, J, quotientFiberFixedFamily_decomposition,
        quotientFiberDefectModificationEquiv] using hchoice
    · rfl
private noncomputable def quotientFiberBoltzmannENNRealWeight (β : ℝ)
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (σ : QuotientOneStepFiber Q h) : ENNReal :=
  ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h σ)
private theorem quotientFiberFixedFamily_energy {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Finset (TransverseQuotientSites Q))
    (hconn : ∀ i,
      ((quotientSupportGraph Q).induce (D i : Set (TransverseQuotientSites Q))).Connected)
    (hsep : QuotientPairwiseSeparatedSupports Q (fun i =>
      (D i : Set (TransverseQuotientSites Q))))
    (I : ∀ i, PeriodicFiberQuotientDefect Q h (D i)) :
    quotientFiberExcess Q h
        ((quotientFiberFixedFamilyEquiv Q h D hconn hsep).symm I).1 =
      ∑ i, quotientFiberExcess Q h (I i).1 := by
  classical
  let e := quotientFiberFixedFamilyEquiv Q h D hconn hsep
  let U := quotientFinFamilyUnion D
  let Dset : Fin k → Set (TransverseQuotientSites Q) := fun i => D i
  let patches := quotientFiberFamilyPatchConfig Q h D I
  let σ := e.symm I
  have hσconfig : σ.1.1 = quotientFiberFamilyCombinedConfig Q h D I := rfl
  have hmod := quotientFiberFamilyCombinedConfig_modification Q h D I hsep
  have hσsupport : quotientFiberDefectSupport Q h σ.1 = (U : Set _) := σ.2
  have hU := quotientFinFamily_union_coe Q D
  have hadd := quotientPreimageExcessOn_add Q h Dset patches hsep
    (fun i => (quotientFiberDefectModificationEquiv Q h (D i) (I i)).2.2.2.2)
  change quotientPreimageExcessOn Q σ.1.1
      (quotientFiberDefectSupport Q h σ.1) =
    ∑ i, quotientPreimageExcessOn Q (I i).1.1
      (quotientFiberDefectSupport Q h (I i).1)
  calc
    quotientPreimageExcessOn Q σ.1.1 (quotientFiberDefectSupport Q h σ.1) =
        quotientPreimageExcessOn Q (quotientFiberFamilyCombinedConfig Q h D I)
          (⋃ i, Dset i) := by
            rw [hσconfig, hσsupport, hU]
    _ = ∑ i, quotientPreimageExcessOn Q (patches i) (Dset i) := hadd
    _ = ∑ i, quotientPreimageExcessOn Q (I i).1.1
          (quotientFiberDefectSupport Q h (I i).1) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hpatchconfig : patches i = (I i).1.1 := rfl
            rw [hpatchconfig, (I i).2]
private theorem quotientFiberBoltzmannENNRealWeight_family_product {k : ℕ}
    (β : ℝ) (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Finset (TransverseQuotientSites Q))
    (hconn : ∀ i,
      ((quotientSupportGraph Q).induce (D i : Set (TransverseQuotientSites Q))).Connected)
    (hsep : QuotientPairwiseSeparatedSupports Q (fun i =>
      (D i : Set (TransverseQuotientSites Q))))
    (I : ∀ i, PeriodicFiberQuotientDefect Q h (D i)) :
    quotientFiberBoltzmannENNRealWeight β Q h
        ((quotientFiberFixedFamilyEquiv Q h D hconn hsep).symm I).1 =
      ∏ i, quotientFiberBoltzmannENNRealWeight β Q h (I i).1 := by
  have hE := quotientFiberFixedFamily_energy Q h D hconn hsep I
  simp only [quotientFiberBoltzmannENNRealWeight, quotientFiberBoltzmannWeight]
  rw [hE]
  have harg : -β * ((∑ i, quotientFiberExcess Q h (I i).1 : ℕ) : ℝ) =
      ∑ i, (-β * (quotientFiberExcess Q h (I i).1 : ℝ)) := by
    simp [Nat.cast_sum, Finset.mul_sum]
  rw [harg, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
  intro i hi
  positivity
private theorem quotientFiberFixedFamilyPartition_eq_activityProduct {k : ℕ}
    (β : ℝ) (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Finset (TransverseQuotientSites Q))
    (hconn : ∀ i,
      ((quotientSupportGraph Q).induce (D i : Set (TransverseQuotientSites Q))).Connected)
    (hsep : QuotientPairwiseSeparatedSupports Q (fun i =>
      (D i : Set (TransverseQuotientSites Q)))) :
    (∑' σ : PeriodicFiberQuotientDefect Q h (quotientFinFamilyUnion D),
      quotientFiberBoltzmannENNRealWeight β Q h σ.1) =
      ∏ i, quotientDefectActivity β Q h (D i : Set (TransverseQuotientSites Q)) := by
  classical
  let e := quotientFiberFixedFamilyEquiv Q h D hconn hsep
  calc
    _ = ∑' I : (∀ i, PeriodicFiberQuotientDefect Q h (D i)),
          quotientFiberBoltzmannENNRealWeight β Q h (e.symm I).1 :=
        (e.symm.tsum_eq fun σ => quotientFiberBoltzmannENNRealWeight β Q h σ.1).symm
    _ = ∑' I : (∀ i, PeriodicFiberQuotientDefect Q h (D i)),
          ∏ i, quotientFiberBoltzmannENNRealWeight β Q h (I i).1 := by
        apply tsum_congr
        intro I
        exact quotientFiberBoltzmannENNRealWeight_family_product β Q h D hconn hsep I
    _ = ∏ i, ∑' σ : PeriodicFiberQuotientDefect Q h (D i),
          quotientFiberBoltzmannENNRealWeight β Q h σ.1 :=
        ennreal_tsum_finPi_prod k
          (fun i => PeriodicFiberQuotientDefect Q h (D i))
          (fun i σ => quotientFiberBoltzmannENNRealWeight β Q h σ.1)
    _ = ∏ i, quotientDefectActivity β Q h (D i : Set (TransverseQuotientSites Q)) := by
        congr 1
private theorem quotientFiberHardCoreFamily_product_eq_enum_product
    (β : ℝ) (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (F : Finset (Finset (TransverseQuotientSites Q)))
    (hF : F ∈ quotientFiberHardCoreFamilies Q) :
    (∏ D ∈ F,
      quotientDefectActivity β Q h (D : Set (TransverseQuotientSites Q))) =
    ∏ i : Fin (Fintype.card {D // D ∈ F}),
      quotientDefectActivity β Q h
        (quotientSupportFamilyEnum Q F i : Set (TransverseQuotientSites Q)) := by
  classical
  let e : Fin (Fintype.card {D // D ∈ F}) ≃ {D // D ∈ F} :=
    (Fintype.equivFin {D // D ∈ F}).symm
  have henum : quotientSupportFamilyEnum Q F = fun i => (e i).1 := by
    funext i
    rfl
  calc
    _ = ∏ D : {D // D ∈ F},
          quotientDefectActivity β Q h (D.1 : Set (TransverseQuotientSites Q)) := by
          symm
          exact Finset.prod_coe_sort F
            (fun D => quotientDefectActivity β Q h (D : Set _))
    _ = ∏ i : Fin (Fintype.card {D // D ∈ F}),
          quotientDefectActivity β Q h ((e i).1 : Set (TransverseQuotientSites Q)) := by
          symm
          simpa using (Finset.prod_comp_equiv
            (s := (Finset.univ : Finset (Fin (Fintype.card {D // D ∈ F}))))
            (f := fun D : {D // D ∈ F} =>
              quotientDefectActivity β Q h (D.1 : Set (TransverseQuotientSites Q))) e)
    _ = _ := by rw [henum]
/-- The unrestricted quotient-fiber partition function is exactly the hard-core gas over every
nonempty connected quotient support, with the activity of each support equal to its actual
excess-weighted one-step fiber sum (Proposition 3.8 [`prop:periodic-fiber`]). -/
theorem quotientFiberBoltzmannENNReal_eq_hardCoreGasSum (β : ℝ)
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q) :
    (∑' σ : QuotientOneStepFiber Q h,
      ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h σ)) =
        quotientFiberHardCoreGasSum β Q h := by
  classical
  rw [quotientFiberBoltzmannENNReal_eq_support_sum]
  let e := quotientSupportComponentsEquiv Q
  calc
    (∑' D : Finset (TransverseQuotientSites Q),
        quotientDefectActivity β Q h (D : Set (TransverseQuotientSites Q))) =
      ∑' F : {F : Finset (Finset (TransverseQuotientSites Q)) //
          F ∈ quotientFiberHardCoreFamilies Q},
        quotientDefectActivity β Q h
          ((F.1.biUnion id : Finset (TransverseQuotientSites Q)) :
            Set (TransverseQuotientSites Q)) := by
          symm
          exact e.symm.tsum_eq (fun D => quotientDefectActivity β Q h
            (D : Set (TransverseQuotientSites Q)))
    _ = ∑' F : {F : Finset (Finset (TransverseQuotientSites Q)) //
          F ∈ quotientFiberHardCoreFamilies Q},
        ∏ i : Fin (Fintype.card {D // D ∈ F.1}),
          quotientDefectActivity β Q h
            (quotientSupportFamilyEnum Q F.1 i : Set (TransverseQuotientSites Q)) := by
          apply tsum_congr
          intro F
          let S := quotientFiberConnectedSupports Q
          have hF' := Finset.mem_filter.mp F.2
          have hsub : F.1 ⊆ S := Finset.mem_powerset.mp hF'.1
          have hconn : ∀ i : Fin (Fintype.card {D // D ∈ F.1}),
              ((quotientSupportGraph Q).induce
                (quotientSupportFamilyEnum Q F.1 i : Set (TransverseQuotientSites Q))).Connected := by
            intro i
            have hD := hsub (quotientSupportFamilyEnum_mem Q F.1 i)
            have hD' : IsQuotientConnectedSupport Q (quotientSupportFamilyEnum Q F.1 i) := by
              simpa [S, quotientFiberConnectedSupports] using hD
            exact hD'.2
          have hsep := quotientSupportFamilyEnum_pairwiseSeparated Q F.1 hF'.2
          have hfixed := quotientFiberFixedFamilyPartition_eq_activityProduct β Q h
            (quotientSupportFamilyEnum Q F.1) hconn hsep
          have hU := quotientSupportFamilyEnum_union Q F.1
          change quotientDefectActivity β Q h
              ((F.1.biUnion id : Finset (TransverseQuotientSites Q)) : Set _) = _
          rw [← hU]
          change (∑' σ : PeriodicFiberQuotientDefect Q h
              (Finset.univ.biUnion (quotientSupportFamilyEnum Q F.1)),
                quotientFiberBoltzmannENNRealWeight β Q h σ.1) = _
          exact hfixed
    _ = quotientFiberHardCoreGasSum β Q h := by
          let G := quotientFiberHardCoreFamilies Q
          letI : Fintype {F : Finset (Finset (TransverseQuotientSites Q)) // F ∈ G} :=
            Finset.Subtype.fintype G
          rw [tsum_fintype]
          have huniv :
              (Finset.univ : Finset {F : Finset (Finset (TransverseQuotientSites Q)) //
                F ∈ G}) = G.attach := by
            ext F
            simp [G]
          calc
            (∑ F : {F : Finset (Finset (TransverseQuotientSites Q)) // F ∈ G},
                ∏ i : Fin (Fintype.card {D // D ∈ F.1}),
                  quotientDefectActivity β Q h
                    (quotientSupportFamilyEnum Q F.1 i : Set (TransverseQuotientSites Q))) =
              ∑ F ∈ G.attach,
                ∏ i : Fin (Fintype.card {D // D ∈ F.1}),
                  quotientDefectActivity β Q h
                    (quotientSupportFamilyEnum Q F.1 i : Set (TransverseQuotientSites Q)) := by
                  rw [huniv]
            _ = ∑ F ∈ G,
                ∏ i : Fin (Fintype.card {D // D ∈ F}),
                  quotientDefectActivity β Q h
                    (quotientSupportFamilyEnum Q F i : Set (TransverseQuotientSites Q)) := by
                  exact Finset.sum_attach G
                    (fun F : Finset (Finset (TransverseQuotientSites Q)) =>
                      ∏ i : Fin (Fintype.card {D // D ∈ F}),
                        quotientDefectActivity β Q h
                          (quotientSupportFamilyEnum Q F i : Set (TransverseQuotientSites Q)))
            _ = quotientFiberHardCoreGasSum β Q h := by
              change (∑ F ∈ G,
                ∏ i : Fin (Fintype.card {D // D ∈ F}),
                  quotientDefectActivity β Q h
                    (quotientSupportFamilyEnum Q F i : Set (TransverseQuotientSites Q))) =
                ∑ F ∈ G,
                  ∏ D ∈ F, quotientDefectActivity β Q h
                    (D : Set (TransverseQuotientSites Q))
              apply Finset.sum_congr rfl
              intro F hF
              exact (quotientFiberHardCoreFamily_product_eq_enum_product β Q h F hF).symm
private theorem quotientFiberConnectedSupports_eq_referenceBudgetSupports
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q) :
    quotientFiberConnectedSupports Q =
      quotientReferenceBudgetSupports Q h (quotientReferenceWindowAll Q h) := by
  let W := quotientReferenceWindowAll Q h
  have hroots : quotientReferenceWindowRoots Q h W = Finset.univ := by
    classical
    letI : DecidableEq (TransverseQuotientSites Q) :=
      QuotientAddGroup.instDecidableEqQuotientAddSubgroupOfDecidablePredMem Q.periods
    ext v
    constructor
    · intro _
      exact Finset.mem_univ _
    · intro _
      rw [quotientReferenceWindowRoots]
      apply Finset.mem_image.mpr
      refine ⟨QuotientReferencePlaquette.dot v, ?_, rfl⟩
      simp [W, quotientReferenceWindowAll]
  have hallowed (D : Finset (TransverseQuotientSites Q)) :
      IsQuotientReferenceBudgetSupport Q h W D ↔ IsQuotientConnectedSupport Q D := by
    constructor
    · intro hD
      exact ⟨hD.1, hD.2.1⟩
    · rintro ⟨hDne, hconn⟩
      refine ⟨hDne, hconn, ?_⟩
      intro q hq
      exact quotientReferenceWindowAll_incident Q h D q hq
  ext D
  simp only [quotientFiberConnectedSupports, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_quotientReferenceBudgetSupports]
  constructor
  · intro hD
    refine ⟨?_, (hallowed D).mpr hD⟩
    rw [hroots]
    exact Finset.subset_univ _
  · intro hD
    exact (hallowed D).mp hD.2
private theorem quotientFiberHardCoreGasSum_eq_referenceBudgetSum (β : ℝ)
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q) :
    quotientFiberHardCoreGasSum β Q h =
      quotientReferenceBudgetSum β Q h (quotientReferenceWindowAll Q h) := by
  classical
  unfold quotientFiberHardCoreGasSum quotientFiberHardCoreFamilies
  unfold quotientReferenceBudgetSum
  rw [← quotientFiberConnectedSupports_eq_referenceBudgetSupports Q h]
private theorem periodicFiberPressurePartition_eq_referenceBudgetSum (β : ℝ)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :
    periodicFiberPressurePartition β n Θ₁ Θ₂ M φ =
      quotientReferenceBudgetSum β (periodicFiberPressureQuotient n Θ₁ Θ₂)
        (periodicFiberPressureHeight n Θ₁ Θ₂ M φ)
        (periodicFiberPressureWindow n Θ₁ Θ₂ M φ) := by
  unfold periodicFiberPressurePartition
  rw [quotientFiberBoltzmannENNReal_eq_hardCoreGasSum]
  exact quotientFiberHardCoreGasSum_eq_referenceBudgetSum β
    (periodicFiberPressureQuotient n Θ₁ Θ₂)
    (periodicFiberPressureHeight n Θ₁ Θ₂ M φ)
private noncomputable def t1TransverseLatticeBasis (n Θ₁ Θ₂ : ℕ+) :
    Module.Basis (Fin 2) ℤ (transverseLattice n Θ₁ Θ₂) :=
  (Module.Basis.finTwoProd ℤ).map
    (AddMonoidHom.ofInjective (f := transversePeriods n Θ₁ Θ₂)
      (transversePeriods_injective n Θ₁ Θ₂)).toIntLinearEquiv
private theorem t1TransverseLatticeBasis_coe (n Θ₁ Θ₂ : ℕ+) (i : Fin 2) :
    (t1TransverseLatticeBasis n Θ₁ Θ₂ i : transverseLattice n Θ₁ Θ₂) =
      transversePeriods n Θ₁ Θ₂ (Module.Basis.finTwoProd ℤ i) := by
  rw [t1TransverseLatticeBasis, Module.Basis.map_apply]
  rfl
private theorem t1TransverseLatticeBasis_det (n Θ₁ Θ₂ : ℕ+) :
    (Module.Basis.finTwoProd ℤ).det (fun i =>
      ((t1TransverseLatticeBasis n Θ₁ Θ₂ i : transverseLattice n Θ₁ Θ₂) : Square)) =
        ((n : ℕ) * (Θ₁ : ℕ) : ℤ) := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  change (t1TransverseLatticeBasis n Θ₁ Θ₂ 0 : Square).1 *
      (t1TransverseLatticeBasis n Θ₁ Θ₂ 1 : Square).2 -
      (t1TransverseLatticeBasis n Θ₁ Θ₂ 1 : Square).1 *
      (t1TransverseLatticeBasis n Θ₁ Θ₂ 0 : Square).2 = _
  rw [t1TransverseLatticeBasis_coe, t1TransverseLatticeBasis_coe,
    Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
  simp [transversePeriods_apply]
  <;> ring
/-- The transverse quotient has `n Θ₁` sites, the index of the projected physical period lattice. -/
theorem periodicFiberPressureQuotient_card (n Θ₁ Θ₂ : ℕ+) :
    Nat.card (TransverseQuotientSites (periodicFiberPressureQuotient n Θ₁ Θ₂)) =
      (n : ℕ) * (Θ₁ : ℕ) := by
  let Q := periodicFiberPressureQuotient n Θ₁ Θ₂
  have h := AddSubgroup.index_eq_natAbs_det (Module.Basis.finTwoProd ℤ)
    (transverseLattice n Θ₁ Θ₂) (t1TransverseLatticeBasis n Θ₁ Θ₂)
  rw [t1TransverseLatticeBasis_det] at h
  rw [AddSubgroup.index_eq_card] at h
  change Nat.card (Square ⧸ transverseLattice n Θ₁ Θ₂) =
    (n : ℕ) * (Θ₁ : ℕ)
  have habs : Int.natAbs (((n : ℕ) * (Θ₁ : ℕ) : ℤ)) =
      (n : ℕ) * (Θ₁ : ℕ) := by
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
  simpa [habs] using h
private def t1ReferenceAffinePart (n Θ₁ Θ₂ : ℕ+) (x : Square) : ℤ :=
  -((Θ₂ : ℕ) : ℤ) * x.1 - ((n : ℕ) : ℤ) * x.2
private def t1ReferencePeriodicCorrection (n Θ₁ Θ₂ : ℕ+)
    (h : QuotientPeriodicHeight (periodicFiberPressureQuotient n Θ₁ Θ₂))
    (x : Square) : ℤ :=
  ((Θ₁ : ℕ) : ℤ) * h.1 x - t1ReferenceAffinePart n Θ₁ Θ₂ x
private theorem t1ReferenceAffinePart_add (n Θ₁ Θ₂ : ℕ+) (x y : Square) :
    t1ReferenceAffinePart n Θ₁ Θ₂ (x + y) =
      t1ReferenceAffinePart n Θ₁ Θ₂ x + t1ReferenceAffinePart n Θ₁ Θ₂ y := by
  simp [t1ReferenceAffinePart]
  <;> ring
private theorem t1ReferenceAffinePart_period (n Θ₁ Θ₂ : ℕ+)
    (p : (periodicFiberPressureQuotient n Θ₁ Θ₂).periods) :
    t1ReferenceAffinePart n Θ₁ Θ₂ p.1 =
      ((Θ₁ : ℕ) : ℤ) *
        (periodicFiberPressureQuotient n Θ₁ Θ₂).heightOffset p := by
  obtain ⟨ab, hab⟩ := p.2
  have hpeq : t1TransversePeriodEquiv n Θ₁ Θ₂ ab = p := by
    apply Subtype.ext
    exact hab
  have hoff : t1TransverseHeightOffset n Θ₁ Θ₂ p = ab.1 * (n : ℕ) := by
    rw [← hpeq]
    simp [t1TransverseHeightOffset, t1TransversePeriodEquiv,
      t1TransverseOffsetSource]
  rw [← hab]
  change t1ReferenceAffinePart n Θ₁ Θ₂
      (transversePeriods n Θ₁ Θ₂ ab) =
    ((Θ₁ : ℕ) : ℤ) * t1TransverseHeightOffset n Θ₁ Θ₂ p
  rw [transversePeriods_apply, hoff]
  simp [t1ReferenceAffinePart]
  push_cast
  ring_nf
private theorem t1ReferencePeriodicCorrection_period (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M)
    (x : Square) (p : (periodicFiberPressureQuotient n Θ₁ Θ₂).periods) :
    t1ReferencePeriodicCorrection n Θ₁ Θ₂
        (periodicFiberPressureHeight n Θ₁ Θ₂ M φ) (x + p.1) =
      t1ReferencePeriodicCorrection n Θ₁ Θ₂
        (periodicFiberPressureHeight n Θ₁ Θ₂ M φ) x := by
  let h := periodicFiberPressureHeight n Θ₁ Θ₂ M φ
  have hh := h.2 x p
  change ((Θ₁ : ℕ) : ℤ) * h.1 (x + p.1) -
      t1ReferenceAffinePart n Θ₁ Θ₂ (x + p.1) =
    ((Θ₁ : ℕ) : ℤ) * h.1 x - t1ReferenceAffinePart n Θ₁ Θ₂ x
  rw [hh, t1ReferenceAffinePart_add, t1ReferenceAffinePart_period]
  ring
private theorem periodicFiberPressureGradient_sum_scaled
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) (axis : Fin 2) :
    ((Θ₁ : ℕ) : ℤ) *
        (Finset.univ.sum fun v : TransverseQuotientSites
          (periodicFiberPressureQuotient n Θ₁ Θ₂) =>
          (periodicFiberPressureHeight n Θ₁ Θ₂ M φ).1
              (quotientSiteRepresentative (periodicFiberPressureQuotient n Θ₁ Θ₂) v +
                quotientDirectionVector axis) -
            (periodicFiberPressureHeight n Θ₁ Θ₂ M φ).1
              (quotientSiteRepresentative (periodicFiberPressureQuotient n Θ₁ Θ₂) v)) =
      (Nat.card (TransverseQuotientSites (periodicFiberPressureQuotient n Θ₁ Θ₂)) : ℤ) *
        t1ReferenceAffinePart n Θ₁ Θ₂ (quotientDirectionVector axis) := by
  classical
  let Q := periodicFiberPressureQuotient n Θ₁ Θ₂
  let h := periodicFiberPressureHeight n Θ₁ Θ₂ M φ
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  let g : TransverseQuotientSites Q → ℤ := fun v =>
    t1ReferencePeriodicCorrection n Θ₁ Θ₂ h (quotientSiteRepresentative Q v)
  let e := quotientDirectionVector axis
  have hlocal (v : TransverseQuotientSites Q) :
      ((Θ₁ : ℕ) : ℤ) * (h.1 (quotientSiteRepresentative Q v + e) -
        h.1 (quotientSiteRepresentative Q v)) =
        t1ReferenceAffinePart n Θ₁ Θ₂ e +
          (g (v + QuotientAddGroup.mk e) - g v) := by
    obtain ⟨p, hp⟩ := quotientRepresentative_period Q
      (quotientSiteRepresentative Q v + e)
    have hv : QuotientAddGroup.mk (quotientSiteRepresentative Q v + e) =
        v + QuotientAddGroup.mk e := by
      rw [QuotientAddGroup.mk_add, quotientSiteRepresentative_spec]
    have hrep : quotientSiteRepresentative Q (v + QuotientAddGroup.mk e) + p.1 =
        quotientSiteRepresentative Q v + e := by
      have hclass : QuotientAddGroup.mk
          (quotientSiteRepresentative Q v + e) = v + QuotientAddGroup.mk e := hv
      rw [hclass] at hp
      exact hp.symm
    have hcorr := t1ReferencePeriodicCorrection_period n Θ₁ Θ₂ M φ
      (quotientSiteRepresentative Q (v + QuotientAddGroup.mk e)) p
    have hcorr' : t1ReferencePeriodicCorrection n Θ₁ Θ₂ h
        (quotientSiteRepresentative Q v + e) =
        t1ReferencePeriodicCorrection n Θ₁ Θ₂ h
          (quotientSiteRepresentative Q (v + QuotientAddGroup.mk e)) := by
      rw [← hrep]
      exact hcorr
    dsimp [g, t1ReferencePeriodicCorrection] at hcorr' ⊢
    rw [t1ReferenceAffinePart_add] at hcorr'
    dsimp [t1ReferenceAffinePart] at hcorr' ⊢
    linear_combination hcorr'
  have hsum : (∑ v : TransverseQuotientSites Q, g (v + QuotientAddGroup.mk e)) =
      ∑ v : TransverseQuotientSites Q, g v :=
    Equiv.sum_comp (Equiv.addRight (QuotientAddGroup.mk e)) g
  have hlocalSum :
      (∑ v : TransverseQuotientSites Q,
        ((Θ₁ : ℕ) : ℤ) * (h.1 (quotientSiteRepresentative Q v + e) -
          h.1 (quotientSiteRepresentative Q v))) =
      ∑ v : TransverseQuotientSites Q,
        (t1ReferenceAffinePart n Θ₁ Θ₂ e +
          (g (v + QuotientAddGroup.mk e) - g v)) := by
    apply Finset.sum_congr rfl
    intro v hv
    exact hlocal v
  have hsumdiff : (∑ v : TransverseQuotientSites Q,
      (g (v + QuotientAddGroup.mk e) - g v)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have htotal := calc
      ((Θ₁ : ℕ) : ℤ) *
          (∑ v : TransverseQuotientSites Q,
            (h.1 (quotientSiteRepresentative Q v + e) -
              h.1 (quotientSiteRepresentative Q v))) =
        ∑ v : TransverseQuotientSites Q,
          (((Θ₁ : ℕ) : ℤ) *
            (h.1 (quotientSiteRepresentative Q v + e) -
              h.1 (quotientSiteRepresentative Q v))) := by rw [Finset.mul_sum]
      _ = ∑ v : TransverseQuotientSites Q,
          (t1ReferenceAffinePart n Θ₁ Θ₂ e +
            (g (v + QuotientAddGroup.mk e) - g v)) := hlocalSum
      _ = (Fintype.card (TransverseQuotientSites Q) : ℤ) *
          t1ReferenceAffinePart n Θ₁ Θ₂ e := by
            rw [Finset.sum_add_distrib, hsumdiff]
            simp [Finset.sum_const, nsmul_eq_mul]
  have hcardCast :
      (Fintype.card (TransverseQuotientSites Q) : ℤ) =
        (Nat.card (TransverseQuotientSites Q) : ℤ) := by
    simp [Nat.card_eq_fintype_card]
  simpa [Q, h, e, hcardCast] using htotal
private theorem t1ReferenceHeight_antitone_axis
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) (axis : Fin 2)
    (v : TransverseQuotientSites (periodicFiberPressureQuotient n Θ₁ Θ₂)) :
    t1SortingFiberHeight φ.1
        (quotientSiteRepresentative _ v + quotientDirectionVector axis) ≤
      t1SortingFiberHeight φ.1 (quotientSiteRepresentative _ v) := by
  fin_cases axis
  · let x := quotientSiteRepresentative (periodicFiberPressureQuotient n Θ₁ Θ₂) v
    have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φ.1 φ.2.1 0
    dsimp [quotientDirectionVector]
    dsimp [t1SortingFiberHeight]
    simp only [add_zero]
    change charge (fiber 0 φ.1 (0,
        (quotientSiteRepresentative (periodicFiberPressureQuotient n Θ₁ Θ₂) v).1 + 1,
        (quotientSiteRepresentative (periodicFiberPressureQuotient n Θ₁ Θ₂) v).2)) ≤
      charge (fiber 0 φ.1 (0,
        (quotientSiteRepresentative (periodicFiberPressureQuotient n Θ₁ Θ₂) v).1,
        (quotientSiteRepresentative (periodicFiberPressureQuotient n Θ₁ Θ₂) v).2))
    apply charge_mono (fiber 0 φ.1 (0, x.1 + 1, x.2))
      (fiber 0 φ.1 (0, x.1, x.2))
    · exact hends (0, x.1 + 1, x.2)
    · exact hends (0, x.1, x.2)
    · intro z
      have hz := φ.2.2.2.1 (z, x.1, x.2)
      simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hz
  · let x := quotientSiteRepresentative (periodicFiberPressureQuotient n Θ₁ Θ₂) v
    have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φ.1 φ.2.1 0
    dsimp [quotientDirectionVector]
    dsimp [t1SortingFiberHeight]
    simp only [add_zero]
    change charge (fiber 0 φ.1 (0,
        (quotientSiteRepresentative (periodicFiberPressureQuotient n Θ₁ Θ₂) v).1,
        (quotientSiteRepresentative (periodicFiberPressureQuotient n Θ₁ Θ₂) v).2 + 1)) ≤
      charge (fiber 0 φ.1 (0,
        (quotientSiteRepresentative (periodicFiberPressureQuotient n Θ₁ Θ₂) v).1,
        (quotientSiteRepresentative (periodicFiberPressureQuotient n Θ₁ Θ₂) v).2))
    apply charge_mono (fiber 0 φ.1 (0, x.1, x.2 + 1))
      (fiber 0 φ.1 (0, x.1, x.2))
    · exact hends (0, x.1, x.2 + 1)
    · exact hends (0, x.1, x.2)
    · intro z
      have hz := φ.2.2.2.2 (z, x.1, x.2)
      simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hz
/-- The reference arrow occurrences on each of the two transverse direction-labelled edge
families, counted with multiplicity from the height difference
(the proof of Proposition 3.8 [`prop:periodic-fiber`]). -/
noncomputable def periodicFiberPressureArrowCount (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) (axis : Fin 2) : ℕ := by
  classical
  let Q := periodicFiberPressureQuotient n Θ₁ Θ₂
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  exact ∑ v : TransverseQuotientSites Q,
    Int.natAbs ((periodicFiberPressureHeight n Θ₁ Θ₂ M φ).1
        (quotientSiteRepresentative Q v + quotientDirectionVector axis) -
      (periodicFiberPressureHeight n Θ₁ Θ₂ M φ).1 (quotientSiteRepresentative Q v))
private theorem periodicFiberPressureArrowCount_eq
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :
    periodicFiberPressureArrowCount n Θ₁ Θ₂ M φ 0 =
        (n : ℕ) * (Θ₂ : ℕ) ∧
      periodicFiberPressureArrowCount n Θ₁ Θ₂ M φ 1 = (n : ℕ) ^ 2 := by
  classical
  let Q := periodicFiberPressureQuotient n Θ₁ Θ₂
  let h := periodicFiberPressureHeight n Θ₁ Θ₂ M φ
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  have hcard := periodicFiberPressureQuotient_card n Θ₁ Θ₂
  have hsum0 := periodicFiberPressureGradient_sum_scaled n Θ₁ Θ₂ M φ 0
  have hsum1 := periodicFiberPressureGradient_sum_scaled n Θ₁ Θ₂ M φ 1
  have hanti0 (v : TransverseQuotientSites Q) :
      h.1 (quotientSiteRepresentative Q v + (1, 0)) ≤
        h.1 (quotientSiteRepresentative Q v) := by
    change t1SortingFiberHeight φ.1
      (quotientSiteRepresentative Q v + (1, 0)) ≤ _
    exact t1ReferenceHeight_antitone_axis n Θ₁ Θ₂ M φ 0 v
  have hanti1 (v : TransverseQuotientSites Q) :
      h.1 (quotientSiteRepresentative Q v + (0, 1)) ≤
        h.1 (quotientSiteRepresentative Q v) := by
    change t1SortingFiberHeight φ.1
      (quotientSiteRepresentative Q v + (0, 1)) ≤ _
    exact t1ReferenceHeight_antitone_axis n Θ₁ Θ₂ M φ 1 v
  have hnatabs0 (v : TransverseQuotientSites Q) :
      Int.natAbs (h.1 (quotientSiteRepresentative Q v + (1, 0)) -
        h.1 (quotientSiteRepresentative Q v)) =
      (-(h.1 (quotientSiteRepresentative Q v + (1, 0)) -
        h.1 (quotientSiteRepresentative Q v))).toNat := by
    have hswap : h.1 (quotientSiteRepresentative Q v) -
        h.1 (quotientSiteRepresentative Q v + (1, 0)) =
        -(h.1 (quotientSiteRepresentative Q v + (1, 0)) -
          h.1 (quotientSiteRepresentative Q v)) := by ring
    calc
      Int.natAbs (h.1 (quotientSiteRepresentative Q v + (1, 0)) -
          h.1 (quotientSiteRepresentative Q v)) =
        Int.natAbs (h.1 (quotientSiteRepresentative Q v) -
          h.1 (quotientSiteRepresentative Q v + (1, 0))) := by
        rw [hswap, Int.natAbs_neg]
      _ = (-(h.1 (quotientSiteRepresentative Q v + (1, 0)) -
          h.1 (quotientSiteRepresentative Q v))).toNat := by
        rw [hswap]
        have hnonneg : 0 ≤ -(h.1 (quotientSiteRepresentative Q v + (1, 0)) -
            h.1 (quotientSiteRepresentative Q v)) :=
          neg_nonneg.mpr (sub_nonpos.mpr (hanti0 v))
        apply Int.natCast_inj.mp
        rw [Int.natAbs_of_nonneg hnonneg, Int.toNat_of_nonneg hnonneg]
  have hnatabs1 (v : TransverseQuotientSites Q) :
      Int.natAbs (h.1 (quotientSiteRepresentative Q v + (0, 1)) -
        h.1 (quotientSiteRepresentative Q v)) =
      (-(h.1 (quotientSiteRepresentative Q v + (0, 1)) -
        h.1 (quotientSiteRepresentative Q v))).toNat := by
    have hswap : h.1 (quotientSiteRepresentative Q v) -
        h.1 (quotientSiteRepresentative Q v + (0, 1)) =
        -(h.1 (quotientSiteRepresentative Q v + (0, 1)) -
          h.1 (quotientSiteRepresentative Q v)) := by ring
    calc
      Int.natAbs (h.1 (quotientSiteRepresentative Q v + (0, 1)) -
          h.1 (quotientSiteRepresentative Q v)) =
        Int.natAbs (h.1 (quotientSiteRepresentative Q v) -
          h.1 (quotientSiteRepresentative Q v + (0, 1))) := by
        rw [hswap, Int.natAbs_neg]
      _ = (-(h.1 (quotientSiteRepresentative Q v + (0, 1)) -
          h.1 (quotientSiteRepresentative Q v))).toNat := by
        rw [hswap]
        have hnonneg : 0 ≤ -(h.1 (quotientSiteRepresentative Q v + (0, 1)) -
            h.1 (quotientSiteRepresentative Q v)) :=
          neg_nonneg.mpr (sub_nonpos.mpr (hanti1 v))
        apply Int.natCast_inj.mp
        rw [Int.natAbs_of_nonneg hnonneg, Int.toNat_of_nonneg hnonneg]
  have hsumNatAbs0 :
      (∑ v : TransverseQuotientSites Q,
        Int.natAbs (h.1 (quotientSiteRepresentative Q v + (1, 0)) -
          h.1 (quotientSiteRepresentative Q v))) =
      ∑ v : TransverseQuotientSites Q,
        (-(h.1 (quotientSiteRepresentative Q v + (1, 0)) -
          h.1 (quotientSiteRepresentative Q v))).toNat := by
    apply Finset.sum_congr rfl
    intro v hv
    exact hnatabs0 v
  have hsumNatAbs1 :
      (∑ v : TransverseQuotientSites Q,
        Int.natAbs (h.1 (quotientSiteRepresentative Q v + (0, 1)) -
          h.1 (quotientSiteRepresentative Q v))) =
      ∑ v : TransverseQuotientSites Q,
        (-(h.1 (quotientSiteRepresentative Q v + (0, 1)) -
          h.1 (quotientSiteRepresentative Q v))).toNat := by
    apply Finset.sum_congr rfl
    intro v hv
    exact hnatabs1 v
  have hcardInt :
      (Fintype.card (TransverseQuotientSites Q) : ℤ) =
        ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) := by
    rw [← Nat.card_eq_fintype_card, hcard]
    push_cast
    ring
  constructor
  · unfold periodicFiberPressureArrowCount
    rw [show quotientDirectionVector 0 = (1, 0) by rfl]
    have hsumInt : ((Θ₁ : ℕ) : ℤ) *
        (∑ v : TransverseQuotientSites Q,
          (h.1 (quotientSiteRepresentative Q v + (1, 0)) -
            h.1 (quotientSiteRepresentative Q v))) =
        -((n : ℕ) * (Θ₂ : ℕ) * (Θ₁ : ℕ) : ℤ) := by
      have hsum0' : ((Θ₁ : ℕ) : ℤ) *
          (∑ v : TransverseQuotientSites Q,
            (h.1 (quotientSiteRepresentative Q v + (1, 0)) -
              h.1 (quotientSiteRepresentative Q v))) =
          -((Fintype.card (TransverseQuotientSites Q) : ℤ) *
            ((Θ₂ : ℕ) : ℤ)) := by
        simpa [Q, h, t1ReferenceAffinePart, quotientDirectionVector] using hsum0
      rw [hcardInt] at hsum0'
      nlinarith [hsum0']
    have hnat : (∑ v : TransverseQuotientSites Q,
        (-(h.1 (quotientSiteRepresentative Q v + (1, 0)) -
          h.1 (quotientSiteRepresentative Q v))).toNat) =
          (n : ℕ) * (Θ₂ : ℕ) := by
      have hcast := congrArg Int.toNat hsumInt
      have hsumle : ∑ v : TransverseQuotientSites Q,
          (h.1 (quotientSiteRepresentative Q v + (1, 0)) -
            h.1 (quotientSiteRepresentative Q v)) ≤ 0 := by
        exact Finset.sum_nonpos fun v _ => sub_nonpos.mpr (hanti0 v)
      have hsumToNat : (∑ v : TransverseQuotientSites Q,
          (-(h.1 (quotientSiteRepresentative Q v + (1, 0)) -
            h.1 (quotientSiteRepresentative Q v))).toNat : ℤ) =
          -∑ v : TransverseQuotientSites Q,
            (h.1 (quotientSiteRepresentative Q v + (1, 0)) -
              h.1 (quotientSiteRepresentative Q v)) := by
        calc
          _ = ∑ v : TransverseQuotientSites Q,
              (-(h.1 (quotientSiteRepresentative Q v + (1, 0)) -
                h.1 (quotientSiteRepresentative Q v))) := by
            apply Finset.sum_congr rfl
            intro v hv
            exact Int.toNat_of_nonneg
              (neg_nonneg.mpr (sub_nonpos.mpr (hanti0 v)))
          _ = -∑ v : TransverseQuotientSites Q,
              (h.1 (quotientSiteRepresentative Q v + (1, 0)) -
                h.1 (quotientSiteRepresentative Q v)) := by
            rw [Finset.sum_neg_distrib]
      have hnpos : (Θ₁ : ℤ) ≠ 0 := by exact_mod_cast Θ₁.ne_zero
      have hgrad : ∑ v : TransverseQuotientSites Q,
          (h.1 (quotientSiteRepresentative Q v + (1, 0)) -
            h.1 (quotientSiteRepresentative Q v)) =
          -((n : ℕ) * (Θ₂ : ℕ) : ℤ) := by
        apply mul_left_cancel₀ hnpos
        nlinarith [hsumInt]
      have hvalue : ∑ v : TransverseQuotientSites Q,
          (-(h.1 (quotientSiteRepresentative Q v + (1, 0)) -
            h.1 (quotientSiteRepresentative Q v))).toNat =
          (n : ℕ) * (Θ₂ : ℕ) := by
        have hvalueInt : ((∑ v : TransverseQuotientSites Q,
            (-(h.1 (quotientSiteRepresentative Q v + (1, 0)) -
              h.1 (quotientSiteRepresentative Q v))).toNat : ℕ) : ℤ) =
            ((n : ℕ) * (Θ₂ : ℕ) : ℤ) := by
          rw [Nat.cast_sum, hsumToNat, hgrad]
          push_cast
          ring
        exact_mod_cast hvalueInt
      exact hvalue
    exact hsumNatAbs0.trans hnat
  · unfold periodicFiberPressureArrowCount
    rw [show quotientDirectionVector 1 = (0, 1) by rfl]
    have hsumInt : ((Θ₁ : ℕ) : ℤ) *
        (∑ v : TransverseQuotientSites Q,
          (h.1 (quotientSiteRepresentative Q v + (0, 1)) -
            h.1 (quotientSiteRepresentative Q v))) = -((n : ℕ)^2 * (Θ₁ : ℕ) : ℤ) := by
      have hsum1' : ((Θ₁ : ℕ) : ℤ) *
          (∑ v : TransverseQuotientSites Q,
            (h.1 (quotientSiteRepresentative Q v + (0, 1)) -
              h.1 (quotientSiteRepresentative Q v))) =
          -((Fintype.card (TransverseQuotientSites Q) : ℤ) * ((n : ℕ) : ℤ)) := by
        simpa [Q, h, t1ReferenceAffinePart, quotientDirectionVector] using hsum1
      rw [hcardInt] at hsum1'
      nlinarith [hsum1']
    have hvalue : ∑ v : TransverseQuotientSites Q,
        (-(h.1 (quotientSiteRepresentative Q v + (0, 1)) -
          h.1 (quotientSiteRepresentative Q v))).toNat = (n : ℕ)^2 := by
      have hnpos : (Θ₁ : ℤ) ≠ 0 := by exact_mod_cast Θ₁.ne_zero
      have hgrad : ∑ v : TransverseQuotientSites Q,
          (h.1 (quotientSiteRepresentative Q v + (0, 1)) -
            h.1 (quotientSiteRepresentative Q v)) = -((n : ℕ)^2 : ℤ) := by
        apply mul_left_cancel₀ hnpos
        nlinarith [hsumInt]
      have hsumle : ∑ v : TransverseQuotientSites Q,
          (h.1 (quotientSiteRepresentative Q v + (0, 1)) -
            h.1 (quotientSiteRepresentative Q v)) ≤ 0 :=
        Finset.sum_nonpos fun v _ => sub_nonpos.mpr (hanti1 v)
      have hsumToNat : (∑ v : TransverseQuotientSites Q,
          (-(h.1 (quotientSiteRepresentative Q v + (0, 1)) -
            h.1 (quotientSiteRepresentative Q v))).toNat : ℤ) =
          -∑ v : TransverseQuotientSites Q,
            (h.1 (quotientSiteRepresentative Q v + (0, 1)) -
              h.1 (quotientSiteRepresentative Q v)) := by
        calc
          _ = ∑ v : TransverseQuotientSites Q,
              (-(h.1 (quotientSiteRepresentative Q v + (0, 1)) -
                h.1 (quotientSiteRepresentative Q v))) := by
            apply Finset.sum_congr rfl
            intro v hv
            exact Int.toNat_of_nonneg
              (neg_nonneg.mpr (sub_nonpos.mpr (hanti1 v)))
          _ = -∑ v : TransverseQuotientSites Q,
              (h.1 (quotientSiteRepresentative Q v + (0, 1)) -
                h.1 (quotientSiteRepresentative Q v)) := by
            rw [Finset.sum_neg_distrib]
      have hvalueInt : ((∑ v : TransverseQuotientSites Q,
          (-(h.1 (quotientSiteRepresentative Q v + (0, 1)) -
            h.1 (quotientSiteRepresentative Q v))).toNat : ℕ) : ℤ) =
          ((n : ℕ)^2 : ℤ) := by
        rw [Nat.cast_sum, hsumToNat, hgrad]
        push_cast
        ring
      exact_mod_cast hvalueInt
    exact hsumNatAbs1.trans hvalue
/-- The entire quotient reference window has the source area. Its dots and the two labelled
arrow families have cardinalities `n Θ₁`, `n Θ₂`, and `n²`, respectively
(the proof of Proposition 3.8 [`prop:periodic-fiber`]). -/
theorem periodicFiberPressureWindow_card (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :
    (periodicFiberPressureWindow n Θ₁ Θ₂ M φ).card =
        periodicFiberPressureArea n Θ₁ Θ₂ ∧
      Nat.card (TransverseQuotientSites (periodicFiberPressureQuotient n Θ₁ Θ₂)) =
        (n : ℕ) * (Θ₁ : ℕ) ∧
      periodicFiberPressureArrowCount n Θ₁ Θ₂ M φ 0 = (n : ℕ) * (Θ₂ : ℕ) ∧
      periodicFiberPressureArrowCount n Θ₁ Θ₂ M φ 1 = (n : ℕ) ^ 2 := by
  classical
  let Q := periodicFiberPressureQuotient n Θ₁ Θ₂
  let h := periodicFiberPressureHeight n Θ₁ Θ₂ M φ
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype (QuotientEdgeOrbit Q) := inferInstance
  letI : Fintype (QuotientReferenceArrowOccurrence Q h) := inferInstance
  have hdotInj : Set.InjOn (QuotientReferencePlaquette.dot (Q := Q) (h := h))
      (Finset.univ : Finset (TransverseQuotientSites Q)) := by
    intro v _ w _ hvw
    cases hvw
    rfl
  have harrowInj : Set.InjOn (QuotientReferencePlaquette.arrow (Q := Q) (h := h))
      (Finset.univ : Finset (QuotientReferenceArrowOccurrence Q h)) := by
    intro a _ b _ hab
    cases hab
    rfl
  have hdisj : Disjoint
      ((Finset.univ : Finset (TransverseQuotientSites Q)).image
        (QuotientReferencePlaquette.dot (Q := Q) (h := h)))
      ((Finset.univ : Finset (QuotientReferenceArrowOccurrence Q h)).image
        (QuotientReferencePlaquette.arrow (Q := Q) (h := h))) := by
    rw [Finset.disjoint_left]
    intro q hqdot hqarrow
    rcases Finset.mem_image.mp hqdot with ⟨v, _, rfl⟩
    rcases Finset.mem_image.mp hqarrow with ⟨a, _, hEq⟩
    cases hEq
  have hdotCard :
      ((Finset.univ : Finset (TransverseQuotientSites Q)).image
        (QuotientReferencePlaquette.dot (Q := Q) (h := h))).card =
        Nat.card (TransverseQuotientSites Q) := by
    rw [Finset.card_image_iff.mpr hdotInj]
    simp
  have harrowCard :
      ((Finset.univ : Finset (QuotientReferenceArrowOccurrence Q h)).image
        (QuotientReferencePlaquette.arrow (Q := Q) (h := h))).card =
        ∑ e : QuotientEdgeOrbit Q,
          Int.natAbs (h.1 (quotientEdgeLift Q e).2 - h.1 (quotientEdgeLift Q e).1) := by
    rw [Finset.card_image_iff.mpr harrowInj]
    simp [QuotientReferenceArrowOccurrence, Fintype.card_sigma, Fintype.card_fin]
  have hsumByAxis :
      (∑ e : QuotientEdgeOrbit Q,
        Int.natAbs (h.1 (quotientEdgeLift Q e).2 - h.1 (quotientEdgeLift Q e).1)) =
        periodicFiberPressureArrowCount n Θ₁ Θ₂ M φ 0 +
          periodicFiberPressureArrowCount n Θ₁ Θ₂ M φ 1 := by
    rw [Fintype.sum_prod_type_right, Fin.sum_univ_two]
    simp [QuotientEdgeOrbit, quotientEdgeLift, periodicFiberPressureArrowCount,
      quotientDirectionVector, h, Q]
  have hcounts := periodicFiberPressureArrowCount_eq n Θ₁ Θ₂ M φ
  have hqcard := periodicFiberPressureQuotient_card n Θ₁ Θ₂
  have hwindow : (periodicFiberPressureWindow n Θ₁ Θ₂ M φ).card =
      Nat.card (TransverseQuotientSites Q) +
        (∑ e : QuotientEdgeOrbit Q,
          Int.natAbs (h.1 (quotientEdgeLift Q e).2 - h.1 (quotientEdgeLift Q e).1)) := by
    change (quotientReferenceWindowAll Q h).card = _
    unfold quotientReferenceWindowAll
    rw [Finset.card_union_of_disjoint hdisj, hdotCard, harrowCard]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hwindow, hsumByAxis, hqcard, hcounts.1, hcounts.2]
    simp [periodicFiberPressureArea]
    ring
  · exact hqcard
  · exact hcounts.1
  · exact hcounts.2
/-- A lower bound for the periodic quotient partition function: the empty compatible family is
one of the summands (the proof of Proposition 3.8 [`prop:periodic-fiber`]). -/
theorem periodicFiberPressurePartition_one_le (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :
    1 ≤ periodicFiberPressurePartition β n Θ₁ Θ₂ M φ := by
  classical
  let Q := periodicFiberPressureQuotient n Θ₁ Θ₂
  let h := periodicFiberPressureHeight n Θ₁ Θ₂ M φ
  let W := periodicFiberPressureWindow n Θ₁ Θ₂ M φ
  let S := quotientReferenceBudgetSupports Q h W
  let A := S.powerset.filter QuotientActualSupportsCompatible
  rw [periodicFiberPressurePartition_eq_referenceBudgetSum]
  change (1 : ENNReal) ≤ ∑ F ∈ A, ∏ D ∈ F,
    quotientDefectActivity β Q h (D : Set (TransverseQuotientSites Q))
  have hempty : (∅ : Finset (Finset (TransverseQuotientSites Q))) ∈ A := by
    simp [A, QuotientActualSupportsCompatible]
  have hnonneg (F : Finset (Finset (TransverseQuotientSites Q))) :
      0 ≤ ∏ D ∈ F,
        quotientDefectActivity β Q h (D : Set (TransverseQuotientSites Q)) := by
    positivity
  have hterm := Finset.single_le_sum (fun F hF => hnonneg F) hempty
  simpa using hterm
/-- Pressure estimate for the whole periodic reference surface. The universal constants are
those of `prop:positive-budget`; the three normal counts and exact window area are included in
the conclusion (the proof of Proposition 3.8 [`prop:periodic-fiber`]). -/
theorem periodicFiber_pressureBound :
    ∃ C β₀ : ℝ, 0 < C ∧ ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
      (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) (β : ℝ),
      β₀ ≤ β →
        (periodicFiberPressureWindow n Θ₁ Θ₂ M φ).card =
            periodicFiberPressureArea n Θ₁ Θ₂ ∧
          Nat.card (TransverseQuotientSites
            (periodicFiberPressureQuotient n Θ₁ Θ₂)) = (n : ℕ) * (Θ₁ : ℕ) ∧
          periodicFiberPressureArrowCount n Θ₁ Θ₂ M φ 0 =
            (n : ℕ) * (Θ₂ : ℕ) ∧
          periodicFiberPressureArrowCount n Θ₁ Θ₂ M φ 1 = (n : ℕ) ^ 2 ∧
          1 ≤ periodicFiberPressurePartition β n Θ₁ Θ₂ M φ ∧
          periodicFiberPressurePartition β n Θ₁ Θ₂ M φ ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) *
              (periodicFiberPressureArea n Θ₁ Θ₂ : ℝ))) := by
  obtain ⟨C, β₀, hC, hbudget⟩ := quotientReferenceBudget_positive
  refine ⟨C, β₀, hC, ?_⟩
  intro n Θ₁ Θ₂ M φ β hβ
  have hwindow := periodicFiberPressureWindow_card n Θ₁ Θ₂ M φ
  have hlower := periodicFiberPressurePartition_one_le β n Θ₁ Θ₂ M φ
  have hupper := hbudget (periodicFiberPressureQuotient n Θ₁ Θ₂)
    (periodicFiberPressureHeight n Θ₁ Θ₂ M φ)
    (periodicFiberPressureWindow n Θ₁ Θ₂ M φ) β hβ
  have hupper' : periodicFiberPressurePartition β n Θ₁ Θ₂ M φ ≤
      ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) *
        (periodicFiberPressureArea n Θ₁ Θ₂ : ℝ))) := by
    have hu : periodicFiberPressurePartition β n Θ₁ Θ₂ M φ ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) *
          ((periodicFiberPressureWindow n Θ₁ Θ₂ M φ).card : ℝ))) := by
      rw [periodicFiberPressurePartition_eq_referenceBudgetSum]
      exact hupper
    rw [hwindow.1] at hu
    exact hu
  exact ⟨hwindow.1, hwindow.2.1, hwindow.2.2.1, hwindow.2.2.2,
    hlower, hupper'⟩

/-- Weighted quotient gas factorization for any configuration weight that
factors under separated insertion, Proposition 3.8 [`prop:periodic-fiber`]. This helper is used
with the retained local HMSOS constraints, rather than the unrestricted
Boltzmann weight alone. -/
theorem quotientFiber_weightedGas_of_insertionProduct
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (w : (Cube → Bool) → ENNReal)
    (hw : ∀ {k : ℕ} (D : Fin k → Finset (TransverseQuotientSites Q))
      (I : Fin k → Cube → Bool),
      (∀ i, ((quotientSupportGraph Q).induce (D i : Set _)).Connected) →
      QuotientPairwiseSeparatedSupports Q (fun i => (D i : Set _)) →
      (∀ i, IsQuotientModification Q (I i) h (D i : Set _)) →
      w (combineQuotientPatches Q h (fun i => (D i : Set _)) I) = ∏ i, w (I i)) :
    (∑' σ : QuotientOneStepFiber Q h, w σ.1) =
      ∑' F : {F : Finset (Finset (TransverseQuotientSites Q)) //
        F ∈ quotientFiberHardCoreFamilies Q},
        ∏ i : Fin (Fintype.card {D // D ∈ F.1}),
          ∑' σ : PeriodicFiberQuotientDefect Q h (quotientSupportFamilyEnum Q F.1 i),
            w σ.1.1 := by
  classical
  have hsplit : (∑' σ : QuotientOneStepFiber Q h, w σ.1) =
      ∑' D : Finset (TransverseQuotientSites Q),
        ∑' σ : PeriodicFiberQuotientDefect Q h D, w σ.1.1 := by
    have hc (q : QuotientOneStepFiber Q h) (D : Finset (TransverseQuotientSites Q)) :
        quotientFiberDefectSupportFinset Q h q = D ↔
          quotientFiberDefectSupport Q h q = (D : Set _) := by
      rw [← quotientFiberDefectSupportFinset_coe]
      exact Finset.coe_inj.symm
    calc
      _ = ∑' D : Finset (TransverseQuotientSites Q),
          ∑' σ : {q : QuotientOneStepFiber Q h //
            quotientFiberDefectSupportFinset Q h q = D}, w σ.1.1 :=
        (ENNReal.tsum_fiberwise (fun q => w q.1)
          (quotientFiberDefectSupportFinset Q h)).symm
      _ = _ := by
        apply tsum_congr
        intro D
        exact (Equiv.subtypeEquivRight (fun q => hc q D)).tsum_eq (fun q => w q.1.1)
  rw [hsplit]
  let e := quotientSupportComponentsEquiv Q
  calc
    _ = ∑' F : {F : Finset (Finset (TransverseQuotientSites Q)) //
        F ∈ quotientFiberHardCoreFamilies Q},
        ∑' σ : PeriodicFiberQuotientDefect Q h (F.1.biUnion id), w σ.1.1 := by
      exact (e.symm.tsum_eq (fun D =>
        ∑' σ : PeriodicFiberQuotientDefect Q h D, w σ.1.1)).symm
    _ = _ := by
      apply tsum_congr
      intro F
      have hF := Finset.mem_filter.mp F.2
      have hsub := Finset.mem_powerset.mp hF.1
      let D := quotientSupportFamilyEnum Q F.1
      have hc : ∀ i, ((quotientSupportGraph Q).induce (D i : Set _)).Connected := by
        intro i
        have hm := hsub (quotientSupportFamilyEnum_mem Q F.1 i)
        exact (show IsQuotientConnectedSupport Q (D i) from by
          simpa [quotientFiberConnectedSupports, D] using hm).2
      have hs := quotientSupportFamilyEnum_pairwiseSeparated Q F.1 hF.2
      have hu := quotientSupportFamilyEnum_union Q F.1
      rw [← hu]
      let d := quotientFiberFixedFamilyEquiv Q h D hc hs
      calc
        _ = ∑' I : ∀ i, PeriodicFiberQuotientDefect Q h (D i),
            w (d.symm I).1.1 :=
          (d.symm.tsum_eq (fun σ => w σ.1.1)).symm
        _ = ∑' I : ∀ i, PeriodicFiberQuotientDefect Q h (D i),
            ∏ i, w (I i).1.1 := by
          apply tsum_congr
          intro I
          exact hw D (quotientFiberFamilyPatchConfig Q h D I) hc hs
            (fun i => (quotientFiberDefectModificationEquiv Q h (D i) (I i)).2)
        _ = _ := ennreal_tsum_finPi_prod _
          (fun i => PeriodicFiberQuotientDefect Q h (D i)) (fun i σ => w σ.1.1)

end TiltedIsing.Impl.Sos
end
