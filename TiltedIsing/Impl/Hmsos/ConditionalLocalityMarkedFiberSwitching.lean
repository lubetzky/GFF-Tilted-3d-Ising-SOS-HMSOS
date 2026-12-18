-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityKernel
public import TiltedIsing.Impl.Hmsos.ConditionalLocalitySwitching
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMarkedGas
public import TiltedIsing.Impl.Sos.PeriodicFiberHmsosGas

/-! # Marked periodic defects as the switching polymers

Each polymer carries both its connected quotient support and the complete isolated cube
configuration, hence its full spin-change mark. This is the carrier for the exact periodic fiber
factorization (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl.Ising
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

noncomputable local instance markedFiberSiteDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

noncomputable local instance markedFiberQuotientSiteDecidableEq
    (Q : FiniteTransverseQuotient) : DecidableEq (TransverseQuotientSites Q) :=
  TiltedIsing.Impl.Sos.quotientSitesDecidableEq Q

/-- A full periodic polymer state: its connected quotient support, exact-support one-step fiber
state, and HMSOS coordinate monotonicity. The fiber state retains every cube value, not just the
support (§6.3.1 [`sec:hmsos-reconstruction`]). -/
structure HmsosPeriodicMarkedDefect {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) where
  support : Finset (TransverseTorus n Θ₁ Θ₂)
  state : PeriodicFiberQuotientDefect (periodicFootprintQuotient n Θ₁ Θ₂)
    φ.quotientHeight support
  supportConnected : IsQuotientConnectedSupport
    (periodicFootprintQuotient n Θ₁ Θ₂) support
  coordinateMonotone : HMSOSLocalMonotonicity state.1.1

/-- The complete relative spin-change function carried by a marked defect. -/
@[expose] noncomputable def hmsosPeriodicMarkedDefectSpinChange
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (d : HmsosPeriodicMarkedDefect φ) : Cube → Bool :=
  hmsosIsolatedSpinChange φ d.state.1 d.support

/-- Two marked polymers are compatible exactly when their supports are nonadjacent in the
quotient interaction graph. The marks remain part of the atom type and are exchanged intact. -/
def hmsosPeriodicMarkedDefectsCompatible
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (d e : HmsosPeriodicMarkedDefect φ) : Prop :=
  ∀ v ∈ d.support, ∀ w ∈ e.support,
    ¬ quotientSqStarAdj (periodicFootprintQuotient n Θ₁ Θ₂) v w

private theorem hmsosMarkedFiber_quotientSqStarAdj_symm {n Θ₁ Θ₂ : ℕ+}
    {v w : TransverseTorus n Θ₁ Θ₂}
    (hvw : quotientSqStarAdj (periodicFootprintQuotient n Θ₁ Θ₂) v w) :
    quotientSqStarAdj (periodicFootprintQuotient n Θ₁ Θ₂) w v := by
  rcases hvw with heq | ⟨x, y, hx, hy, hadj⟩
  · exact Or.inl heq.symm
  · refine Or.inr ⟨y, x, hy, hx, ?_⟩
    rcases hadj with ⟨hne, hdist⟩
    refine ⟨hne.symm, ?_⟩
    rw [show y.1 - x.1 = -(x.1 - y.1) by omega,
      show y.2 - x.2 = -(x.2 - y.2) by omega,
      Int.natAbs_neg, Int.natAbs_neg]
    exact hdist

/-- The complete marked-defect carrier used by the carrier-independent switching theorem. -/
abbrev hmsosPeriodicMarkedDefectCarrier {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) : ContourGasCarrier where
  Carrier := HmsosPeriodicMarkedDefect φ
  compatible := hmsosPeriodicMarkedDefectsCompatible
  compatible_symm := by
    intro d e hde v hv w hw hadj
    exact hde w hw v hv (hmsosMarkedFiber_quotientSqStarAdj_symm hadj)

/-- The source's footprint cutoff, applied to a full marked polymer. -/
def hmsosPeriodicMarkedDefectInsideBall {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (d : HmsosPeriodicMarkedDefect φ) : Prop :=
  hmsosFootprintContainedInBall φ d.support o r

/-- Marked polymers visible in a reference window. The full polymer data is observed whenever
its reference footprint meets the window. -/
def hmsosPeriodicMarkedDefectTouchesWindow {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (d : HmsosPeriodicMarkedDefect φ) : Prop :=
  ∃ t ∈ periodicFootprintPattern φ d.support,
    t.1 ∈ A ∨ quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 ∈ A

/-- Set of marked polymer types observable from the reference window. -/
def hmsosPeriodicMarkedDefectWindowTypes {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (A : HmsosReferenceWindow n Θ₁ Θ₂) :
    Set (HmsosPeriodicMarkedDefect φ) :=
  {d | hmsosPeriodicMarkedDefectTouchesWindow φ A d}

/-- The isolated Boltzmann weight of a marked defect. Its value is precisely the weight of the
full spin change retained by `d.state`. -/
noncomputable def hmsosPeriodicMarkedDefectActivity {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (d : HmsosPeriodicMarkedDefect φ) : ENNReal :=
  ENNReal.ofReal (quotientFiberBoltzmannWeight β (periodicFootprintQuotient n Θ₁ Θ₂)
    φ.quotientHeight d.state.1)

/-- The same marked activity in the nonnegative-real codomain used by the generic switching
carrier. -/
noncomputable def hmsosPeriodicMarkedDefectActivityNNReal {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (d : HmsosPeriodicMarkedDefect φ) : NNReal :=
  (hmsosPeriodicMarkedDefectActivity φ β d).toNNReal

theorem hmsosPeriodicMarkedDefectActivityNNReal_coe {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (d : HmsosPeriodicMarkedDefect φ) :
    (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal) =
      hmsosPeriodicMarkedDefectActivity φ β d := by
  exact ENNReal.coe_toNNReal (ENNReal.ofReal_ne_top)

/-- A marked defect is the exact-support quotient modification it records. -/
theorem hmsosPeriodicMarkedDefect_isModification {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (d : HmsosPeriodicMarkedDefect φ) :
    IsQuotientModification (periodicFootprintQuotient n Θ₁ Θ₂)
      d.state.1.1 φ.quotientHeight (d.support : Set (TransverseTorus n Θ₁ Θ₂)) := by
  refine ⟨d.state.1.2.1, d.state.1.2.2.1, d.state.1.2.2.2, ?_⟩
  have hLift := quotientFiberDefectSupport_lift
    (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight d.state.1
  have hco : ↑(quotientFiberDefectSupportFinset
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight d.state.1) =
      quotientFiberDefectSupport (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight d.state.1 := by
    ext v
    simp [quotientFiberDefectSupportFinset, quotientFiberDefectSupport,
      Set.mem_toFinset]
  rw [hco, d.state.2] at hLift
  exact hLift

/-- Reassemble the full fiber configuration carried by a finite compatible marked family. -/
@[expose] noncomputable def hmsosPeriodicMarkedFamilyConfig {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (F : MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ))) :
    Cube → Bool := by
  classical
  let e := Fintype.equivFin {d // d ∈ F.1}
  exact combineQuotientPatches (periodicFootprintQuotient n Θ₁ Θ₂)
    φ.quotientHeight (fun i => ((e.symm i).1.support : Set (TransverseTorus n Θ₁ Θ₂)))
    (fun i => (e.symm i).1.state.1.1)

/-- Marked-family incompatibility supplies the source separation condition. -/
theorem hmsosPeriodicMarkedFamily_pairwiseSeparated {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (F : MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ))) :
    QuotientPairwiseSeparatedSupports (periodicFootprintQuotient n Θ₁ Θ₂)
      (fun i : Fin (Fintype.card {d // d ∈ F.1}) =>
        (((Fintype.equivFin {d // d ∈ F.1}).symm i).1.support :
          Set (TransverseTorus n Θ₁ Θ₂))) := by
  classical
  intro i j hij v hv w hw hadj
  let e := Fintype.equivFin {d // d ∈ F.1}
  let di := e.symm i
  let dj := e.symm j
  have hne : di.1 ≠ dj.1 := by
    intro he
    apply hij
    have hd : di = dj := Subtype.ext he
    have h := congrArg e hd
    simpa [di, dj] using h
  have hcomp := F.2 di.2 dj.2 hne
  exact hcomp v hv w hw hadj

/-- Complete HMSOS fiber states: quotient one-step states with both transverse monotonicities. -/
abbrev HmsosPeriodicCompleteFiberState {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :=
  {σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight //
    HMSOSLocalMonotonicity σ.1}

theorem hmsosPeriodicReferenceMonotone {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    HMSOSLocalMonotonicity (sosSpin φ.quotientHeight.val) := by
  rw [φ.quotientHeight_spin]
  exact ⟨hmsos_antitone_of_monotone3 φ.sortSpin_monotone 0,
    hmsos_antitone_of_monotone3 φ.sortSpin_monotone 1⟩

theorem hmsosMarkedComponentFinset_mem (Q : FiniteTransverseQuotient)
    (U : Finset (TransverseQuotientSites Q))
    (c : (QuotientSupportGraphOn Q U).ConnectedComponent)
    (x : TransverseQuotientSites Q) :
    x ∈ quotientSupportComponentFinset Q U c ↔
      ∃ hx : x ∈ U,
        (QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hx⟩ = c := by
  classical
  simp [quotientSupportComponentFinset]

theorem hmsosMarkedComponentFinset_nonempty (Q : FiniteTransverseQuotient)
    (U : Finset (TransverseQuotientSites Q))
    (c : (QuotientSupportGraphOn Q U).ConnectedComponent) :
    (quotientSupportComponentFinset Q U c).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := c.exists_rep
  refine ⟨x.1, (hmsosMarkedComponentFinset_mem Q U c x).mpr ?_⟩
  change (QuotientSupportGraphOn Q U).connectedComponentMk x = c at hx
  exact ⟨x.2, hx⟩

theorem hmsosMarkedComponentFinset_connected (Q : FiniteTransverseQuotient)
    (U : Finset (TransverseQuotientSites Q))
    (c : (QuotientSupportGraphOn Q U).ConnectedComponent) :
    ((quotientSupportGraph Q).induce
      (quotientSupportComponentFinset Q U c : Set (TransverseQuotientSites Q))).Connected := by
  classical
  let C := quotientSupportComponentFinset Q U c
  haveI : Nonempty {v : TransverseQuotientSites Q // v ∈ C} := by
    obtain ⟨x, hx⟩ := hmsosMarkedComponentFinset_nonempty Q U c
    exact ⟨⟨x, hx⟩⟩
  refine ⟨?_⟩
  intro a b
  obtain ⟨haU, hca⟩ := (hmsosMarkedComponentFinset_mem Q U c a.1).mp a.2
  obtain ⟨hbU, hcb⟩ := (hmsosMarkedComponentFinset_mem Q U c b.1).mp b.2
  let a' : {x : {v : TransverseQuotientSites Q // v ∈ U} // x ∈ c} :=
    ⟨⟨a.1, haU⟩, by simpa [hca]⟩
  let b' : {x : {v : TransverseQuotientSites Q // v ∈ U} // x ∈ c} :=
    ⟨⟨b.1, hbU⟩, by simpa [hcb]⟩
  have hab' : c.toSimpleGraph.Reachable a' b' :=
    SimpleGraph.ConnectedComponent.connected_toSimpleGraph c |>.preconnected a' b'
  obtain ⟨p⟩ := hab'
  let f : c → {z : TransverseQuotientSites Q // z ∈ C} := fun z =>
    ⟨z.1.1, (hmsosMarkedComponentFinset_mem Q U c z.1.1).mpr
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

theorem hmsosMarkedComponentFamily_compatible (Q : FiniteTransverseQuotient)
    (U : Finset (TransverseQuotientSites Q)) :
    QuotientActualSupportsCompatible (quotientSupportComponentFamily Q U) := by
  classical
  intro A hA B hB hne x hx y hy hxy
  rcases Finset.mem_image.mp hA with ⟨c, -, rfl⟩
  rcases Finset.mem_image.mp hB with ⟨d, -, rfl⟩
  obtain ⟨hxU, hcx⟩ := (hmsosMarkedComponentFinset_mem Q U c x).mp hx
  obtain ⟨hyU, hdy⟩ := (hmsosMarkedComponentFinset_mem Q U d y).mp hy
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

theorem hmsosMarkedComponentFamily_member_connected {Q : FiniteTransverseQuotient}
    {U : Finset (TransverseQuotientSites Q)}
    {D : Finset (TransverseQuotientSites Q)}
    (hD : D ∈ quotientSupportComponentFamily Q U) : IsQuotientConnectedSupport Q D := by
  classical
  rcases Finset.mem_image.mp hD with ⟨c, -, rfl⟩
  exact ⟨hmsosMarkedComponentFinset_nonempty Q U c,
    hmsosMarkedComponentFinset_connected Q U c⟩

theorem hmsosMarkedComponentFinset_subset (Q : FiniteTransverseQuotient)
    (U : Finset (TransverseQuotientSites Q))
    (c : (QuotientSupportGraphOn Q U).ConnectedComponent) :
    quotientSupportComponentFinset Q U c ⊆ U := by
  intro x hx
  exact (hmsosMarkedComponentFinset_mem Q U c x).mp hx |>.choose

theorem hmsosMarkedComponentFamily_union (Q : FiniteTransverseQuotient)
    (U : Finset (TransverseQuotientSites Q)) :
    (quotientSupportComponentFamily Q U).biUnion id = U := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩
    rcases Finset.mem_image.mp hC with ⟨c, -, rfl⟩
    exact hmsosMarkedComponentFinset_subset Q U c hxC
  · intro hx
    let c := (QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hx⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨quotientSupportComponentFinset Q U c, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
    · exact (hmsosMarkedComponentFinset_mem Q U c x).mpr ⟨hx, rfl⟩

theorem hmsosMarkedAdjacent_mem_support_of_union (Q : FiniteTransverseQuotient)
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

theorem hmsosMarkedComponentFinset_eq_of_family_piece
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
    obtain ⟨hyU, hyc⟩ := (hmsosMarkedComponentFinset_mem Q U c y).mp hy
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
        have hvA := hmsosMarkedAdjacent_mem_support_of_union Q F hsep hA hu v.2 hadj.2
        exact ih hvA
    exact hwalk p hxA
  · intro hyA
    have hyU : y ∈ U := Finset.mem_biUnion.mpr ⟨A, hA, hyA⟩
    let hf : QuotientSupportGraphOn Q A →g QuotientSupportGraphOn Q U := {
      toFun := fun z => ⟨z.1, Finset.mem_biUnion.mpr ⟨A, hA, z.2⟩⟩
      map_rel' := by intro a b hab; simpa using hab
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
    exact (hmsosMarkedComponentFinset_mem Q U c y).mpr
      ⟨hyU, hcomponents.symm.trans hxc⟩

theorem hmsosMarkedComponentFamily_eq_of_connectedSeparated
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
    obtain ⟨x, hxC⟩ := hmsosMarkedComponentFinset_nonempty Q U c
    have hxU := hmsosMarkedComponentFinset_subset Q U c hxC
    obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hxU
    obtain ⟨hxUC, hxc⟩ := (hmsosMarkedComponentFinset_mem Q U c x).mp hxC
    have hBC := hmsosMarkedComponentFinset_eq_of_family_piece Q F hconn hsep hB hxB c hxc
    exact (hcA.symm.trans hBC) ▸ hB
  · intro hA
    obtain ⟨x, hxA⟩ := hnonempty A hA
    have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩
    let c := (QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hxU⟩
    have hxc : (QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hxU⟩ = c := rfl
    have hAC := hmsosMarkedComponentFinset_eq_of_family_piece Q F hconn hsep hA hxA c hxc
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hAC⟩

theorem hmsosPeriodicMarkedFamily_supports_connectedSeparated {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (F : MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ))) :
    let S := F.1.image (fun d => d.support)
    (∀ D ∈ S, IsQuotientConnectedSupport
        (periodicFootprintQuotient n Θ₁ Θ₂) D) ∧
      QuotientActualSupportsCompatible S := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let S : Finset (Finset (TransverseQuotientSites
      (periodicFootprintQuotient n Θ₁ Θ₂))) :=
    F.1.image (fun d => d.support)
  refine ⟨?_, ?_⟩
  · intro D hD
    rcases Finset.mem_image.mp hD with ⟨d, hd, rfl⟩
    exact d.supportConnected
  · intro A hA B hB hne x hx y hy hxy
    rcases Finset.mem_image.mp hA with ⟨d, hd, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨e, he, rfl⟩
    have hde : d ≠ e := by
      intro h
      subst e
      exact hne rfl
    exact F.2 hd he hde x hx y hy hxy

theorem hmsosPeriodicCompleteState_isModification {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (σ : HmsosPeriodicCompleteFiberState φ) :
    IsQuotientModification (periodicFootprintQuotient n Θ₁ Θ₂) σ.1.1
      φ.quotientHeight
      ((quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight σ.1 : Finset (TransverseQuotientSites
          (periodicFootprintQuotient n Θ₁ Θ₂))) : Set (TransverseQuotientSites
            (periodicFootprintQuotient n Θ₁ Θ₂))) := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  refine ⟨σ.1.2.1, σ.1.2.2.1, σ.1.2.2.2, ?_⟩
  have hLift := quotientFiberDefectSupport_lift Q φ.quotientHeight σ.1
  exact hLift

/-- Isolate one connected component of a complete state, retaining its full marked state. -/
noncomputable def hmsosPeriodicCompleteState_componentAtom {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (σ : HmsosPeriodicCompleteFiberState φ)
    (D : Finset (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂)))
    (hD : D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
      (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight σ.1)) : HmsosPeriodicMarkedDefect φ := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let U := quotientFiberDefectSupportFinset
    (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight σ.1
  let C := quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂) U
  let e := Fintype.equivFin {E // E ∈ C}
  let Dfam : Fin (Fintype.card {E // E ∈ C}) → Set (TransverseQuotientSites Q) :=
    fun i => (e.symm i).1
  let hsep : QuotientPairwiseSeparatedSupports Q Dfam := by
    intro i j hij x hx y hy hadj
    let di := e.symm i
    let dj := e.symm j
    have hne : di.1 ≠ dj.1 := by
      intro heq
      apply hij
      have hdi : di = dj := Subtype.ext heq
      have h := congrArg e hdi
      simpa [di, dj] using h
    exact hmsosMarkedComponentFamily_compatible Q U di.1 di.2 dj.1 dj.2 hne
      x hx y hy hadj
  have hUnion : (⋃ i, Dfam i) = (U : Set (TransverseQuotientSites Q)) := by
    ext v
    simp only [Set.mem_iUnion, Finset.mem_coe]
    constructor
    · rintro ⟨i, hi⟩
      rw [← hmsosMarkedComponentFamily_union Q U]
      exact Finset.mem_biUnion.mpr ⟨(e.symm i).1, (e.symm i).2, hi⟩
    · intro hv
      rw [← hmsosMarkedComponentFamily_union Q U] at hv
      rcases Finset.mem_biUnion.mp hv with ⟨E, hE, hvE⟩
      let i := e ⟨E, hE⟩
      exact ⟨i, by simpa [Dfam, e, i] using hvE⟩
  have hmodUnion : IsQuotientModification Q σ.1.1 φ.quotientHeight (⋃ i, Dfam i) := by
    rw [hUnion]
    exact hmsosPeriodicCompleteState_isModification σ
  let i := e ⟨D, hD⟩
  let patch := isolateQuotientPatch Q φ.quotientHeight (Dfam i) σ.1.1
  have hmod := quotient_polymer_deletion Q φ.quotientHeight Dfam σ.1.1 hsep hmodUnion i
  have hpatch : IsQuotientModification Q patch φ.quotientHeight (D : Set _) := by
    simpa [patch, Dfam, i] using hmod
  let q : QuotientOneStepFiber Q φ.quotientHeight :=
    ⟨patch, hpatch.1, hpatch.2.1, hpatch.2.2.1⟩
  have hqsupport : quotientFiberDefectSupport Q φ.quotientHeight q = (D : Set _) := by
    ext v
    change quotientSiteRepresentative Q v ∈ PlaneDiffSupport patch φ.quotientHeight.val ↔ v ∈ D
    rw [hpatch.2.2.2]
    simp [quotientSupportLift, quotientSiteRepresentative_spec]
  have hmono0 := quotient_isolate_preserves_antitone Q φ.quotientHeight Dfam σ.1.1
    hsep hmodUnion.2.2.2 0 (hmsosPeriodicReferenceMonotone φ).1 σ.2.1 i
  have hmono1 := quotient_isolate_preserves_antitone Q φ.quotientHeight Dfam σ.1.1
    hsep hmodUnion.2.2.2 1 (hmsosPeriodicReferenceMonotone φ).2 σ.2.2 i
  exact ⟨D, ⟨q, hqsupport⟩,
    hmsosMarkedComponentFamily_member_connected hD, ⟨hmono0, hmono1⟩⟩

theorem hmsosPeriodicCompleteState_componentAtom_config {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (σ : HmsosPeriodicCompleteFiberState φ)
    (D : Finset (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂)))
    (hD : D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
      (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight σ.1)) :
    (hmsosPeriodicCompleteState_componentAtom σ D hD).state.1.1 =
      isolateQuotientPatch (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight
        (D : Set _) σ.1.1 := by
  simp [hmsosPeriodicCompleteState_componentAtom]

/-- Decompose a complete fiber state into its connected marked-defect family. -/
noncomputable def hmsosPeriodicCompleteState_toMarkedFamily {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (σ : HmsosPeriodicCompleteFiberState φ) :
    MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ)) := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let U := quotientFiberDefectSupportFinset
    (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight σ.1
  let C := quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂) U
  let atom : {D // D ∈ C} → HmsosPeriodicMarkedDefect φ := fun D =>
    hmsosPeriodicCompleteState_componentAtom σ D.1 D.2
  let F := Finset.univ.image atom
  refine ⟨F, ?_⟩
  intro d hd e he hne
  rcases Finset.mem_image.mp hd with ⟨i, -, rfl⟩
  rcases Finset.mem_image.mp he with ⟨j, -, rfl⟩
  have hindex : i ≠ j := by
    intro hij
    subst j
    exact hne rfl
  have hDne : i.1 ≠ j.1 := by
    intro h
    apply hindex
    exact Subtype.ext h
  have hsep := hmsosMarkedComponentFamily_compatible Q U
  have hcomp := hsep i.1 i.2 j.1 j.2 hDne
  intro v hv w hw hadj
  exact hcomp v hv w hw hadj

/-- Combine a compatible family of marked defects into its complete fiber state. This is the
insertion direction of the exact polymer/fiber bijection. -/
noncomputable def hmsosPeriodicMarkedFamily_toState {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (F : MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ))) :
    HmsosPeriodicCompleteFiberState φ := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let e := Fintype.equivFin {d // d ∈ F.1}
  let D : Fin (Fintype.card {d // d ∈ F.1}) → Set (TransverseTorus n Θ₁ Θ₂) :=
    fun i => (e.symm i).1.support
  let I : Fin (Fintype.card {d // d ∈ F.1}) → Cube → Bool :=
    fun i => (e.symm i).1.state.1.1
  let hsep := hmsosPeriodicMarkedFamily_pairwiseSeparated F
  have hpatch (i : Fin (Fintype.card {d // d ∈ F.1})) :
      IsQuotientModification Q (I i) φ.quotientHeight (D i) := by
    exact hmsosPeriodicMarkedDefect_isModification (e.symm i).1
  have hin := quotient_polymer_insertion Q φ.quotientHeight D I hsep hpatch
  let hfiber : QuotientOneStepFiber Q φ.quotientHeight :=
    ⟨combineQuotientPatches Q φ.quotientHeight D I,
      hin.1.1, hin.1.2.1, hin.1.2.2.1⟩
  have hmono : HMSOSLocalMonotonicity hfiber.1 := by
    refine ⟨?_, ?_⟩
    · simpa only [hfiber] using quotient_polymer_preserves_antitone Q φ.quotientHeight D I 0
        (hmsosPeriodicReferenceMonotone φ).1
        (fun i => (e.symm i).1.coordinateMonotone.1) hsep
        (fun i => (hpatch i).2.2.2)
    · simpa only [hfiber] using quotient_polymer_preserves_antitone Q φ.quotientHeight D I 1
        (hmsosPeriodicReferenceMonotone φ).2
        (fun i => (e.symm i).1.coordinateMonotone.2) hsep
        (fun i => (hpatch i).2.2.2)
  exact ⟨hfiber, hmono⟩

/-- The inserted full fiber configuration equals the state produced by reassembling its
component marks. -/
theorem hmsosPeriodicMarkedFamily_toState_config {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (F : MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ))) :
    (hmsosPeriodicMarkedFamily_toState F).1.1 = hmsosPeriodicMarkedFamilyConfig F := rfl

/-- The defect support of the state assembled from marked atoms is exactly their support union.
This is the support clause of the periodic polymer bijection. -/
theorem hmsosPeriodicMarkedFamily_toState_support {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (F : MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ))) :
    quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight (hmsosPeriodicMarkedFamily_toState F).1 =
      F.1.biUnion (fun d => d.support) := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let e := Fintype.equivFin {d // d ∈ F.1}
  let D : Fin (Fintype.card {d // d ∈ F.1}) → Set (TransverseTorus n Θ₁ Θ₂) :=
    fun i => (e.symm i).1.support
  let I : Fin (Fintype.card {d // d ∈ F.1}) → Cube → Bool :=
    fun i => (e.symm i).1.state.1.1
  have hsep := hmsosPeriodicMarkedFamily_pairwiseSeparated F
  have hpatch (i : Fin (Fintype.card {d // d ∈ F.1})) :
      IsQuotientModification Q (I i) φ.quotientHeight (D i) :=
    hmsosPeriodicMarkedDefect_isModification (e.symm i).1
  have hin := quotient_polymer_insertion Q φ.quotientHeight D I hsep hpatch
  have hmod : PlaneDiffSupport (hmsosPeriodicMarkedFamilyConfig F) φ.quotientHeight.val =
      quotientSupportLift Q (⋃ i, D i) := by
    simpa [hmsosPeriodicMarkedFamilyConfig, D, I, e] using hin.1.2.2.2
  have hsupport : quotientFiberDefectSupport Q φ.quotientHeight
      (hmsosPeriodicMarkedFamily_toState F).1 = ⋃ i, D i := by
    ext v
    change quotientSiteRepresentative Q v ∈
      PlaneDiffSupport (hmsosPeriodicMarkedFamily_toState F).1.1
        φ.quotientHeight.val ↔ _
    rw [hmsosPeriodicMarkedFamily_toState_config F, hmod]
    simp [quotientSupportLift, quotientSiteRepresentative_spec]
    exact Iff.rfl
  have hcoeff : ((quotientFiberDefectSupportFinset Q φ.quotientHeight
      (hmsosPeriodicMarkedFamily_toState F).1 : Finset (TransverseQuotientSites Q)) :
        Set (TransverseQuotientSites Q)) =
      quotientFiberDefectSupport Q φ.quotientHeight
        (hmsosPeriodicMarkedFamily_toState F).1 := by
    ext v
    simp [quotientFiberDefectSupportFinset, quotientFiberDefectSupport]
  apply Finset.coe_injective
  rw [hcoeff, hsupport]
  ext v
  constructor
  · intro hv
    rcases Set.mem_iUnion.mp hv with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr ⟨(e.symm i).1,
      (e.symm i).2, by simpa [D, e] using hi⟩
  · intro hv
    rcases Finset.mem_biUnion.mp hv with ⟨d, hd, hvd⟩
    let i := e ⟨d, hd⟩
    exact Set.mem_iUnion.mpr ⟨i, by simpa [D, e, i] using hvd⟩

private theorem hmsosPeriodicMarkedDefect_ext_of_support_config {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    {d e : HmsosPeriodicMarkedDefect φ}
    (hsupport : d.support = e.support)
    (hconfig : d.state.1.1 = e.state.1.1) : d = e := by
  cases d with
  | mk dSupport dState dConnected dMonotone =>
    cases e with
    | mk eSupport eState eConnected eMonotone =>
      dsimp at hsupport hconfig ⊢
      subst eSupport
      have hstate : dState = eState := by
        apply Subtype.ext
        apply Subtype.ext
        exact hconfig
      subst eState
      rfl

/-- Reassembling a compatible family and decomposing the result recovers every full marked
component. Connected support components are identified by the connected-separated support lemma,
while `periodicFiber_isolate_combine` recovers the entire spin-change mark. This is the reverse
bijection clause in the exact polymer factorization (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosPeriodicMarkedFamily_toState_toMarkedFamily {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (F : MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ))) :
    hmsosPeriodicCompleteState_toMarkedFamily (hmsosPeriodicMarkedFamily_toState F) = F := by
  classical
  let τ := hmsosPeriodicMarkedFamily_toState F
  let U := quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
    φ.quotientHeight (hmsosPeriodicMarkedFamily_toState F).1
  let C := quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂) U
  let S : Finset (Finset (TransverseQuotientSites
      (periodicFootprintQuotient n Θ₁ Θ₂))) :=
    F.1.image (fun d => d.support)
  let V : Finset (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂)) :=
    F.1.biUnion (fun d => d.support)
  let eF := Fintype.equivFin {d // d ∈ F.1}
  let D : Fin (Fintype.card {d // d ∈ F.1}) →
      Set (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂)) :=
    fun i => let dSupport : Finset (TransverseQuotientSites
        (periodicFootprintQuotient n Θ₁ Θ₂)) := (eF.symm i).1.support
      (dSupport : Set (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂)))
  let I : Fin (Fintype.card {d // d ∈ F.1}) → Cube → Bool :=
    fun i => (eF.symm i).1.state.1.1
  have hsep := hmsosPeriodicMarkedFamily_pairwiseSeparated F
  have hpatch (i : Fin (Fintype.card {d // d ∈ F.1})) :
      IsQuotientModification (periodicFootprintQuotient n Θ₁ Θ₂) (I i) φ.quotientHeight (D i) :=
    hmsosPeriodicMarkedDefect_isModification (eF.symm i).1
  have hIsoAll := periodicFiber_isolate_combine (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight D I hsep hpatch
  have hconnectedSeparated := hmsosPeriodicMarkedFamily_supports_connectedSeparated F
  have hnonempty : ∀ E ∈ S, E.Nonempty := by
    intro E hE
    rcases Finset.mem_image.mp hE with ⟨d, hd, rfl⟩
    exact (d.supportConnected).1
  have hconnected : ∀ E ∈ S,
      ((quotientSupportGraph (periodicFootprintQuotient n Θ₁ Θ₂)).induce (E : Set (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂)))).Connected := by
    intro E hE
    exact (hconnectedSeparated.1 E hE).2
  have hcomponentsUnion :
      quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂) (S.biUnion id) = S :=
    hmsosMarkedComponentFamily_eq_of_connectedSeparated (periodicFootprintQuotient n Θ₁ Θ₂) S hnonempty hconnected
      hconnectedSeparated.2
  have hstateSupport : U = V := by
    change quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight (hmsosPeriodicMarkedFamily_toState F).1 =
        F.1.biUnion (fun d => d.support)
    convert hmsosPeriodicMarkedFamily_toState_support F using 1 <;> rfl
  have hfamilySupport : V = S.biUnion id := by
    ext (x : TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂))
    constructor
    · intro hx
      rcases Finset.mem_biUnion.mp hx with ⟨d, hd, hxd⟩
      exact Finset.mem_biUnion.mpr ⟨d.support,
        Finset.mem_image.mpr ⟨d, hd, rfl⟩, hxd⟩
    · intro hx
      rcases Finset.mem_biUnion.mp hx with ⟨E, hE, hxE⟩
      rcases Finset.mem_image.mp hE with ⟨d, hd, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨d, hd, hxE⟩
  have hsupportUnion : U = S.biUnion id := by
    exact hstateSupport.trans hfamilySupport
  have hcomponents : C = S := by
    change quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂) U = S
    rw [hsupportUnion]
    exact hcomponentsUnion
  have hAtomEq (d : HmsosPeriodicMarkedDefect φ) (hd : d ∈ F.1)
      (hdC : (d.support : Finset (TransverseQuotientSites
        (periodicFootprintQuotient n Θ₁ Θ₂))) ∈ C) :
      hmsosPeriodicCompleteState_componentAtom τ
        (d.support : Finset (TransverseQuotientSites
          (periodicFootprintQuotient n Θ₁ Θ₂))) hdC = d := by
    have hcomponentConfig := hmsosPeriodicCompleteState_componentAtom_config τ
      (d.support : Finset (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂))) hdC
    let i := eF ⟨d, hd⟩
    let dS : Finset (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂)) :=
      d.support
    have hindex : eF.symm i = ⟨d, hd⟩ := by
      simp [i]
    have hIsoConfig : isolateQuotientPatch (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight (D i) (hmsosPeriodicMarkedFamilyConfig F) =
          d.state.1.1 := by
      have h := hIsoAll i
      dsimp [I] at h
      rw [hindex] at h
      change isolateQuotientPatch (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight (D i) (hmsosPeriodicMarkedFamilyConfig F) = d.state.1.1 at h
      convert h using 1 <;> rfl
    have hD_i : D i = (dS : Set _) := by
      simp [D, dS, eF, i]
    have hIso : isolateQuotientPatch (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight (D i) τ.1.1 = d.state.1.1 := by
      rw [hmsosPeriodicMarkedFamily_toState_config F]
      exact hIsoConfig
    have hconfig :
        (hmsosPeriodicCompleteState_componentAtom τ
          (d.support : Finset (TransverseQuotientSites
            (periodicFootprintQuotient n Θ₁ Θ₂))) hdC).state.1.1 =
          d.state.1.1 := by
      calc
        _ = isolateQuotientPatch (periodicFootprintQuotient n Θ₁ Θ₂)
            φ.quotientHeight (dS : Set _) τ.1.1 := by simpa [dS] using hcomponentConfig
        _ = isolateQuotientPatch (periodicFootprintQuotient n Θ₁ Θ₂)
            φ.quotientHeight (D i) τ.1.1 := by rw [hD_i]
        _ = d.state.1.1 := hIso
    apply hmsosPeriodicMarkedDefect_ext_of_support_config
    · rfl
    · exact hconfig
  apply Subtype.ext
  apply Finset.ext
  intro d
  constructor
  · intro hd
    rcases Finset.mem_image.mp hd with ⟨E, hE, hAtom⟩
    have hES : E.1 ∈ S := by
      rw [← hcomponents]
      exact E.2
    rcases Finset.mem_image.mp hES with ⟨d', hd', hD⟩
    have hd'C : (d'.support : Finset (TransverseQuotientSites
        (periodicFootprintQuotient n Θ₁ Θ₂))) ∈ C := by
      rw [hcomponents]
      exact Finset.mem_image.mpr ⟨d', hd', rfl⟩
    have hsupport :
        (hmsosPeriodicCompleteState_componentAtom τ E.1 E.2).support = d'.support := by
      have hatomSupport :
          (hmsosPeriodicCompleteState_componentAtom τ E.1 E.2).support =
            (E.1 : Finset (TransverseTorus n Θ₁ Θ₂)) := rfl
      have hDSupport : (E.1 : Finset (TransverseTorus n Θ₁ Θ₂)) = d'.support :=
        congrArg (fun T : Finset (TransverseQuotientSites
          (periodicFootprintQuotient n Θ₁ Θ₂)) =>
            (T : Finset (TransverseTorus n Θ₁ Θ₂))) hD.symm
      exact hatomSupport.trans hDSupport
    have hconfig :
        (hmsosPeriodicCompleteState_componentAtom τ E.1 E.2).state.1.1 = d'.state.1.1 := by
      have hc := hmsosPeriodicCompleteState_componentAtom_config τ
        E.1 E.2
      have hc' := hAtomEq d' hd' hd'C
      have hcConfig := congrArg
        (fun a : HmsosPeriodicMarkedDefect φ => a.state.1.1) hc'
      rw [hc, ← hD]
      rw [hmsosPeriodicCompleteState_componentAtom_config τ
        (d'.support : Finset (TransverseQuotientSites
          (periodicFootprintQuotient n Θ₁ Θ₂))) hd'C] at hcConfig
      exact hcConfig
    have hmark := hmsosPeriodicMarkedDefect_ext_of_support_config hsupport hconfig
    have hde : d = d' := by
      calc
        d = hmsosPeriodicCompleteState_componentAtom τ E.1 E.2 := hAtom.symm
        _ = d' := hmark
    exact hde ▸ hd'
  · intro hd
    have hdS : (d.support : Finset (TransverseQuotientSites
        (periodicFootprintQuotient n Θ₁ Θ₂))) ∈ S :=
      Finset.mem_image.mpr ⟨d, hd, rfl⟩
    have hdC : (d.support : Finset (TransverseQuotientSites
        (periodicFootprintQuotient n Θ₁ Θ₂))) ∈ C := by
      rw [hcomponents]
      exact hdS
    apply Finset.mem_image.mpr
    refine ⟨⟨(d.support : Finset (TransverseQuotientSites
        (periodicFootprintQuotient n Θ₁ Θ₂))), hdC⟩, Finset.mem_univ _, ?_⟩
    change hmsosPeriodicCompleteState_componentAtom τ
      (d.support : Finset (TransverseQuotientSites
        (periodicFootprintQuotient n Θ₁ Θ₂))) hdC = d
    exact hAtomEq d hd hdC

/-- Decomposing a complete state and reassembling its marked components recovers its full
configuration, including the values of every cube in each mark. This is the configuration
bijection in the exact marked polymer factorization (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosPeriodicMarkedFamily_toState_toMarkedFamily_config {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (σ : HmsosPeriodicCompleteFiberState φ) :
    (hmsosPeriodicMarkedFamily_toState
      (hmsosPeriodicCompleteState_toMarkedFamily σ)).1.1 = σ.1.1 := by
  classical
  let U := quotientFiberDefectSupportFinset
    (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight σ.1
  let C := quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂) U
  let e := Fintype.equivFin {E // E ∈ C}
  let F := hmsosPeriodicCompleteState_toMarkedFamily σ
  letI : DecidableEq (HmsosPeriodicMarkedDefect φ) := Classical.decEq _
  let eF := Fintype.equivFin {d // d ∈ F.1}
  let D : Fin (Fintype.card {d // d ∈ F.1}) →
      Set (TransverseTorus n Θ₁ Θ₂) :=
    fun i => (eF.symm i).1.support
  let I : Fin (Fintype.card {d // d ∈ F.1}) → Cube → Bool :=
    fun i => (eF.symm i).1.state.1.1
  have hFset : F.1 = Finset.univ.image
      (fun E : {E // E ∈ C} =>
        hmsosPeriodicCompleteState_componentAtom σ E.1 E.2) := rfl
  have hfull : C.biUnion id = U := hmsosMarkedComponentFamily_union
    (periodicFootprintQuotient n Θ₁ Θ₂) U
  have hcfg : hmsosPeriodicMarkedFamilyConfig F = σ.1.1 := by
    change combineQuotientPatches (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight D I = σ.1.1
    funext c
    simp only [combineQuotientPatches]
    split_ifs with hx
    ·
      let d := (eF.symm (Classical.choose hx)).1
      have hdF : d ∈ F.1 := (eF.symm (Classical.choose hx)).2
      have hmem : d ∈ Finset.univ.image
          (fun E : {E // E ∈ C} =>
            hmsosPeriodicCompleteState_componentAtom σ E.1 E.2) := by
        rw [← hFset]
        exact hdF
      rcases Finset.mem_image.mp hmem with ⟨E, hE, hAtom⟩
      have hAtomSupport := congrArg HmsosPeriodicMarkedDefect.support hAtom
      have hComponentSupport :
          (hmsosPeriodicCompleteState_componentAtom σ E.1 E.2).support = E.1 := rfl
      have hAtomConfig := congrArg
        (fun a : HmsosPeriodicMarkedDefect φ => a.state.1.1) hAtom
      have hpatch := hmsosPeriodicCompleteState_componentAtom_config σ E.1 E.2
      have hpatch' : d.state.1.1 =
          isolateQuotientPatch (periodicFootprintQuotient n Θ₁ Θ₂)
            φ.quotientHeight (E.1 : Set _) σ.1.1 := by
        calc
          d.state.1.1 =
              (hmsosPeriodicCompleteState_componentAtom σ E.1 E.2).state.1.1 :=
                hAtomConfig.symm
          _ = isolateQuotientPatch (periodicFootprintQuotient n Θ₁ Θ₂)
              φ.quotientHeight (E.1 : Set _) σ.1.1 := hpatch
      have hiConfig : I (Classical.choose hx) c = d.state.1.1 c := rfl
      have hxD : QuotientAddGroup.mk (squareOfCube c) ∈ d.support := by
        change QuotientAddGroup.mk (squareOfCube c) ∈
          (eF.symm (Classical.choose hx)).1.support
        exact Classical.choose_spec hx
      have hxE : QuotientAddGroup.mk (squareOfCube c) ∈ E.1 := by
        have hxAtom : QuotientAddGroup.mk (squareOfCube c) ∈
            (hmsosPeriodicCompleteState_componentAtom σ E.1 E.2).support := by
          rw [hAtomSupport]
          exact hxD
        rw [hComponentSupport] at hxAtom
        exact hxAtom
      have hIso : isolateQuotientPatch (periodicFootprintQuotient n Θ₁ Θ₂)
          φ.quotientHeight (E.1 : Set _) σ.1.1 c = σ.1.1 c := by
        unfold isolateQuotientPatch
        split_ifs with hmem
        · rfl
        · exact (hmem hxE).elim
      rw [hiConfig, hpatch', hIso]
    ·
      have hnotU : QuotientAddGroup.mk (squareOfCube c) ∉ U := by
        intro hv
        have hvC : QuotientAddGroup.mk (squareOfCube c) ∈ C.biUnion id := by
          rw [hfull]
          exact hv
        rcases Finset.mem_biUnion.mp hvC with ⟨E, hE, hvE⟩
        have hComponentSupport :
            (hmsosPeriodicCompleteState_componentAtom σ E hE).support = E := rfl
        have hAtomMem :
            hmsosPeriodicCompleteState_componentAtom σ E hE ∈ F.1 := by
          change hmsosPeriodicCompleteState_componentAtom σ E hE ∈
            Finset.univ.image
              (fun E : {E // E ∈ C} =>
                hmsosPeriodicCompleteState_componentAtom σ E.1 E.2)
          exact Finset.mem_image.mpr ⟨⟨E, hE⟩, Finset.mem_univ _, rfl⟩
        let j := eF ⟨hmsosPeriodicCompleteState_componentAtom σ E hE, hAtomMem⟩
        have hj : QuotientAddGroup.mk (squareOfCube c) ∈ D j := by
          change QuotientAddGroup.mk (squareOfCube c) ∈
            (eF.symm (eF ⟨hmsosPeriodicCompleteState_componentAtom σ E hE,
              hAtomMem⟩)).1.support
          rw [eF.symm_apply_apply]
          have hvAtom : QuotientAddGroup.mk (squareOfCube c) ∈
              (hmsosPeriodicCompleteState_componentAtom σ E hE).support := by
            rw [hComponentSupport]
            exact hvE
          exact hvAtom
        exact hx ⟨j, hj⟩
      have hmod := hmsosPeriodicCompleteState_isModification σ
      have hnot : squareOfCube c ∉ PlaneDiffSupport σ.1.1 φ.quotientHeight.val := by
        rw [hmod.2.2.2]
        simpa [quotientSupportLift] using hnotU
      exact (eq_sosSpin_of_not_mem_diffSupport hnot).symm
  rw [hmsosPeriodicMarkedFamily_toState_config]
  exact hcfg

/-- The retained product weight of a monotone quotient-fiber state is its actual fiber
Boltzmann weight. -/
theorem hmsosPeriodicRetainedWeight_eq_fiberWeight {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.1) :
    periodicFiberRetainedWeight (fun _ _ => True) β
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight σ.1 =
      ENNReal.ofReal (quotientFiberBoltzmannWeight β
        (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight σ) := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  have hmod : IsQuotientModification Q σ.1 φ.quotientHeight
      (quotientFiberDefectSupport Q φ.quotientHeight σ) := by
    refine ⟨σ.2.1, σ.2.2.1, σ.2.2.2, ?_⟩
    have hLift := quotientFiberDefectSupport_lift Q φ.quotientHeight σ
    have hco : ((quotientFiberDefectSupportFinset Q φ.quotientHeight σ :
        Finset (TransverseQuotientSites Q)) : Set (TransverseQuotientSites Q)) =
        quotientFiberDefectSupport Q φ.quotientHeight σ := by
      ext v
      simp [quotientFiberDefectSupportFinset, quotientFiberDefectSupport]
    rw [hco] at hLift
    exact hLift
  have hretained : PeriodicFiberRetained (fun _ _ => True) σ.1 := by
    exact ⟨hmono.1, hmono.2, fun _ => trivial⟩
  rw [periodicFiberRetainedWeight, if_pos hretained]
  rw [periodicFiberRawSupport_eq Q φ.quotientHeight σ.1
    (quotientFiberDefectSupport Q φ.quotientHeight σ) hmod]
  rfl

/-- Product weight of a complete marked family equals the Boltzmann weight of its reassembled
fiber configuration. This is the source's factorization identity at the marked state level. -/
theorem hmsosPeriodicMarkedFamily_weightFactorization {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (F : MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ))) :
    ENNReal.ofReal (quotientFiberBoltzmannWeight β
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight
      (hmsosPeriodicMarkedFamily_toState F).1) =
      markedGasFamilyWeight (hmsosPeriodicMarkedDefectsCompatible (φ := φ))
        (hmsosPeriodicMarkedDefectActivity φ β) F := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let e := Fintype.equivFin {d // d ∈ F.1}
  let D : Fin (Fintype.card {d // d ∈ F.1}) → Set (TransverseTorus n Θ₁ Θ₂) :=
    fun i => (e.symm i).1.support
  let I : Fin (Fintype.card {d // d ∈ F.1}) → Cube → Bool :=
    fun i => (e.symm i).1.state.1.1
  let hsep := hmsosPeriodicMarkedFamily_pairwiseSeparated F
  have hpatch (i : Fin (Fintype.card {d // d ∈ F.1})) :
      IsQuotientModification Q (I i) φ.quotientHeight (D i) := by
    exact hmsosPeriodicMarkedDefect_isModification (e.symm i).1
  have hbase : PeriodicFiberRetained (fun _ _ => True) (sosSpin φ.quotientHeight.val) := by
    refine ⟨(hmsosPeriodicReferenceMonotone φ).1,
      (hmsosPeriodicReferenceMonotone φ).2, fun _ => trivial⟩
  have hfactor := periodicFiber_retainedWeight_product Q φ.quotientHeight D I hsep hpatch
    (fun _ _ => True) hbase β
  have hatom (i : Fin (Fintype.card {d // d ∈ F.1})) :
      periodicFiberRetainedWeight (fun _ _ => True) β Q φ.quotientHeight (I i) =
        hmsosPeriodicMarkedDefectActivity φ β (e.symm i).1 := by
    exact hmsosPeriodicRetainedWeight_eq_fiberWeight β φ
      (e.symm i).1.state.1 (e.symm i).1.coordinateMonotone
  have hprodEnum :
      (∏ i : Fin (Fintype.card {d // d ∈ F.1}),
        hmsosPeriodicMarkedDefectActivity φ β (e.symm i).1) =
      ∏ d ∈ F.1, hmsosPeriodicMarkedDefectActivity φ β d := by
    have h := Fintype.prod_equiv e.symm
      (fun i => hmsosPeriodicMarkedDefectActivity φ β (e.symm i).1)
      (fun d => hmsosPeriodicMarkedDefectActivity φ β d.1) (fun _ => rfl)
    exact h.trans (Finset.prod_coe_sort F.1 (hmsosPeriodicMarkedDefectActivity φ β))
  have hstateWeight := hmsosPeriodicRetainedWeight_eq_fiberWeight β φ
    (hmsosPeriodicMarkedFamily_toState F).1
    (hmsosPeriodicMarkedFamily_toState F).2
  calc
    _ = periodicFiberRetainedWeight (fun _ _ => True) β Q φ.quotientHeight
        (hmsosPeriodicMarkedFamily_toState F).1.1 := hstateWeight.symm
    _ = periodicFiberRetainedWeight (fun _ _ => True) β Q φ.quotientHeight
        (hmsosPeriodicMarkedFamilyConfig F) := by
          rw [hmsosPeriodicMarkedFamily_toState_config]
    _ = ∏ i : Fin (Fintype.card {d // d ∈ F.1}),
        periodicFiberRetainedWeight (fun _ _ => True) β Q φ.quotientHeight (I i) := hfactor
    _ = ∏ i : Fin (Fintype.card {d // d ∈ F.1}),
        hmsosPeriodicMarkedDefectActivity φ β (e.symm i).1 := by
          apply Finset.prod_congr rfl
          intro i hi
          exact hatom i
    _ = ∏ d ∈ F.1, hmsosPeriodicMarkedDefectActivity φ β d := hprodEnum

/-- The full-support and footprint-truncated polymer type sets for the two laws in
`prop:pi_decay`. -/
def hmsosPeriodicMarkedDefectAllowed {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ) :
    Set (HmsosPeriodicMarkedDefect φ) :=
  {d | hmsosPeriodicMarkedDefectInsideBall φ o r d}

/-- The observed full marked defect list, kept as a finite set of marked atoms before quotienting
by the source's common diagonal lift. -/
noncomputable def hmsosPeriodicMarkedDefectView {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (F : Finset (HmsosPeriodicMarkedDefect φ)) :
    Finset (HmsosPeriodicMarkedDefect φ) :=
  F.filter (hmsosPeriodicMarkedDefectTouchesWindow φ A)

theorem hmsosPeriodicMarkedDefectView_observable {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (A : HmsosReferenceWindow n Θ₁ Θ₂) :
    hmsosObservableOn (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectWindowTypes φ A)
      (hmsosPeriodicMarkedDefectView φ A) := by
  intro F G hFG
  apply Finset.ext
  intro d
  by_cases hd : hmsosPeriodicMarkedDefectTouchesWindow φ A d
  · have hmem : d ∈ F ↔ d ∈ G := by
      constructor
      · intro hF
        have hleft : d ∈ (F : Set (HmsosPeriodicMarkedDefect φ)) ∩
            hmsosPeriodicMarkedDefectWindowTypes φ A := ⟨by simpa using hF, hd⟩
        have hright := Eq.mp (congrArg
          (fun S : Set (HmsosPeriodicMarkedDefect φ) => d ∈ S) hFG) hleft
        simpa using hright.1
      · intro hG
        have hright : d ∈ (G : Set (HmsosPeriodicMarkedDefect φ)) ∩
            hmsosPeriodicMarkedDefectWindowTypes φ A := ⟨by simpa using hG, hd⟩
        have hleft := Eq.mpr (congrArg
          (fun S : Set (HmsosPeriodicMarkedDefect φ) => d ∈ S) hFG) hright
        simpa using hleft.1
    simp [hmsosPeriodicMarkedDefectView, hd, hmem]
  · simp [hmsosPeriodicMarkedDefectView, hd]

/-- Once the normalized complete and truncated marked-defect laws are identified with the fiber
laws by the exact polymer factorization, their local total variation is bounded by the generic
switching join probability. The hypotheses are precisely the finite-normalizer obligations for
those two actual marked gases. -/
theorem hmsosPeriodicMarkedFiberTV_le_joinMass {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (_β : ℝ)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hcomplete : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ _β) Set.univ)
    (htruncated : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ _β)
      (hmsosPeriodicMarkedDefectAllowed φ o r))
    (A : HmsosReferenceWindow n Θ₁ Θ₂) :
    hmsosAllowedFamilyTV hcomplete htruncated
      (hmsosPeriodicMarkedDefectView φ A) ≤
    hmsosAllowedFamilyJoinMass hcomplete htruncated
      (hmsosPeriodicMarkedDefectWindowTypes φ A) := by
  exact hmsosAllowedFamilyTV_le_joinMass hcomplete htruncated
    (hmsosPeriodicMarkedDefectWindowTypes φ A)
    (hmsosPeriodicMarkedDefectView φ A)
    (hmsosPeriodicMarkedDefectView_observable φ A)

end
end TiltedIsing.Impl.Hmsos

end
