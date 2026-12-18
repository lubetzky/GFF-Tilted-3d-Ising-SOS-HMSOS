-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityFirstExit

/-! # Changing the exterior of an actual quotient fiber state

See the proof of Lemma 4.10 [`lem:periodic-locality`]. The reference is changed only off the full lift of the
candidate support. The neighborhood agreement preserves end-reaching
paths without imposing an embedding or a large-period assumption.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Replace all columns outside a (possibly infinite) support by the new
reference graph; the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
def periodicReplaceExterior (g : Square → ℤ) (D : Set Square)
    (σ : Cube → Bool) (c : Cube) : Bool :=
  if squareOfCube c ∈ D then σ c else sosSpin g c

theorem periodicSupport_mem_nbhd1 (D : Set Square) {x : Square} (hx : x ∈ D) :
    x ∈ nbhd1 D := by
  change sInf ((fun v => (sqStarDist x v : WithTop ℕ)) '' D) ≤ 1
  apply (sInf_le (Set.mem_image_of_mem _ hx)).trans
  simp [sqStarDist_eq_supDist]

theorem periodicReplaceExterior_column (g : Square → ℤ) (D : Set Square)
    (σ : Cube → Bool) (x : Square) :
    column (periodicReplaceExterior g D σ) x =
      if x ∈ D then column σ x else column (sosSpin g) x := by
  split_ifs with hx <;> funext z <;>
    simp [column, fiber, setCubeCoord, periodicReplaceExterior, squareOfCube, hx]

theorem periodicReplaceExterior_agrees (h g : Square → ℤ) (D : Set Square)
    (σ : Cube → Bool) (hsupport : PlaneDiffSupport σ h = D)
    (heq : ∀ x ∈ nbhd1 D, h x = g x) :
    ∀ c, squareOfCube c ∈ nbhd1 D → σ c = periodicReplaceExterior g D σ c := by
  intro c hc
  by_cases hd : squareOfCube c ∈ D
  · simp [periodicReplaceExterior, hd]
  · rw [periodicReplaceExterior, if_neg hd]
    have hn : squareOfCube c ∉ PlaneDiffSupport σ h := by rwa [hsupport]
    rw [eq_sosSpin_of_not_mem_diffSupport hn]
    change decide (c.2.2 < h (squareOfCube c)) = decide (c.2.2 < g (squareOfCube c))
    rw [heq _ hc]

theorem periodicReplaceExterior_ends (g : Square → ℤ) (D : Set Square)
    (σ : Cube → Bool) (hσ : HasVerticalEnds σ) :
    HasVerticalEnds (periodicReplaceExterior g D σ) := by
  intro x
  rw [periodicReplaceExterior_column]
  split
  · exact hσ x
  · exact sosSpin_hasVerticalEnds g x

theorem periodicReplaceExterior_noBubble
    (h g : Square → ℤ) (D : Set Square)
    (σ : Cube → Bool) (hσ : PlaneNoBubble σ)
    (hsupport : PlaneDiffSupport σ h = D)
    (heq : ∀ x ∈ nbhd1 D, h x = g x) :
    PlaneNoBubble (periodicReplaceExterior g D σ) := by
  let τ := periodicReplaceExterior g D σ
  have hlocal := periodicReplaceExterior_agrees h g D σ hsupport heq
  have hout : ∀ c, squareOfCube c ∉ D → τ c = sosSpin g c := by
    intro c hc
    exact if_neg hc
  refine ⟨periodicReplaceExterior_ends g D σ hσ.1, ?_, ?_⟩
  · intro c hc
    by_cases hd : squareOfCube c ∈ D
    · have hsc : σ c = true := (hlocal c (periodicSupport_mem_nbhd1 D hd)).trans hc
      exact periodicPhasePath_firstExit_transport σ τ g D hlocal hout true c hd
        (hσ.2.1 c hsc)
    · exact ⟨c, .refl, sosTail true c hc hd⟩
  · intro c hc
    by_cases hd : squareOfCube c ∈ D
    · have hsc : σ c = false := (hlocal c (periodicSupport_mem_nbhd1 D hd)).trans hc
      exact periodicPhasePath_firstExit_transport σ τ g D hlocal hout false c hd
        (hσ.2.2 c hsc)
    · exact ⟨c, .refl, sosTail false c hc hd⟩
where
  sosTail (b : Bool) (c : Cube) (hc : periodicReplaceExterior g D σ c = b)
      (hd : squareOfCube c ∉ D) :
      footprintPhaseTail (periodicReplaceExterior g D σ) b c := by
    have hs : sosSpin g c = b := by simpa [periodicReplaceExterior, hd] using hc
    have ht : footprintPhaseTail (sosSpin g) b c := by
      cases b
      · exact sosSpin_vacantTail g hs
      · exact sosSpin_occupiedTail g hs
    cases b <;> simp only [footprintPhaseTail, Bool.false_eq_true, ite_false, ite_true] at ht ⊢
    · obtain ⟨x, R, hx, hy, hz, htail⟩ := ht
      refine ⟨x, R, hx, hy, hz, ?_⟩
      intro z hR
      have hxd : squareOfCube (x.1, x.2, z) ∉ D := by
        simpa [squareOfCube, hx, hy] using hd
      simpa [periodicReplaceExterior, hxd] using htail z hR
    · obtain ⟨x, L, hx, hy, hz, htail⟩ := ht
      refine ⟨x, L, hx, hy, hz, ?_⟩
      intro z hL
      have hxd : squareOfCube (x.1, x.2, z) ∉ D := by
        simpa [squareOfCube, hx, hy] using hd
      simpa [periodicReplaceExterior, hxd] using htail z hL


/-- Exact disagreement support is preserved after replacing the exterior.
The two heights need agree only on supported columns. -/
theorem periodicReplaceExterior_support (h g : Square → ℤ) (D : Set Square)
    (σ : Cube → Bool) (hsupport : PlaneDiffSupport σ h = D)
    (heq : ∀ x ∈ D, h x = g x) :
    PlaneDiffSupport (periodicReplaceExterior g D σ) g = D := by
  ext x
  change (column (periodicReplaceExterior g D σ) x ≠ column (sosSpin g) x) ↔ x ∈ D
  rw [periodicReplaceExterior_column]
  by_cases hx : x ∈ D
  · rw [if_pos hx]
    have hn : column σ x ≠ column (sosSpin h) x := by
      change x ∈ PlaneDiffSupport σ h
      rwa [hsupport]
    have hc : column (sosSpin h) x = column (sosSpin g) x := by
      funext z
      change decide (z < h x) = decide (z < g x)
      rw [heq x hx]
    rw [hc] at hn
    simp [hn, hx]
  · simp [hx]

/-- Quotient periodicity does not require a cut in the support. -/
theorem periodicReplaceExterior_periodic (Q : FiniteTransverseQuotient)
    (g : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q))
    (σ : Cube → Bool) (hσ : IsQuotientPeriodicConfig Q σ) :
    IsQuotientPeriodicConfig Q (periodicReplaceExterior g.1 (quotientSupportLift Q D) σ) := by
  intro p c
  have hclass : (QuotientAddGroup.mk (s := Q.periods)
      (squareOfCube (quotientTranslateCube Q p c))) =
        QuotientAddGroup.mk (s := Q.periods) (squareOfCube c) := by
    change QuotientAddGroup.mk (s := Q.periods) (squareOfCube c + p.1) = _
    rw [QuotientAddGroup.mk_add]
    simp
  have hmem : squareOfCube (quotientTranslateCube Q p c) ∈ quotientSupportLift Q D ↔
      squareOfCube c ∈ quotientSupportLift Q D := by
    simp only [quotientSupportLift, Set.mem_setOf_eq, hclass]
  dsimp only [periodicReplaceExterior]
  have hg : sosSpin g.val (quotientTranslateCube Q p c) = sosSpin g.val c :=
    quotientGraphSpin_periodic Q g p c
  exact if_congr hmem (hσ p c) hg

/-- Recover quotient support equality from equality of the complete lifted support. -/
theorem quotientFiberDefectSupport_eq_of_lift (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h)
    (D : Set (TransverseQuotientSites Q))
    (hsupport : PlaneDiffSupport σ.1 h.1 = quotientSupportLift Q D) :
    quotientFiberDefectSupport Q h σ = D := by
  ext v
  change quotientSiteRepresentative Q v ∈ PlaneDiffSupport σ.1 h.1 ↔ v ∈ D
  rw [hsupport]
  simp [quotientSupportLift, quotientSiteRepresentative_spec]

/-- The complete disagreement support is the inverse image of the quotient support. -/
theorem quotientFiberDefectSupport_lift_set (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h) :
    PlaneDiffSupport σ.val h.val =
      quotientSupportLift Q (quotientFiberDefectSupport Q h σ) := by
  simpa only [quotientFiberDefectSupportFinset, Set.Finite.coe_toFinset] using
    quotientFiberDefectSupport_lift Q h σ

/-- Exterior replacement maps actual quotient preimages with fixed support to actual
preimages for the new reference. The sole locality premise is proved from the
intrinsic pattern lift in the application to the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
def quotientFiberReplaceExterior (Q : FiniteTransverseQuotient)
    (h g : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q))
    (heq : ∀ x ∈ nbhd1 (quotientSupportLift Q D), h.1 x = g.1 x)
    (σ : {s : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h s = D}) :
    {s : QuotientOneStepFiber Q g // quotientFiberDefectSupport Q g s = D} := by
  have hs : PlaneDiffSupport σ.val.val h.1 = quotientSupportLift Q D := by
    exact (quotientFiberDefectSupport_lift_set Q h σ.val).trans
      (congrArg (quotientSupportLift Q) σ.property)
  let τ := periodicReplaceExterior g.1 (quotientSupportLift Q D) σ.val.val
  have hτ : IsQuotientPeriodicConfig Q τ ∧ PlaneNoBubble τ ∧
      ∀ x, charge (column τ x) = g.1 x := by
    refine ⟨periodicReplaceExterior_periodic Q g D σ.val.val σ.val.property.1,
      periodicReplaceExterior_noBubble h.1 g.1 _ σ.val.val σ.val.property.2.1 hs heq, ?_⟩
    intro x
    change charge (column (periodicReplaceExterior g.1 _ σ.val.val) x) = g.1 x
    rw [periodicReplaceExterior_column]
    split_ifs with hx
    · exact (σ.val.property.2.2 x).trans (heq x (periodicSupport_mem_nbhd1 _ hx))
    · change charge (fun z => decide (z < g.val x)) = g.val x
      exact charge_graphColumn (g.val x)
  exact ⟨⟨τ, hτ⟩, quotientFiberDefectSupport_eq_of_lift Q g ⟨τ, hτ⟩ D
    (periodicReplaceExterior_support h.1 g.1 _ σ.val.val hs
      (fun x hx => heq x (periodicSupport_mem_nbhd1 _ hx)))⟩

end
end TiltedIsing.Impl.RG
