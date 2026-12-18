-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityHmsosTransport

/-! # Isolating an embedded periodic defect in the covering plane

For the proof of Lemma 4.10 [`lem:periodic-locality`], an embedded candidate support is cut out of the
periodic configuration, retaining entire columns and replacing the exterior
by the reference. Injectivity is required on its one-step neighborhood;
this ensures that the cut crosses only unchanged reference columns.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A finite support chart with no identification in its one-step collar;
the proof of Lemma 4.10 [`lem:periodic-locality`]. This predicate concerns the square quotient. -/
def EmbeddedSupportChart (Q : FiniteTransverseQuotient) (S : Finset Square) : Prop :=
  Set.InjOn (QuotientAddGroup.mk (s := Q.periods)) (nbhd1 (S : Set Square))

/-- Within an embedded chart collar, membership in the full periodic support
is exactly membership in the chosen finite lift. -/
theorem EmbeddedSupportChart.mem_image_iff {Q : FiniteTransverseQuotient}
    {S : Finset Square} (hS : EmbeddedSupportChart Q S)
    {x : Square} (hx : x ∈ nbhd1 (S : Set Square)) :
    QuotientAddGroup.mk (s := Q.periods) x ∈
      (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square) ↔ x ∈ S := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hyx := hS (support_mem_nbhd1 S hy) hx he
    exact hyx ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- First exit preserves no-bubble when a finite collection of columns is
isolated through a collar where the original configuration is unchanged. -/
theorem planarIsolation_noBubble (h : Square → ℤ) (S : Finset Square)
    (σ : Cube → Bool) (hσ : PlaneNoBubble σ)
    (hcollar : ∀ c, squareOfCube c ∈ nbhd1 (S : Set Square) →
      squareOfCube c ∉ S → σ c = sosSpin h c) :
    PlaneNoBubble (replaceDefectExterior h S σ) := by
  let τ := replaceDefectExterior h S σ
  have heq : ∀ c, squareOfCube c ∈ nbhd1 (S : Set Square) → σ c = τ c := by
    intro c hc
    by_cases hd : squareOfCube c ∈ S
    · simp [τ, replaceDefectExterior, hd]
    · simpa [τ, replaceDefectExterior, hd] using hcollar c hc hd
  have hout : ∀ c, squareOfCube c ∉ S → τ c = sosSpin h c := by
    intro c hc
    exact if_neg hc
  have tail (b : Bool) (c : Cube) (hc : τ c = b) (hd : squareOfCube c ∉ S) :
      footprintPhaseTail τ b c := by
    have hs : sosSpin h c = b := (hout c hd).symm.trans hc
    have ht : footprintPhaseTail (sosSpin h) b c := by
      cases b
      · exact sosSpin_vacantTail h hs
      · exact sosSpin_occupiedTail h hs
    cases b <;> simp only [footprintPhaseTail, Bool.false_eq_true, ite_false, ite_true] at ht ⊢
    · obtain ⟨x, R, hx, hy, hz, htail⟩ := ht
      refine ⟨x, R, hx, hy, hz, ?_⟩
      intro z hR
      have hxd : squareOfCube (x.1, x.2, z) ∉ S := by
        simpa [squareOfCube, hx, hy] using hd
      rw [hout _ hxd]
      exact htail z hR
    · obtain ⟨x, L, hx, hy, hz, htail⟩ := ht
      refine ⟨x, L, hx, hy, hz, ?_⟩
      intro z hL
      have hxd : squareOfCube (x.1, x.2, z) ∉ S := by
        simpa [squareOfCube, hx, hy] using hd
      rw [hout _ hxd]
      exact htail z hL
  refine ⟨replaceDefectExterior_ends h S σ hσ.1, ?_, ?_⟩
  · intro c hc
    by_cases hd : squareOfCube c ∈ S
    · have hs : σ c = true := (heq c (support_mem_nbhd1 S hd)).trans hc
      exact footprintPhasePath_firstExit_transport σ τ h S heq hout true c hd
        (hσ.2.1 c hs)
    · exact ⟨c, .refl, tail true c hc hd⟩
  · intro c hc
    by_cases hd : squareOfCube c ∈ S
    · have hs : σ c = false := (heq c (support_mem_nbhd1 S hd)).trans hc
      exact footprintPhasePath_firstExit_transport σ τ h S heq hout false c hd
        (hσ.2.2 c hs)
    · exact ⟨c, .refl, tail false c hc hd⟩

/-- The support of a fixed quotient fiber state supplies unchanged collar
columns around every embedded finite lift of that support. -/
theorem quotientFiber_embedded_collar (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square)
    (hS : EmbeddedSupportChart Q S) (σ : QuotientOneStepFiber Q h)
    (hs : quotientFiberDefectSupport Q h σ =
      (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)) :
    ∀ c, squareOfCube c ∈ nbhd1 (S : Set Square) →
      squareOfCube c ∉ S → σ.val c = sosSpin h.val c := by
  intro c hc hd
  apply eq_sosSpin_of_not_mem_diffSupport
  rw [quotientFiberDefectSupport_lift_set, hs]
  change ¬ QuotientAddGroup.mk (s := Q.periods) (squareOfCube c) ∈
    (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)
  exact fun hm => hd ((hS.mem_image_iff hc).mp hm)

/-- Cutting an actual periodic fiber state to an embedded finite support
produces a genuine planar preimage, including edge-connectedness of the
whole disagreement surface; the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
theorem quotientFiber_planarIsolation_admissible (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square)
    (hS : EmbeddedSupportChart Q S) (σ : QuotientOneStepFiber Q h)
    (hs : quotientFiberDefectSupport Q h σ =
      (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)) :
    IsAdmissiblePreimage (replaceDefectExterior h.val S σ.val) h.val := by
  have hNB := planarIsolation_noBubble h.val S σ.val σ.property.2.1
    (quotientFiber_embedded_collar Q h S hS σ hs)
  have hpert := replaceDefectExterior_finite h.val S σ.val σ.property.2.1.1
  have hconn : DisagreementSurfaceConnected (replaceDefectExterior h.val S σ.val) := by
    intro b b' hb hb'
    exact planeNoBubble_samePlaquetteComponent h.val _ hpert hNB hb hb'
  refine ⟨(admissibleOneStep_iff_planeNoBubble _).mpr ⟨hNB, hconn⟩, ?_⟩
  intro x
  change charge (column (replaceDefectExterior h.val S σ.val) x) = h.val x
  rw [replaceDefectExterior_column]
  split_ifs
  · exact σ.property.2.2 x
  · exact charge_graphColumn (h.val x)

/-- Isolation retains the exact finite defect support, not merely an upper
bound on it. -/
theorem quotientFiber_planarIsolation_support (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square)
    (hS : EmbeddedSupportChart Q S) (σ : QuotientOneStepFiber Q h)
    (hs : quotientFiberDefectSupport Q h σ =
      (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)) :
    defectSupport (replaceDefectExterior h.val S σ.val) = (S : Set Square) := by
  rw [defectSupport_eq_planeDiffSupport _ _
    (quotientFiber_planarIsolation_admissible Q h S hS σ hs)]
  ext x
  change (column (replaceDefectExterior h.val S σ.val) x ≠ column (sosSpin h.val) x) ↔ x ∈ S
  rw [replaceDefectExterior_column]
  by_cases hx : x ∈ S
  · rw [if_pos hx]
    have hmem : x ∈ PlaneDiffSupport σ.val h.val := by
      rw [quotientFiberDefectSupport_lift_set, hs]
      exact ⟨x, hx, rfl⟩
    exact ⟨fun _ => hx, fun _ => hmem⟩
  · simp [hx]

/-- On its support collar isolation preserves entire columns. -/
theorem quotientFiber_planarIsolation_agrees (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square)
    (hS : EmbeddedSupportChart Q S) (σ : QuotientOneStepFiber Q h)
    (hs : quotientFiberDefectSupport Q h σ =
      (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)) :
    ∀ c, squareOfCube c ∈ nbhd1 (S : Set Square) →
      replaceDefectExterior h.val S σ.val c = σ.val c := by
  intro c hc
  by_cases hd : squareOfCube c ∈ S
  · simp [replaceDefectExterior, hd]
  · simpa [replaceDefectExterior, hd] using
      (quotientFiber_embedded_collar Q h S hS σ hs c hc hd).symm

private theorem collar_of_step (S : Finset Square) {x y : Square}
    (hx : x ∈ S) (hxy : y = x ∨ SqStarAdj y x) : y ∈ nbhd1 (S : Set Square) := by
  change sInf ((fun v => (sqStarDist y v : WithTop ℕ)) '' (S : Set Square)) ≤ 1
  apply (sInf_le (Set.mem_image_of_mem _ hx)).trans
  have hd : sqStarDist y x ≤ 1 := by
    rw [sqStarDist_eq_supDist]
    rcases hxy with rfl | hxy
    · simp
    · rw [hxy.2]
  exact_mod_cast hd

/-- The two transverse monotonicity tests survive the cut to the plane;
no boundedness or excess assumption is imposed on the fiber state. -/
theorem quotientFiber_planarIsolation_hmsos (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square)
    (hS : EmbeddedSupportChart Q S) (σ : QuotientOneStepFiber Q h)
    (hs : quotientFiberDefectSupport Q h σ =
      (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square))
    (hbase : HMSOSLocalMonotonicity (sosSpin h.val))
    (hmono : HMSOSLocalMonotonicity σ.val) :
    HMSOSLocalMonotonicity (replaceDefectExterior h.val S σ.val) := by
  have hl := quotientFiber_planarIsolation_agrees Q h S hS σ hs
  have hi (i : Fin 3) (hσi : AntitoneIn i σ.val)
      (hhi : AntitoneIn i (sosSpin h.val)) :
      AntitoneIn i (replaceDefectExterior h.val S σ.val) := by
    intro c
    have hp := squareOfCube_step c i
    have hp' : squareOfCube c = squareOfCube (stepCube c i) ∨
        SqStarAdj (squareOfCube c) (squareOfCube (stepCube c i)) := by
      rcases hp with hp | hp
      · exact Or.inl hp.symm
      · exact Or.inr (show sqStarGraph.Adj _ _ from hp).symm
    by_cases hc : squareOfCube c ∈ S
    · rw [hl c (support_mem_nbhd1 S hc), hl _ (collar_of_step S hc hp)]
      exact hσi c
    · by_cases hd : squareOfCube (stepCube c i) ∈ S
      · rw [hl c (collar_of_step S hd hp'), hl _ (support_mem_nbhd1 S hd)]
        exact hσi c
      · simpa [replaceDefectExterior, hc, hd] using hhi c
  exact ⟨hi 0 hmono.1 hbase.1, hi 1 hmono.2 hbase.2⟩

/-- A periodic state is uniquely recovered from its isolated finite lift.
Period offsets are retained in the recovery of every column. -/
theorem quotientFiber_planarIsolation_injective (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square) :
    Function.Injective (fun σ : {s : QuotientOneStepFiber Q h //
      quotientFiberDefectSupport Q h s =
        (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)} =>
      replaceDefectExterior h.val S σ.val.val) := by
  intro σ τ he
  apply Subtype.ext
  apply Subtype.ext
  funext c
  let x := squareOfCube c
  by_cases hx : QuotientAddGroup.mk (s := Q.periods) x ∈
      (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)
  · obtain ⟨y, hy, hyx⟩ := hx
    have hp : x - y ∈ Q.periods := QuotientAddGroup.eq_iff_sub_mem.mp hyx.symm
    let p : Q.periods := ⟨x-y, hp⟩
    let d : Cube := (y.1, y.2, c.2.2-Q.heightOffset p)
    have hd : quotientTranslateCube Q p d = c := by
      dsimp [quotientTranslateCube, p, d, x, squareOfCube]
      ext <;> simp
    have hdS : squareOfCube d ∈ S := hy
    have heD := congrFun he d
    simp only [replaceDefectExterior, if_pos hdS] at heD
    calc
      σ.val.val c = σ.val.val d := hd ▸ σ.val.property.1 p d
      _ = τ.val.val d := heD
      _ = τ.val.val c := (hd ▸ τ.val.property.1 p d).symm
  · have hout (s : {s : QuotientOneStepFiber Q h //
        quotientFiberDefectSupport Q h s =
          (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)}) :
        s.val.val c = sosSpin h.val c := by
      apply eq_sosSpin_of_not_mem_diffSupport
      rw [quotientFiberDefectSupport_lift_set, s.property]
      exact hx
    exact (hout σ).trans (hout τ).symm

end
end TiltedIsing.Impl.RG

