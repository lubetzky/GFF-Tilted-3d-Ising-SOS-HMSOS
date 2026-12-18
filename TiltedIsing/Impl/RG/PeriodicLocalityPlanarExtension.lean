-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarIsolation

/-! # Periodic extension of a finite planar support chart

See the proof of Lemma 4.10 [`lem:periodic-locality`]: the inverse to cutting an embedded quotient candidate is
periodization with the prescribed height offsets. Relative column heights
make this construction independent of the chosen representative.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Choose a supported representative only for a class in the projected
support; the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
def supportChartRepresentative (Q : FiniteTransverseQuotient) (S : Finset Square)
    (v : (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)) : Square :=
  Classical.choose v.property

theorem supportChartRepresentative_spec (Q : FiniteTransverseQuotient) (S : Finset Square)
    (v : (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)) :
    supportChartRepresentative Q S v ∈ S ∧
      QuotientAddGroup.mk (s := Q.periods) (supportChartRepresentative Q S v) = v.val :=
  Classical.choose_spec v.property

/-- Repeat the finite supported columns with exactly the prescribed physical
period offsets. All other columns remain the reference graph. The formula
is defined on every cube, including supports meeting a period seam. -/
def planarPeriodicExtension (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (S : Finset Square) (σ : Cube → Bool) (c : Cube) : Bool :=
  if hx : QuotientAddGroup.mk (s := Q.periods) (squareOfCube c) ∈
      (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square) then
    let y := supportChartRepresentative Q S ⟨_, hx⟩
    column σ y (c.2.2 + h.val y - h.val (squareOfCube c))
  else sosSpin h.val c

/-- Relative-height extension has the prescribed monodromy without any
choice of a fundamental domain. -/
theorem planarPeriodicExtension_periodic (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square) (σ : Cube → Bool) :
    IsQuotientPeriodicConfig Q (planarPeriodicExtension Q h S σ) := by
  intro p c
  have hx : squareOfCube (quotientTranslateCube Q p c) = squareOfCube c + p.val := rfl
  have hclass : QuotientAddGroup.mk (s := Q.periods)
      (squareOfCube (quotientTranslateCube Q p c)) =
        QuotientAddGroup.mk (s := Q.periods) (squareOfCube c) := by
    rw [hx, QuotientAddGroup.mk_add]
    simp
  unfold planarPeriodicExtension
  split_ifs with ha hb hb
  · have hr : supportChartRepresentative Q S ⟨_, ha⟩ =
        supportChartRepresentative Q S ⟨_, hb⟩ := by
      congr 1
      exact Subtype.ext hclass
    dsimp only
    rw [hr, hx, h.property]
    congr 1
    change c.2.2 + Q.heightOffset p + _ - _ = _
    omega
  · exact False.elim (hb (hclass ▸ ha))
  · exact False.elim (ha (hclass.symm ▸ hb))
  · exact quotientGraphSpin_periodic Q h p c

/-- In an embedded chart collar the periodized modification is literally
the original planar modification, including the unchanged collar columns. -/
theorem planarPeriodicExtension_agrees (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square)
    (hS : EmbeddedSupportChart Q S) (σ : Cube → Bool)
    (hs : PlaneDiffSupport σ h.val = (S : Set Square)) :
    ∀ c, squareOfCube c ∈ nbhd1 (S : Set Square) →
      planarPeriodicExtension Q h S σ c = σ c := by
  intro c hc
  unfold planarPeriodicExtension
  split_ifs with hx
  · let v : (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square) := ⟨_, hx⟩
    have hv := supportChartRepresentative_spec Q S v
    have he : supportChartRepresentative Q S v = squareOfCube c :=
      hS (support_mem_nbhd1 S hv.1) hc hv.2
    change column σ (supportChartRepresentative Q S v)
      (c.2.2 + h.val (supportChartRepresentative Q S v) - h.val (squareOfCube c)) = σ c
    rw [he]
    simpa [column, fiber, squareOfCube, setCubeCoord]
  · have hn : squareOfCube c ∉ PlaneDiffSupport σ h.val := by
      rw [hs]
      exact fun hm => hx ⟨squareOfCube c, hm, rfl⟩
    exact (eq_sosSpin_of_not_mem_diffSupport hn).symm

/-- Extending a cut periodic state recovers the original state on every
covering cube, not just on the finite chart. -/
theorem planarPeriodicExtension_isolation (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square)
    (σ : QuotientOneStepFiber Q h)
    (hs : quotientFiberDefectSupport Q h σ =
      (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)) :
    planarPeriodicExtension Q h S (replaceDefectExterior h.val S σ.val) = σ.val := by
  funext c
  unfold planarPeriodicExtension
  split_ifs with hx
  · let v : (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square) := ⟨_, hx⟩
    let y := supportChartRepresentative Q S v
    have hy := supportChartRepresentative_spec Q S v
    have hp : squareOfCube c - y ∈ Q.periods :=
      QuotientAddGroup.eq_iff_sub_mem.mp hy.2.symm
    let p : Q.periods := ⟨squareOfCube c-y, hp⟩
    have he : y + p.val = squareOfCube c := by dsimp [p]; abel
    have hh := h.property y p
    rw [he] at hh
    have hcol : column (replaceDefectExterior h.val S σ.val) y = column σ.val y := by
      rw [replaceDefectExterior_column, if_pos hy.1]
    change column (replaceDefectExterior h.val S σ.val) y
      (c.2.2 + h.val y - h.val (squareOfCube c)) = σ.val c
    rw [hcol, hh]
    have hd := σ.property.1 p (y.1, y.2, c.2.2-Q.heightOffset p)
    have hec : quotientTranslateCube Q p (y.1, y.2, c.2.2-Q.heightOffset p) = c := by
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      dsimp [quotientTranslateCube, squareOfCube] at *
      ext <;> simp_all
    rw [hec] at hd
    have hz : c.2.2 + h.val y - (h.val y + Q.heightOffset p) =
        c.2.2-Q.heightOffset p := by omega
    rw [hz]
    exact hd.symm
  · apply Eq.symm
    apply eq_sosSpin_of_not_mem_diffSupport
    rw [quotientFiberDefectSupport_lift_set, hs]
    exact hx

/-- Conversely, cutting the extension of a planar modification returns
that modification on the entire plane. -/
theorem planarIsolation_extension (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square)
    (hS : EmbeddedSupportChart Q S) (σ : Cube → Bool)
    (hs : PlaneDiffSupport σ h.val = (S : Set Square)) :
    replaceDefectExterior h.val S (planarPeriodicExtension Q h S σ) = σ := by
  funext c
  by_cases hc : squareOfCube c ∈ S
  · rw [replaceDefectExterior, if_pos hc]
    exact planarPeriodicExtension_agrees Q h S hS σ hs c (support_mem_nbhd1 S hc)
  · rw [replaceDefectExterior, if_neg hc]
    apply Eq.symm
    apply eq_sosSpin_of_not_mem_diffSupport
    rwa [hs]

end
end TiltedIsing.Impl.RG

