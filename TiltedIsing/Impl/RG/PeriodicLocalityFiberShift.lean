-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityFiberEquiv
public import TiltedIsing.Impl.Lozenge.GeometryActivityShiftEquivalence
public import TiltedIsing.Impl.Tetris.QuotientPeriodicCounts

/-! # The diagonal ambiguity on actual quotient fiber states

See the proof of Lemma 4.10 [`lem:periodic-locality`]. Pulling back by a common diagonal translation permutes
quotient columns and shifts every vertical charge by the same integer.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Pull back a periodic reference height by a common diagonal shift;
the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
def quotientDiagonalShiftHeight (Q : FiniteTransverseQuotient) (k : ℤ)
    (h : QuotientPeriodicHeight Q) : QuotientPeriodicHeight Q :=
  ⟨diagonalShiftHeight k h.val, by
    intro x p
    change h.val (x + p.val + (k, k)) - k =
      (h.val (x + (k, k)) - k) + Q.heightOffset p
    have he : x + p.val + (k, k) = (x + (k, k)) + p.val := by abel
    rw [he, h.property]
    omega⟩

/-- The induced pullback on quotient supports; the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
def quotientDiagonalShiftSupport (Q : FiniteTransverseQuotient) (k : ℤ)
    (D : Set (TransverseQuotientSites Q)) : Set (TransverseQuotientSites Q) :=
  {v | v + QuotientAddGroup.mk (k, k) ∈ D}

theorem diagonalShiftSpin_quotientPeriodic (Q : FiniteTransverseQuotient) (k : ℤ)
    (σ : Cube → Bool) (hσ : IsQuotientPeriodicConfig Q σ) :
    IsQuotientPeriodicConfig Q (diagonalShiftSpin k σ) := by
  intro p c
  change σ (quotientTranslateCube Q p c + (k, k, k)) = σ (c + (k, k, k))
  have he : quotientTranslateCube Q p c + (k, k, k) =
      quotientTranslateCube Q p (c + (k, k, k)) := by
    ext <;> simp [quotientTranslateCube, Prod.add_def] <;> ring
  rw [he]
  exact hσ p _

/-- Translation acts on actual quotient one-step fiber configurations. -/
def quotientFiberDiagonalShift (Q : FiniteTransverseQuotient) (k : ℤ)
    (h : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h) :
    QuotientOneStepFiber Q (quotientDiagonalShiftHeight Q k h) := by
  refine ⟨diagonalShiftSpin k σ.val,
    diagonalShiftSpin_quotientPeriodic Q k σ.val σ.property.1,
    diagonalShiftSpin_noBubble k σ.val σ.property.2.1, ?_⟩
  intro x
  have hq := charge_shift (column σ.val (x + (k, k)))
    (σ.property.2.1.1 (x + (k, k))) (-k)
  rw [diagonalShiftSpin_column]
  change charge (fun z => column σ.val (x + (k, k)) (z + k)) =
    h.val (x + (k, k)) - k
  simpa only [sub_neg_eq_add, neg_neg, σ.property.2.2, sub_eq_add_neg] using hq

theorem diagonalShiftSpin_diffSupport (k : ℤ) (σ : Cube → Bool) (h : Square → ℤ)
    (x : Square) :
    x ∈ PlaneDiffSupport (diagonalShiftSpin k σ) (diagonalShiftHeight k h) ↔
      x + (k, k) ∈ PlaneDiffSupport σ h := by
  change (column (diagonalShiftSpin k σ) x ≠
    column (sosSpin (diagonalShiftHeight k h)) x) ↔ _
  rw [← diagonalShiftSpin_sosSpin]
  change (column (diagonalShiftSpin k σ) x ≠ column (diagonalShiftSpin k (sosSpin h)) x) ↔ _
  rw [diagonalShiftSpin_column, diagonalShiftSpin_column]
  apply not_congr
  constructor
  · intro he
    funext z
    have hz := congrFun he (z - k)
    simpa using hz
  · intro he
    exact congrArg (fun f : ℤ → Bool => fun z => f (z + k)) he

theorem quotientFiberDiagonalShift_support (Q : FiniteTransverseQuotient) (k : ℤ)
    (h : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h) :
    quotientFiberDefectSupport Q (quotientDiagonalShiftHeight Q k h)
        (quotientFiberDiagonalShift Q k h σ) =
      quotientDiagonalShiftSupport Q k (quotientFiberDefectSupport Q h σ) := by
  apply quotientFiberDefectSupport_eq_of_lift
  ext x
  change x ∈ PlaneDiffSupport (diagonalShiftSpin k σ.val) (diagonalShiftHeight k h.val) ↔ _
  rw [diagonalShiftSpin_diffSupport, quotientFiberDefectSupport_lift_set]
  simp only [quotientSupportLift, quotientDiagonalShiftSupport, Set.mem_setOf_eq,
    QuotientAddGroup.mk_add]


/-- The diagonal shift is bijective on actual fiber configurations. -/
def quotientFiberDiagonalShiftEquiv (Q : FiniteTransverseQuotient) (k : ℤ)
    (h : QuotientPeriodicHeight Q) :
    QuotientOneStepFiber Q h ≃ QuotientOneStepFiber Q (quotientDiagonalShiftHeight Q k h) where
  toFun := quotientFiberDiagonalShift Q k h
  invFun τ := ⟨diagonalShiftSpin (-k) τ.val,
    diagonalShiftSpin_quotientPeriodic Q (-k) τ.val τ.property.1,
    diagonalShiftSpin_noBubble (-k) τ.val τ.property.2.1, by
      intro x
      have hq := charge_shift (column τ.val (x + (-k, -k)))
        (τ.property.2.1.1 (x + (-k, -k))) k
      rw [diagonalShiftSpin_column]
      change charge (fun z => column τ.val (x + (-k, -k)) (z + -k)) = h.val x
      have hc := τ.property.2.2 (x + (-k, -k))
      change charge (column τ.val (x + (-k, -k))) =
        h.val (x + (-k, -k) + (k, k)) - k at hc
      have he : x + (-k, -k) + (k, k) = x := by ext <;> simp
      rw [he] at hc
      have hq' := hq.trans (show charge (column τ.val (x + (-k, -k))) + k =
          h.val x by rw [hc]; omega)
      simpa only [sub_eq_add_neg] using hq'⟩
  left_inv σ := Subtype.ext (diagonalShiftSpin_inverse k σ.val)
  right_inv τ := by
    apply Subtype.ext
    change diagonalShiftSpin k (diagonalShiftSpin (-k) τ.val) = τ.val
    simpa only [neg_neg] using diagonalShiftSpin_inverse (-k) τ.val

/-- Equality of quotient classes permits a common period shift of either
column lift in the dot count. -/
theorem quotientConfig_dots_eq_of_class (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (hσ : IsQuotientPeriodicConfig Q σ) (x y : Square)
    (hxy : QuotientAddGroup.mk (s := Q.periods) x = QuotientAddGroup.mk y) :
    dots σ x = dots σ y := by
  have hp : x - y ∈ Q.periods := QuotientAddGroup.eq_iff_sub_mem.mp hxy
  let p : Q.periods := ⟨x - y, hp⟩
  have he : y + p.val = x := by dsimp [p]; abel
  simpa only [he] using quotientConfig_dots_period Q σ hσ p y

/-- The directed edge label remains fixed when its base lift changes by a period. -/
theorem quotientConfig_arrMin_eq_of_class (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (hσ : IsQuotientPeriodicConfig Q σ) (x y d : Square)
    (hxy : QuotientAddGroup.mk (s := Q.periods) x = QuotientAddGroup.mk y) :
    arrMin σ (x, x + d) = arrMin σ (y, y + d) := by
  have hp : x - y ∈ Q.periods := QuotientAddGroup.eq_iff_sub_mem.mp hxy
  let p : Q.periods := ⟨x - y, hp⟩
  have he : y + p.val = x := by dsimp [p]; abel
  have hed : (y + d) + p.val = x + d := by rw [add_right_comm, he]
  have h1 := quotientConfig_arrows_period Q σ hσ p y (y + d)
  have h2 := quotientConfig_arrows_period Q σ hσ p (y + d) y
  rw [he, hed] at h1 h2
  simp only [arrMin, h1, h2]

end
end TiltedIsing.Impl.RG
