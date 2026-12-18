-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalTranslationGeometry
public import TiltedIsing.Impl.Tetris.QuotientActivity

/-! # Spatial translations of the actual quotient fiber

§4.1.1 [`sec:canonical-extension`]. This transports configurations, prescribed charges and
all physical period identifications. It is the fiber-level input to
translation covariance of the nonsmall canonical branch.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section

/-- A spatially translated height with the same prescribed monodromy. -/
def quotientLatticeShiftHeight {Q : FiniteTransverseQuotient}
    (h : QuotientPeriodicHeight Q) (v : Cube) : QuotientPeriodicHeight Q := by
  refine ⟨latticeShiftHeight v h.1,?_⟩
  intro x p
  have he : x + (p.1 : Square) + (v.1,v.2.1) =
      (x + (v.1,v.2.1)) + (p.1 : Square) := by abel
  change h.1 (x + (p.1 : Square) + (v.1,v.2.1)) - v.2.2 =
    (h.1 (x + (v.1,v.2.1)) - v.2.2) + Q.heightOffset p
  rw [he,h.2]
  ring

@[simp] theorem quotientLatticeShiftHeight_inverse {Q : FiniteTransverseQuotient}
    (h : QuotientPeriodicHeight Q) (v : Cube) :
    quotientLatticeShiftHeight (quotientLatticeShiftHeight h v) (-v) = h := by
  apply Subtype.ext
  exact latticeShiftHeight_inverse v h.1

/-- Every actual quotient fiber state translates with its reference,
preserving no-bubble paths and the prescribed column charges. -/
def quotientLatticeShiftFiberState {Q : FiniteTransverseQuotient}
    (h : QuotientPeriodicHeight Q) (v : Cube) (s : QuotientOneStepFiber Q h) :
    QuotientOneStepFiber Q (quotientLatticeShiftHeight h v) := by
  refine ⟨latticeShiftSpin v s.1,?_,latticeShiftSpin_noBubble v s.1 s.2.2.1,?_⟩
  · intro p c
    have he : quotientTranslateCube Q p c + v = quotientTranslateCube Q p (c+v) := by
      ext <;> simp [quotientTranslateCube] <;> ring
    change s.1 (quotientTranslateCube Q p c + v) = s.1 (c+v)
    rw [he]
    exact s.2.1 p (c+v)
  · intro x
    change charge (column (latticeShiftSpin v s.1) x) =
      h.1 (x + (v.1,v.2.1)) - v.2.2
    rw [latticeShiftSpin_column]
    have he : (fun z => column s.1 (x + (v.1,v.2.1)) (z + v.2.2)) =
        (fun z => column s.1 (x + (v.1,v.2.1)) (z - (-v.2.2))) := by
      funext z
      congr 1
      omega
    rw [he,charge_shift _ (s.2.2.1.1 _) (-v.2.2),s.2.2.2]
    ring

/-- Spatial translation is an equivalence of complete quotient fibers,
with an actual inverse on spin configurations. -/
def quotientLatticeShiftFiberEquiv {Q : FiniteTransverseQuotient}
    (h : QuotientPeriodicHeight Q) (v : Cube) :
    QuotientOneStepFiber Q h ≃ QuotientOneStepFiber Q (quotientLatticeShiftHeight h v) where
  toFun := quotientLatticeShiftFiberState h v
  invFun s := ⟨latticeShiftSpin (-v) s.1,
    (quotientLatticeShiftFiberState (quotientLatticeShiftHeight h v) (-v) s).2.1,
    latticeShiftSpin_noBubble (-v) s.1 s.2.2.1,by
      intro x
      have hh := (quotientLatticeShiftFiberState (quotientLatticeShiftHeight h v) (-v) s).2.2.2 x
      change charge (column (latticeShiftSpin (-v) s.1) x) =
        (quotientLatticeShiftHeight (quotientLatticeShiftHeight h v) (-v)).1 x at hh
      rw [quotientLatticeShiftHeight_inverse] at hh
      exact hh⟩
  left_inv s := by
    apply Subtype.ext
    exact latticeShiftSpin_inverse v s.1
  right_inv s := by
    apply Subtype.ext
    change latticeShiftSpin v (latticeShiftSpin (-v) s.1) = s.1
    simpa only [neg_neg] using latticeShiftSpin_inverse (-v) s.1

/-- The complete disagreement set is pulled back by the transverse
translation, without choosing a fundamental-domain representative. -/
theorem quotientLatticeShift_planeDiffSupport {Q : FiniteTransverseQuotient}
    (h : QuotientPeriodicHeight Q) (v : Cube) (σ : Cube → Bool) :
    PlaneDiffSupport (latticeShiftSpin v σ) (quotientLatticeShiftHeight h v).1 =
      {x | x + (v.1,v.2.1) ∈ PlaneDiffSupport σ h.1} := by
  have hsos : sosSpin (quotientLatticeShiftHeight h v).1 = latticeShiftSpin v (sosSpin h.1) := by
    funext c
    change decide (c.2.2 < h.1 ((c.1,c.2.1)+(v.1,v.2.1))-v.2.2) =
      decide (c.2.2+v.2.2 < h.1 (c.1+v.1,c.2.1+v.2.1))
    apply Bool.decide_congr
    simp only [Prod.mk_add_mk]
    omega
  ext x
  simp only [PlaneDiffSupport,Set.mem_setOf_eq]
  rw [hsos,latticeShiftSpin_column,latticeShiftSpin_column]
  have he {f g : ℤ → Bool} :
      (fun z => f (z+v.2.2)) = (fun z => g (z+v.2.2)) ↔ f = g := by
    constructor
    · intro hh
      funext z
      simpa using congrFun hh (z-v.2.2)
    · intro hh
      exact congrArg (fun f : ℤ → Bool => fun z => f (z+v.2.2)) hh
  exact not_congr he

/-- Exact quotient supports translate by the same transverse displacement.
The formula is expressed using quotient classes, so includes wrapping
supports and every possible choice of representative. -/
theorem quotientLatticeShiftFiberState_support {Q : FiniteTransverseQuotient}
    (h : QuotientPeriodicHeight Q) (v : Cube) (s : QuotientOneStepFiber Q h)
    (q : TransverseQuotientSites Q) :
    q ∈ quotientFiberDefectSupport Q (quotientLatticeShiftHeight h v)
        (quotientLatticeShiftFiberState h v s) ↔
      q + QuotientAddGroup.mk (v.1,v.2.1) ∈ quotientFiberDefectSupport Q h s := by
  change quotientSiteRepresentative Q q ∈
    PlaneDiffSupport (latticeShiftSpin v s.1) (quotientLatticeShiftHeight h v).1 ↔ _
  rw [quotientLatticeShift_planeDiffSupport]
  have he := quotientFiberDefectSupport_lift Q h s
  change quotientSiteRepresentative Q q + (v.1,v.2.1) ∈ PlaneDiffSupport s.1 h.1 ↔ _
  rw [he]
  change QuotientAddGroup.mk (quotientSiteRepresentative Q q + (v.1,v.2.1)) ∈
    quotientFiberDefectSupportFinset Q h s ↔ _
  rw [QuotientAddGroup.mk_add,quotientSiteRepresentative_spec]
  simp only [quotientFiberDefectSupportFinset,Set.Finite.mem_toFinset]

end
end TiltedIsing.Impl.RG
