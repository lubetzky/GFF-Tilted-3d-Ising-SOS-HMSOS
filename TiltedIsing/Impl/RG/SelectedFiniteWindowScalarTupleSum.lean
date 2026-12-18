-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarModeTests
public import TiltedIsing.Impl.RG.SelectedScalarShapeTupleEquiv

/-! # Signed regrouping of the restored scalar tuples at one order -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The scalar logarithmic-order contribution of one restored tuple
with two opposite normalized transfer tests on its assigned vertices. -/
@[expose] noncomputable def finiteWindowScalarModeShapeRead
    (w : Window) (g : ℝ) (j : ℕ) [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (d : SelectedP180ScalarShape) (U : SelectedPlaneWords) (col : Fin 2 → Fin 3) (q : ℤ × ℤ) : ℂ :=
  let c := packet7InitialRadius w.D
  let s := c/2
  let T := s*w.L
  let p := packet7C3WardPeriodicMode w.L q
  let F (l : Fin 2) (x : ℝ × ℝ) :=
    (w.L : ℂ)⁻¹ * Complex.exp (Complex.I * (dot (if l = 0 then p else -p) (s⁻¹ • x) : ℂ))
  let G (i : Fin (d.r+1)) (y : Pos (d.fields i) (d.sources i)) :=
    ∏ k : Fin (d.sources i), F (d.sourceSlots.symm ⟨i,k⟩) (y (.inr k))
  let V := selectedPlaneVertexInput d U col
  let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
  let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
  let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
  let W i (y : Pos (d.fields i) (d.sources i)) :=
    ExteriorAlgebra.ιMulti ℂ (d.fields i) (fun l =>
      nativeOrdinaryOccurrenceJet c w.L T a (d.legs i l).1
        ((selectedPlaneDirections (d.legs i l)).map E) (y (.inl l)))
  let Q i := ∑ u : Finset (Fin (4*irDim c w.L)),
    (∫ᵛ y, G i y * (basis _).coord u (W i y) ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_restoreCoefficient T (V i)]) • basis _ u
  selectedPlaneOccurrenceFactor d * scalarPart (phiEmbed
    (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun i => splitAlg (substitute (Q i)))))

/-- The signed scalar sum over restored tuples of fixed arity gives the
sum over their selected placed occurrences at the same arity and transfer.
Absolute summability of the individual tested histories justifies
expanding each finite history fibre inside the outer sum. -/
theorem packet8_finiteWindowScalarMode_hasSum_of_restoredTuples
    (w : Window) (g : ℝ) (j r : ℕ) [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (U : SelectedPlaneWords) (q : ℤ × ℤ) (v : ℂ) :
    let s := packet7InitialRadius w.D / 2
    let a := packet7C3WardPeriodicMode w.L q
    let test (o : SelectedP180ScalarOccurrence) :=
      (s : ℂ)^2 * ∫ᵛ x, Complex.exp (Complex.I * (dot a (s⁻¹ • (x (.inr 0) - x (.inr 1))) : ℂ))
        ∂[ContinuousLinearMap.mul ℝ ℂ; selectedP180FiniteWindowOccurrenceTerm w g j U o]
    let I := {o : SelectedP180ScalarOccurrence // o.2.1.r = r}
    (∀ (d : SelectedP180ScalarShape) (col : Fin 2 → Fin 3) i,
      IsFiniteMeasure (selectedPlaneVertexInput d U col i).variation) →
    Summable (fun o : I => ‖test o.val‖) →
    HasSum (fun t : (Fin 2 → Fin 3) × SelectedP180ScalarTuple r =>
      finiteWindowScalarModeShapeRead w g j ((selectedP180ScalarTupleEquiv r) t.2).val U t.1 q) v →
    HasSum (fun o : I => test o.val) v := by
  classical
  intro s a test I hV hAbs hTuple
  let J := (Fin 2 → Fin 3) × {d : SelectedP180ScalarShape // d.r = r}
  let E := (Equiv.refl (Fin 2 → Fin 3)).prodCongr (selectedP180ScalarTupleEquiv r)
  let H (p : J) := SelectedP180WickOccurrence p.2.val
  let e : (Σ p, H p) ≃ I :=
    { toFun := fun ⟨⟨col,d⟩,h⟩ => ⟨⟨col,d.val,h⟩,d.property⟩
      invFun := fun ⟨⟨col,d,h⟩,hd⟩ => ⟨(col,⟨d,hd⟩),h⟩
      left_inv := by rintro ⟨⟨col,⟨d,hd⟩⟩,h⟩; rfl
      right_inv := by rintro ⟨⟨col,d,h⟩,hd⟩; rfl }
  have hOuter : HasSum (fun p : J => finiteWindowScalarModeShapeRead w g j p.2.val U p.1 q) v :=
    E.hasSum_iff.mp hTuple
  have hInner (p : J) : HasSum (fun h : H p => test (e ⟨p,h⟩).val)
      (finiteWindowScalarModeShapeRead w g j p.2.val U p.1 q) := by
    have hh := packet8_finiteWindowScalarModeShape_read_eq_placed w g j p.2.val U p.1 q
      (hV p.2.val p.1)
    have hread : finiteWindowScalarModeShapeRead w g j p.2.val U p.1 q =
        ∑ h : H p, test (e ⟨p,h⟩).val := hh
    rw [hread]
    exact hasSum_fintype _
  have hs : Summable (fun p => test (e p).val) := e.summable_iff.mpr hAbs.of_norm
  exact e.hasSum_iff.mp (hOuter.sigma_of_hasSum hInner hs)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
