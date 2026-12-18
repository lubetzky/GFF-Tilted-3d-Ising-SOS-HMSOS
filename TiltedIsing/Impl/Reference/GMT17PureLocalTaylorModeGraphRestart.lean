-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRecursiveModeGraphs
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeWordCarry
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRestart

/-! # Signed graph expansion of the normalized mode restart

The bare endpoint and the local subtractions are graph leaves. The
recursion joins the incoming shapes using the signed shell expansion,
drops the vacuum terms, and attaches the degree-dependent field
normalization. See GMT20 Appendix B (arXiv:1904.07526).
-/

public section

open Classical

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.Grassmann

/-- A disjoint union of signed mode expansions. -/
@[expose] noncomputable def OrderedModeExpansion.sum {D : ℝ → ℕ} {I : Type}
    [Fintype I] (F : I → OrderedModeExpansion D) : OrderedModeExpansion D where
  Shape := Σ i : I, (F i).Shape
  finiteShape := inferInstance
  valence a := (F a.1).valence a.2
  even_valence a := (F a.1).even_valence a.2
  colour a := (F a.1).colour a.2
  Assignment L a := (F a.1).Assignment L a.2
  finiteAssignment _ _ := inferInstance
  label L a := (F a.1).label L a.2
  label_colour L a := (F a.1).label_colour L a.2
  weight L a := (F a.1).weight L a.2

/-- Evaluation commutes with the disjoint union. -/
theorem OrderedModeExpansion.eval_sum {D : ℝ → ℕ} {I : Type}
    [Fintype I] (F : I → OrderedModeExpansion D) (L : ℝ) :
    (OrderedModeExpansion.sum F).eval L = ∑ i, (F i).eval L := by
  let term (a : Σ i : I, (F i).Shape) : Algebra (D L) :=
    (∑ m : (F a.1).Assignment L a.2, (F a.1).weight L a.2 m •
      ExteriorAlgebra.ιMulti ℂ ((F a.1).valence a.2) (fun j => Pi.single ((F a.1).label L a.2 m j) 1))
  exact Fintype.sum_sigma term

/-- Multiply the weight of each shape by a scalar depending on its valence. -/
@[expose] noncomputable def OrderedModeExpansion.reweight {D : ℝ → ℕ}
    (F : OrderedModeExpansion D) (c : ℝ → ℕ → ℂ) : OrderedModeExpansion D :=
  { F with weight := fun L a m => c L (F.valence a) * F.weight L a m }

/-- The zero word family. -/
@[expose] noncomputable def OrderedModeExpansion.zero (D : ℝ → ℕ) : OrderedModeExpansion D where
  Shape := Empty
  finiteShape := inferInstance
  valence _ := 0
  even_valence _ := ⟨0,rfl⟩
  colour _ _ := false
  Assignment _ _ := Empty
  finiteAssignment _ _ := inferInstance
  label _ _ m := m.elim
  label_colour _ _ m := m.elim
  weight _ _ m := m.elim

/-- The zero family evaluates to the zero polynomial. -/
@[simp] theorem OrderedModeExpansion.eval_zero (D : ℝ → ℕ) (L : ℝ) :
    (OrderedModeExpansion.zero D).eval L = 0 := by
  unfold OrderedModeExpansion.eval
  exact Finset.sum_eq_zero (fun a _ => (show Empty from a).elim)

end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

@[expose] def modeLabel {d : ℕ} (black : Bool) (i : Fin d) : Fin (2*d) :=
  if black then i.castLE (by omega) else ⟨d + i.val, by omega⟩

theorem genBlack_modeLabel {d : ℕ} (black : Bool) (i : Fin d) :
    genBlack (modeLabel black i) = black := by
  cases black <;> simp only [modeLabel, Bool.false_eq_true, ite_false, ite_true, genBlack,
    Fin.val_mk, Fin.val_castLE, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

/-- The quartic vertex has one shape with four independent tentative
mode labels. Its weight enforces the vertex conservation equation. -/
@[expose] noncomputable def quarticModeExpansion (c0 : ℝ) (c : ℝ → ℂ) :
    OrderedModeExpansion (irDim c0) where
  Shape := Unit
  finiteShape := inferInstance
  valence _ := 4
  even_valence _ := ⟨2, rfl⟩
  colour _ := ![false,true,false,true]
  Assignment L _ := irModes c0 L × irModes c0 L × irModes c0 L × irModes c0 L
  finiteAssignment _ _ := inferInstance
  label L _ m j := modeLabel (![false,true,false,true] j)
    (irEquiv c0 L (![m.1,m.2.1,m.2.2.1,m.2.2.2] j, ![1,1,-1,-1] j))
  label_colour _ _ _ _ := genBlack_modeLabel _ _
  weight L _ m := if m.2.2.2.val = m.1.val - m.2.1.val + m.2.2.1.val then
    c L * ((L : ℂ)^6)⁻¹ else 0

/-- The quadratic leaf carries the earlier prescribed value and gradient. -/
@[expose] noncomputable def quadraticModeExpansion (c0 : ℝ) (c : ℝ → ℂ)
    (r : ℝ → LocalValues) : OrderedModeExpansion (irDim c0) where
  Shape := ℤˣ
  finiteShape := inferInstance
  valence _ := 2
  even_valence _ := ⟨1, rfl⟩
  colour _ := ![false,true]
  Assignment L _ := irModes c0 L
  finiteAssignment _ _ := inferInstance
  label L w m j := modeLabel (![false,true] j) (irEquiv c0 L (m,w))
  label_colour _ _ _ _ := genBlack_modeLabel _ _
  weight L w m := c L * ((L : ℂ)^2)⁻¹ *
    ((r L).nu w + ((adaptedMode L m.val).1 : ℂ) * ((r L).grad w).1 +
      ((adaptedMode L m.val).2 : ℂ) * ((r L).grad w).2)

/-- The quartic leaf evaluates with the source's factor `L⁻⁶`. -/
theorem eval_quarticModeExpansion (c0 : ℝ) (c : ℝ → ℂ) (L : ℝ) :
    (quarticModeExpansion c0 c).eval L =
      c L • ExteriorAlgebra.map (splitModeGen (irDim c0 L)) (localQuartic c0 L) := by
  rw [map_splitModeGen_localQuartic_eq_orderedModes, smul_smul]
  let M := ↥(irModes c0 L)
  let F (m : M × M × M × M) : Algebra (irDim c0 L) :=
    (quarticModeExpansion c0 c).weight L () m •
      ExteriorAlgebra.ιMulti ℂ 4 (fun j => Pi.single ((quarticModeExpansion c0 c).label L () m j) 1)
  change (∑ _ : Unit, ∑ m, F m) = _
  rw [Fintype.sum_unique]
  simp only [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d _ => ?_
  dsimp only [F, quarticModeExpansion]
  split_ifs
  · rfl
  · rw [zero_smul, smul_zero]

/-- The quadratic leaf evaluates with the source's factor `L⁻²`. -/
theorem eval_quadraticModeExpansion (c0 : ℝ) (c : ℝ → ℂ) (r : ℝ → LocalValues) (L : ℝ) :
    (quadraticModeExpansion c0 c r).eval L =
      c L • ExteriorAlgebra.map (splitModeGen (irDim c0 L))
        (localQuadratic c0 L (r L).nu (r L).grad) := by
  rw [map_splitModeGen_localQuadratic_eq_orderedModes, smul_smul]
  simp only [OrderedModeExpansion.eval, quadraticModeExpansion, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun w _ => ?_
  rfl

end TiltedIsing.Impl.Reference.GMT20Parameters
