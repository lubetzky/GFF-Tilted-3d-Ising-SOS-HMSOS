-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGroupedCutQuartic

/-! # The canonical quartic coefficient of the generated ordinary series -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

local notation "canonical" => nativePositionLocalQuarticColors

private theorem groupedQuartic_zero_off_degree
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    (q : Σ r, FiniteWindowGroupedCutIndex r)
    (h : (finiteWindowGroupedCut q.2.1 q.2.2).degree ≠ 4) :
    finiteWindowGroupedPlaneOrdinaryContact D z 1 j U (.inr canonical) q = 0 := by
  unfold finiteWindowGroupedPlaneOrdinaryContact nativePositionContactAmplitude
  exact dite_eq_right h

private theorem canonical_orientation :
    nativePositionQuarticContactSign canonical canonical = 1 := by
  classical
  rw [nativePositionQuarticContactSign_canonical, Fintype.sum_eq_single 1]
  · simp
  · intro π hπ
    apply ite_eq_right
    intro h
    apply hπ
    apply Equiv.ext
    intro k
    change π k = k
    exact nativePositionLocalQuarticEquiv.injective ((congrFun h k).symm)

/-- Testing the generated degree-four series on the canonical colors at zero
gives the undivided quartic contact sum on all grouped cuts. -/
theorem packet9RouteB_groupedQuartic_hasSum_of_canonicalRead
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords) (z : ℂ)
    (h : HasSum (fun q : {q : Σ r, FiniteWindowGroupedCutIndex r //
          (finiteWindowGroupedCut q.2.1 q.2.2).degree = 4} =>
        packet9RouteB_ordinaryCutLocal D g j U q.val
          (cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) canonical)
          (cast (congrArg (fun n => Slots n 0 → Plane) q.property.symm) 0)) z) :
    HasSum (finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D g j) 1 j U
      (.inr canonical)) z := by
  let incl : {q : Σ r, FiniteWindowGroupedCutIndex r //
      (finiteWindowGroupedCut q.2.1 q.2.2).degree = 4} → Σ r, FiniteWindowGroupedCutIndex r :=
    Subtype.val
  refine (Function.Injective.hasSum_iff (g := incl) Subtype.val_injective ?_).mp ?_
  · intro q hq
    exact groupedQuartic_zero_off_degree D _ j U q (fun hd => hq ⟨⟨q,hd⟩,rfl⟩)
  · exact h.congr_fun fun q => by
      rw [packet9RouteB_ordinaryCutLocal_eq_quarticContact D g j U q.val q.property,
        canonical_orientation, one_mul]
      rfl

/-- A tested quartic coefficient of the generated table depends on its
canonical coefficient by the sign of the tested color word. -/
theorem packet9RouteB_generatedQuarticLocal_eq_of_cutSum
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U V : SelectedPlaneWords)
    (α : Fin 4 → Bool × Bool) (μ : Slots 4 0 → Plane) (a : ℂ)
    (ha : HasSum (finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D g j) 1 j U
      (.inr canonical)) a)
    (hV : HasSum (fun q : {q : Σ r, FiniteWindowGroupedCutIndex r //
          (finiteWindowGroupedCut q.2.1 q.2.2).degree = 4} =>
        packet9RouteB_ordinaryCutLocal D g j U q.val
          (cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) α)
          (cast (congrArg (fun n => Slots n 0 → Plane) q.property.symm) μ))
        (receiverLocalAction D V Fin.elim0 α μ)) :
    receiverLocalAction D V Fin.elim0 α μ =
      nativePositionQuarticContactSign α canonical * a := by
  let incl : {q : Σ r, FiniteWindowGroupedCutIndex r //
      (finiteWindowGroupedCut q.2.1 q.2.2).degree = 4} → Σ r, FiniteWindowGroupedCutIndex r :=
    Subtype.val
  have h := (Function.Injective.hasSum_iff (g := incl) Subtype.val_injective
    (fun q hq => groupedQuartic_zero_off_degree D _ j U q (fun hd => hq ⟨⟨q,hd⟩,rfl⟩))).mpr ha
  refine hV.unique ((h.mul_left _).congr_fun ?_)
  intro q
  exact packet9RouteB_ordinaryCutLocal_eq_quarticContact D g j U q.val q.property α μ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
