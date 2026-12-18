-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4

/-! # The common addressed lift of the prescribed-history pencil -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric

variable {D : KernelChart} {Qin Qout : JetKernelTreeNormParameters} {J : ℕ}

local notation "E" => Item4EndpointCoordinates D.p Qin J
local notation "X" => JetKernelTreeFullSpace D.p Qout

private noncomputable def item4LiftValue (K : JetKernel D.p) : X :=
  open Classical in
  if h : K ∈ jetKernelTreeFullSubmodule D.p Qout then ⟨K, h⟩ else 0

private noncomputable def item4LiftOperator (K : E → JetKernel D.p) : E →L[ℂ] X :=
  open Classical in
  if h : ∃ F : E →L[ℂ] X, ∀ v, (F v).val = K v then h.choose else 0

private theorem item4LiftValue_eq (F : X) (K : JetKernel D.p) (h : F.val = K) :
    item4LiftValue K = F := by
  subst K
  rw [item4LiftValue, dite_eq_left_of_eq_true (eq_true F.property)]

private theorem item4LiftOperator_eq (F : E →L[ℂ] X) (K : E → JetKernel D.p)
    (h : ∀ v, (F v).val = K v) : item4LiftOperator K = F := by
  have hF : ∃ B : E →L[ℂ] X, ∀ v, (B v).val = K v := ⟨F, h⟩
  simp only [item4LiftOperator, dite_eq_left_of_eq_true (eq_true hF)]
  exact ContinuousLinearMap.ext fun v => Subtype.ext ((hF.choose_spec v).trans (h v).symm)

/-- Lift the literal ordinary and marked addresses of the pencil. Each lift
is forced by its kernel on the reserve, where it exists. The total functions
use zero at points where a term has no lift in the specified space.
See Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
noncomputable def Item4Pencil.canonicalLift (P : Item4Pencil D) :
    Item4Lift D Qin Qout J where
  value i x := item4LiftValue ((P.roots x).term i)
  trim i x := item4LiftValue (D.rem (J + 1) ((P.roots x).term i))
  marked i x := item4LiftOperator (fun v => P.mark x v i)
  trimMarked i x := item4LiftOperator (fun v => D.rem (J + 1) (P.mark x v i))

/-- Where an ordinary root is finite in the output chart, the canonical
lift has exactly that root as its kernel value. -/
theorem Item4Pencil.canonicalLift_value_val_of_finite (P : Item4Pencil D)
    (i : Item4RootIx J) (x : E)
    (h : ((P.roots x).term i).FiniteAt Qout.κ Qout.ρ Qout.s) :
    ((P.canonicalLift (Qin := Qin) (Qout := Qout) (J := J)).value i x).val =
      (P.roots x).term i := by
  exact congrArg Subtype.val (item4LiftValue_eq ⟨_, h⟩ _ rfl)

/-- A normal reserve for the addressed terms holds on the canonical lift.
The ordinary lifts agree throughout the outer ball, which identifies their
derivatives at each point of the inner ball. -/
theorem Item4Pencil.canonicalLift_normalReserve_of_normalReserve (P : Item4Pencil D)
    (L : Item4Lift D Qin Qout J) {R r : ℝ} (hr : r ≤ R)
    (hL : P.NormalReserve L R r) : P.NormalReserve (P.canonicalLift (Qin := Qin) (Qout := Qout) (J := J)) R r := by
  obtain ⟨hDiff, hVal, e, he, hL⟩ := hL
  let B := P.canonicalLift (Qin := Qin) (Qout := Qout) (J := J)
  change P.NormalReserve B R r
  have hV (i : Item4RootIx J) : Set.EqOn (B.value i) (L.value i) (ball 0 R) :=
    fun x hx => item4LiftValue_eq _ _ (hVal x hx i).1
  have hT (i : Item4RootIx J) : Set.EqOn (B.trim i) (L.trim i) (ball 0 R) :=
    fun x hx => item4LiftValue_eq _ _ (hVal x hx i).2
  refine ⟨fun i => ⟨(hDiff i).1.congr (hV i), (hDiff i).2.congr (hT i)⟩, ?_, e, he, ?_⟩
  · intro x hx i
    rw [hV i hx, hT i hx]
    exact hVal x hx i
  · intro x hx
    have hxR := ball_subset_ball hr hx
    obtain ⟨hA, hR, hE, hM⟩ := hL x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [Item4Lift.action, hV _ hxR] using hA
    · simpa only [Item4Lift.remainder, hT _ hxR] using hR
    · intro i
      have hv := ((hDiff i).1.differentiableAt (isOpen_ball.mem_nhds hxR)).hasFDerivAt
      have ht := ((hDiff i).2.differentiableAt (isOpen_ball.mem_nhds hxR)).hasFDerivAt
      have hv' := (hv.congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 R, isOpen_ball.mem_nhds hxR, hV i⟩)).fderiv
      have ht' := (ht.congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 R, isOpen_ball.mem_nhds hxR, hT i⟩)).fderiv
      rw [hV i hxR, hT i hxR, hv', ht']
      exact hE i
    · intro i
      have hm : B.marked i x = L.marked i x :=
        item4LiftOperator_eq _ _ (fun v => ((hM i).1 v).1)
      have ht : B.trimMarked i x = L.trimMarked i x :=
        item4LiftOperator_eq _ _ (fun v => ((hM i).1 v).2)
      rw [hm, ht]
      exact hM i

/-- Shrinking the inner ball preserves the normal reserve on the same lift. -/
theorem Item4Pencil.NormalReserve.mono_inner {P : Item4Pencil D} {L : Item4Lift D Qin Qout J}
    {R r r' : ℝ} (h : P.NormalReserve L R r) (hr : r' ≤ r) :
    P.NormalReserve L R r' := by
  obtain ⟨hD, hV, e, he, hE⟩ := h
  exact ⟨hD, hV, e, he, fun x hx => hE x (ball_subset_ball hr hx)⟩

end TiltedIsing.Impl.RG.Packet3
