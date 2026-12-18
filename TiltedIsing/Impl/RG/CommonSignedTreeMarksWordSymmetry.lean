-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksEndpointCoefficient

/-! # Permuting the source slots of the physical correction -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3
open scoped Classical NNReal ENNReal BigOperators

local instance sourceFieldOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The physical child's coefficient depends on the multiset of its
allocated source letters, with the multinomial share kept in the coefficient. -/
theorem input_eq_of_word_perm
    {F : Weak51.Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c : Pos) (R : ℝ≥0)
    (hR : 0 < R) (hW : firstBulkSourceMarkedNorm T.bulk a c R < ⊤)
    {l l' : SourceWord} (h : l.Perm l') :
    input T l = input T l' := by
  cases l with
  | nil =>
    have hl : l' = [] := List.perm_nil.mp h.symm
    subst l'
    rfl
  | cons e es =>
    cases l' with
    | nil => exact (List.cons_ne_nil e es (List.perm_nil.mp h)).elim
    | cons e' es' =>
      funext n α x
      change firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (e, es) n α x =
        firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (e', es') n α x
      rw [firstStepOrderedSourceEndpoint_eq_monomialShare_of_markedNorm T.bulk a c R hR hW,
        firstStepOrderedSourceEndpoint_eq_monomialShare_of_markedNorm T.bulk a c R hR hW]
      have hc : counts (e :: es).get = counts (e' :: es').get := by
        simpa only [counts, List.ofFn_get] using
          congrArg (fun l : Multiset CoefficientRgEdge => l.toFinsupp) (Multiset.coe_eq_coe.mpr h)
      simp only [sourceWordFactor, hc, h.length_eq]

/-- A permutation of the full source word reindexes the owner choices.
Each child gets a permutation of its original subword, so all child
factorials are preserved. -/
theorem allocate_ofFn_comp_perm {r m : ℕ} (e : Fin m → CoefficientRgEdge)
    (σ : Equiv.Perm (Fin m)) (U : SourceWord → Raw)
    (hU : ∀ {l l' : SourceWord}, l.Perm l' → U l = U l')
    (row : (Fin r → Raw) → ℂ) :
    allocate (List.ofFn (e ∘ σ)) U row = allocate (List.ofFn e) U row := by
  let l := List.ofFn e
  let l' := List.ofFn (e ∘ σ)
  let τ : Fin l'.length ≃ Fin l.length :=
    (finCongr List.length_ofFn).trans (σ.trans (finCongr List.length_ofFn.symm))
  let E : (Fin l'.length → Fin r) ≃ (Fin l.length → Fin r) := Equiv.arrowCongr τ (Equiv.refl _)
  have hlen : l'.length = l.length := List.length_ofFn.trans List.length_ofFn.symm
  have hget (i : Fin l'.length) : l'.get i = l.get (τ i) := by
    simp [l, l', τ, Function.comp_def]
    congr 2
  have hsub (f : Fin l'.length → Fin r) (j : Fin r) :
      (subword l' f j).Perm (subword l (E f) j) := by
    unfold subword
    apply List.Perm.filterMap
    let b (i : Fin l'.length) := (f i, l'.get i)
    let c (i : Fin l.length) := (E f i, l.get i)
    have he (i : Fin l'.length) : b i = c (τ i) := by
      exact Prod.ext (by simp [b, c, E]) (hget i)
    rw [show (fun i => (f i, l'.get i)) = c ∘ τ from funext he]
    let π : Equiv.Perm (Fin l'.length) := τ.trans (finCongr hlen.symm)
    have hperm := π.ofFn_comp_perm (c ∘ finCongr hlen)
    have hcomp : (c ∘ finCongr hlen) ∘ π = c ∘ τ := by
      funext i
      simp [π, Function.comp_def]
    have hc : List.ofFn (c ∘ finCongr hlen) = List.ofFn c := by
      rw [List.ofFn_congr hlen (c ∘ finCongr hlen)]
      simp
    simpa only [hcomp, hc, c] using hperm
  change allocate l' U row = allocate l U row
  unfold allocate
  rw [show (l'.length.factorial : ℂ) = (l.length.factorial : ℂ) by rw [hlen]]
  congr 1
  refine Fintype.sum_equiv E _ _ fun f => ?_
  have hfun : (fun i => U (subword l' f i)) = fun i => U (subword l (E f) i) :=
    funext fun i => hU (hsub f i)
  have hlength (i : Fin r) := (hsub f i).length_eq
  simp only [hfun, hlength]

variable {F : Weak51.Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}

/-- The corrected physical field uses symmetric ordered coefficients on
each fixed field placement, with no changes to the correction pairing. -/
theorem correctedSource_ofFn_comp_perm
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c : Pos) (R : ℝ≥0)
    (hR : 0 < R) (hW : firstBulkSourceMarkedNorm T.bulk a c R < ⊤)
    {m : ℕ} (e : Fin m → CoefficientRgEdge) (σ : Equiv.Perm (Fin m)) :
    T.correctedSource (List.ofFn (e ∘ σ)) = T.correctedSource (List.ofFn e) := by
  have hu {l l' : SourceWord} (h : l.Perm l') : input T l = input T l' :=
    input_eq_of_word_perm T a c R hR hW h
  have hword := hu (σ.ofFn_comp_perm e)
  funext n α x
  change orderedField (pairing T) (input T) (List.ofFn (e ∘ σ)) n α x =
    orderedField (pairing T) (input T) (List.ofFn e) n α x
  simp only [orderedField, hword, allocate_ofFn_comp_perm e σ (input T) hu]

/-- Both contributions to the based ultraviolet scalar respect the
same permutation of the positive source slots. -/
theorem uv_comp_perm
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c : Pos) (R : ℝ≥0)
    (hR : 0 < R) (hW : firstBulkSourceMarkedNorm T.bulk a c R < ⊤)
    {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (σ : Equiv.Perm (Fin (m+1))) :
    uv T (e ∘ σ) = uv T e := by
  have hc : counts (e ∘ σ) = counts e :=
    congrArg (fun l : Multiset CoefficientRgEdge => l.toFinsupp)
      (Multiset.coe_eq_coe.mpr (σ.ofFn_comp_perm e))
  have hu {l l' : SourceWord} (h : l.Perm l') : input T l = input T l' :=
    input_eq_of_word_perm T a c R hR hW h
  simp only [uv, Nat.add_one_ne_zero, ite_false, hc, connectedScalar,
    List.ofFn_eq_nil_iff, false_and, allocate_ofFn_comp_perm e σ (input T) hu]

end TiltedIsing.Impl.RG.P188
