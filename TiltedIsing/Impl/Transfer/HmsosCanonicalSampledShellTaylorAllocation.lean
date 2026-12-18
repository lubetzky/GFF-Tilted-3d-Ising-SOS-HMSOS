-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVBlockLabelSum
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic

/-! # Ordered Taylor allocations for connected shell products -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Filter
open scoped Topology

/-- The directions assigned to one child, in the order in which they
occur at the root. Repeated directions remain distinct labels. -/
@[expose] def hmsosSampledShell_allocatedDirections
    {I X : Type*} [DecidableEq I] {m : ℕ}
    (a : Fin m → I) (v : Fin m → X) (i : I) : List X :=
  (List.ofFn fun k => (a k, v k)).filterMap fun p => if p.1 = i then some p.2 else none

private noncomputable def shellListDerivative
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : X → ℂ) (l : List X) (x : X) : ℂ :=
  iteratedFDeriv ℂ l.length f x l.get

private theorem shellListDerivative_nil
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (f : X → ℂ) (x : X) :
    shellListDerivative f [] x = f x := iteratedFDeriv_zero_apply _

private noncomputable def shellListDerivativeMap
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : X → ℂ) (l : List X) (x : X) : X →L[ℂ] ℂ :=
  (ContinuousMultilinearMap.apply ℂ (fun _ : Fin l.length => X) ℂ l.get).comp
    (iteratedFDeriv ℂ (l.length + 1) f x).curryLeft

private theorem shellDifferentiable_iteratedFDeriv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : X → ℂ) (n : ℕ) (x : X) (hf : AnalyticAt ℂ f x) :
    DifferentiableAt ℂ (iteratedFDeriv ℂ n f) x := by
  have h : AnalyticOnNhd ℂ f {x} := fun _ hy => (Set.mem_singleton_iff.mp hy).symm ▸ hf
  exact (h.iteratedFDeriv n x (Set.mem_singleton x)).differentiableAt

private theorem shellListDerivative_hasFDerivAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : X → ℂ) (l : List X) (x : X) (hf : AnalyticAt ℂ f x) :
    HasFDerivAt (shellListDerivative f l)
      (shellListDerivativeMap f l x) x := by
  let E := ContinuousMultilinearMap.apply ℂ (fun _ : Fin l.length => X) ℂ l.get
  have hd := shellDifferentiable_iteratedFDeriv f l.length x hf
  have h := E.hasFDerivAt.comp x hd.hasFDerivAt
  change HasFDerivAt (E ∘ iteratedFDeriv ℂ l.length f) (shellListDerivativeMap f l x) x
  apply h.congr_fderiv
  ext y
  change iteratedFDeriv ℂ (l.length + 1) f x (Fin.cons y l.get) =
    fderiv ℂ (iteratedFDeriv ℂ l.length f) x y l.get
  rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]

private theorem shellListDerivative_cons
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : X → ℂ) (l : List X) (x y : X) :
    shellListDerivative f (y :: l) x =
      (shellListDerivativeMap f l x) y := by
  change iteratedFDeriv ℂ (l.length + 1) f x (y :: l).get =
    iteratedFDeriv ℂ (l.length + 1) f x (Fin.cons y l.get)
  congr 1
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp
  · simp

private theorem shellAllocatedDirections_cons
    {I X : Type*} [DecidableEq I] {m : ℕ}
    (i j : I) (a : Fin m → I) (v : Fin m → X) (y : X) :
    hmsosSampledShell_allocatedDirections (Fin.cons i a) (Fin.cons y v) j =
      if i = j then y :: hmsosSampledShell_allocatedDirections a v j
      else hmsosSampledShell_allocatedDirections a v j := by
  unfold hmsosSampledShell_allocatedDirections
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, List.filterMap_cons]
  split <;> simp_all

/-- The list of directions at each child has the degree used by the
factorial-weighted allocation count. -/
theorem hmsosSampledShell_allocatedDirections_length
    {I X : Type*} [DecidableEq I] {m : ℕ}
    (a : Fin m → I) (v : Fin m → X) (i : I) :
    (hmsosSampledShell_allocatedDirections a v i).length = referenceUV_labelAllocationDegrees a i := by
  have hcard (n : ℕ) (p : Fin n → I) :
      referenceUV_labelAllocationDegrees p i = ∑ j : Fin n, if p j = i then 1 else 0 := by
    rw [referenceUV_labelAllocationDegrees, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hcard]
  induction m with
  | zero => simp [hmsosSampledShell_allocatedDirections]
  | succ n ih =>
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail v, shellAllocatedDirections_cons,
      Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    split <;> simp_all [Nat.add_comm]

/-- The allocated directions enumerate exactly the labelled fibre used
by the fixed physical tuple on the planar side of a shell. No injectivity
of the directions themselves is assumed. -/
theorem hmsosSampledShell_allocatedDirections_fibre
    {I X : Type*} [DecidableEq I] {m : ℕ}
    (a : Fin m → I) (v : Fin m → X) (i : I) :
    let L := hmsosSampledShell_allocatedDirections a v i
    ∃ e : Fin L.length ≃ {k : Fin m // a k = i}, ∀ j, L.get j = v (e j).val := by
  intro L
  let p := (List.finRange m).filter (fun k => decide (a k = i))
  have hmem (k : Fin m) : k ∈ p ↔ a k = i := by simp [p]
  have hp : p.Nodup := (List.nodup_finRange m).filter _
  have hL : L = p.map v := by
    dsimp only [L, hmsosSampledShell_allocatedDirections, p]
    rw [List.ofFn_eq_map, List.filterMap_map, ← List.filterMap_eq_filter, List.map_filterMap]
    apply congrArg (fun f => (List.finRange m).filterMap f)
    funext k
    by_cases hk : a k = i <;> simp [Option.guard, hk]
  have hlen : L.length = p.length := hL ▸ List.length_map _
  let e : Fin L.length ≃ {k : Fin m // a k = i} :=
    (finCongr hlen).trans ((hp.getEquiv p).trans (Equiv.subtypeEquivRight hmem))
  refine ⟨e, fun j => ?_⟩
  have hj : j.val < p.length := hlen ▸ j.isLt
  change L[j.val]'j.isLt = v (p[j.val]'hj)
  rw [List.getElem_of_eq hL, List.getElem_map]

set_option backward.isDefEq.respectTransparency false in
/-- Differentiate the actual product of child coefficients. Each root
direction is assigned to exactly one child. No assumption of distinct
source edges or linearity of the child functions is needed. -/
theorem hmsosSampledShell_iteratedFDeriv_prod
    {I X : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (f : I → X → ℂ) {x : X}
    (hf : ∀ i, AnalyticAt ℂ (f i) x) {m : ℕ} (v : Fin m → X) :
    iteratedFDeriv ℂ m (fun z => ∏ i, f i z) x v =
      ∑ a : Fin m → I, ∏ i,
        iteratedFDeriv ℂ (hmsosSampledShell_allocatedDirections a v i).length
          (f i) x (hmsosSampledShell_allocatedDirections a v i).get := by
  have h (z : X) (hz : ∀ i, AnalyticAt ℂ (f i) z) (n : ℕ) (w : Fin n → X) :
      iteratedFDeriv ℂ n (fun u => ∏ i, f i u) z w =
        ∑ a : Fin n → I, ∏ i, shellListDerivative (f i)
          (hmsosSampledShell_allocatedDirections a w i) z := by
    induction n generalizing z with
    | zero =>
      rw [iteratedFDeriv_zero_apply, Fintype.sum_unique]
      simp [hmsosSampledShell_allocatedDirections, shellListDerivative_nil]
    | succ n ih =>
      let L (a : Fin n → I) (i : I) := hmsosSampledShell_allocatedDirections a (Fin.tail w) i
      let F (a : Fin n → I) (i : I) := shellListDerivative (f i) (L a i)
      let F' (a : Fin n → I) (i : I) :=
        shellListDerivativeMap (f i) (L a i) z
      have hd (a : Fin n → I) (i : I) : HasFDerivAt (F a i) (F' a i) z :=
        shellListDerivative_hasFDerivAt (f i) (L a i) z (hz i)
      have heq : (fun u => iteratedFDeriv ℂ n (fun t => ∏ i, f i t) u (Fin.tail w)) =ᶠ[𝓝 z]
          fun u => ∑ a : Fin n → I, ∏ i, F a i u := by
        have hnear : ∀ᶠ u in 𝓝 z, ∀ i, AnalyticAt ℂ (f i) u :=
          eventually_all.mpr fun i => (hz i).eventually_analyticAt
        filter_upwards [hnear] with u hu
        exact ih u hu (Fin.tail w)
      have hprod : AnalyticAt ℂ (fun u => ∏ i, f i u) z :=
        Finset.analyticAt_fun_prod _ fun i _ => hz i
      rw [(shellDifferentiable_iteratedFDeriv _ n z hprod).iteratedFDeriv_succ_apply_left',
        heq.fderiv_eq]
      rw [(HasFDerivAt.fun_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin n → I))) =>
        HasFDerivAt.finsetProd (fun i _ => hd a i))).fderiv]
      simp only [sum_apply, smul_apply]
      rw [Finset.sum_comm]
      let term (p : I × (Fin n → I)) :=
        (∏ j ∈ Finset.univ.erase p.1, F p.2 j z) • F' p.2 p.1 (w 0)
      change (∑ i : I, ∑ a : Fin n → I, term (i, a)) = _
      rw [← Fintype.sum_prod_type term]
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => I)) _ _ ?_
      rintro ⟨i, a⟩
      change (∏ j ∈ Finset.univ.erase i, F a j z) • F' a i (w 0) =
        ∏ j, shellListDerivative (f j) (hmsosSampledShell_allocatedDirections
          (Fin.cons i a) w j) z
      conv_rhs => rw [← Fin.cons_self_tail w]
      simp only [shellAllocatedDirections_cons]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      simp only [smul_eq_mul]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]
  exact h x hf m v

end TiltedIsing.Impl.Transfer

end
