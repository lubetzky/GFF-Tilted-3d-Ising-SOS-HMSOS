-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fintype.Perm
import TiltedIsing.Impl.Interface.InterfaceMarkedGasSelectionProduct
import Mathlib.Tactic

/-! # Exact profile reindexing of the ordered source Taylor allocations -/

public section

namespace TiltedIsing.Impl.RG

private abbrev sourceAllocationProfile {I : Type*} [DecidableEq I] [Fintype I] {m : ℕ}
    (owner : Fin m → I) (i : I) : ℕ :=
  Fintype.card {k : Fin m // owner k = i}

private theorem sum_sourceAllocationProfile {I : Type*} [DecidableEq I] [Fintype I] {m : ℕ}
    (owner : Fin m → I) : ∑ i, sourceAllocationProfile owner i = m := by
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv owner), Fintype.card_fin]

/-- A labelled allocation with a fixed profile, together with an ordering
inside each fiber, specifies an ordering of all source occurrences. -/
private theorem sourceAllocationProfile_card_mul {I : Type*} [DecidableEq I] [Fintype I] {m : ℕ}
    (profile : I → ℕ) (hProfile : ∑ i, profile i = m) :
    Fintype.card {owner : Fin m → I // sourceAllocationProfile owner = profile} *
      ∏ i, (profile i).factorial = m.factorial := by
  classical
  let O := {owner : Fin m → I // sourceAllocationProfile owner = profile}
  let W (owner : O) := (i : I) → {k : Fin m // owner.val k = i} ≃ Fin (profile i)
  let A := Σ i : I, Fin (profile i)
  let build (o : Σ owner : O, W owner) : Fin m ≃ A :=
    (Equiv.sigmaFiberEquiv o.1.val).symm.trans (Equiv.sigmaCongrRight o.2)
  have hBuild (o : Σ owner : O, W owner) (k : Fin m) :
      build o k = ⟨o.1.val k, o.2 (o.1.val k) ⟨k, rfl⟩⟩ := rfl
  have hInj : Function.Injective build := by
    rintro ⟨o, g⟩ ⟨o', g'⟩ h
    have ho : o = o' :=
      Subtype.ext (funext fun k => congrArg (fun e : Fin m ≃ A => (e k).1) h)
    subst o'
    congr 1
    funext i
    apply Equiv.ext
    intro k
    obtain ⟨k, hk⟩ := k
    have he := DFunLike.congr_fun h k
    rw [hBuild, hBuild] at he
    cases hk
    exact Sigma.mk.inj_iff.mp he |>.2.eq
  have hSurj : Function.Surjective build := by
    intro e
    let o : Fin m → I := fun k => (e k).1
    let g (i : I) : {k : Fin m // o k = i} ≃ Fin (profile i) :=
      { toFun := fun k => Fin.cast (congrArg profile k.property) (e k.val).2
        invFun := fun k => ⟨e.symm ⟨i, k⟩, by simp [o]⟩
        left_inv := fun k => by
          apply Subtype.ext
          apply e.injective
          rw [e.apply_symm_apply]
          have hSigma (a : A) (ha : a.1 = i) :
              (⟨i, Fin.cast (congrArg profile ha) a.2⟩ : A) = a := by
            rcases a with ⟨v, l⟩
            cases ha
            rfl
          exact hSigma (e k.val) k.property
        right_inv := fun k => by
          apply Fin.ext
          exact congrArg (fun a : A => a.2.val) (e.apply_symm_apply ⟨i, k⟩) }
    have ho : sourceAllocationProfile o = profile := by
      funext i
      exact (Fintype.card_congr (g i)).trans (Fintype.card_fin _)
    refine ⟨⟨⟨o, ho⟩, g⟩, ?_⟩
    apply Equiv.ext
    intro k
    rw [hBuild]
    rfl
  have hA : Fintype.card A = m := by rw [Fintype.card_sigma]; simpa using hProfile
  let eA : A ≃ Fin m := (Fintype.equivFin A).trans (finCongr hA)
  have hW (owner : O) : Fintype.card (W owner) = ∏ i, (profile i).factorial := by
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    have hc : Fintype.card {k : Fin m // owner.val k = i} = profile i :=
      congrFun owner.property i
    let e := (Fintype.equivFin {k : Fin m // owner.val k = i}).trans (finCongr hc)
    rw [Fintype.card_congr (e.equivCongr (Equiv.refl (Fin (profile i)))),
      Fintype.card_perm, Fintype.card_fin]
  calc
    _ = Fintype.card (Σ owner : O, W owner) := by
      rw [Fintype.card_sigma]
      simp only [hW, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    _ = Fintype.card (Fin m ≃ A) := Fintype.card_congr (Equiv.ofBijective build ⟨hInj, hSurj⟩)
    _ = m.factorial := by
      rw [Fintype.card_congr ((Equiv.refl (Fin m)).equivCongr eA), Fintype.card_perm, Fintype.card_fin]

/-- When a product depends on the source allocation through its per-child
orders, summing ordered labels with their Taylor factorials leaves exactly
one copy of the product per profile. Repeated physical edges are counted as
distinct labels before this cancellation (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceAllocation_factorialWeight_sum_eq_profiles
    {I : Type*} [DecidableEq I] [Fintype I] (m : ℕ) (A : I → ℕ → ℝ) :
    (∑ owner : Fin m → I,
      ((∏ i, ((Fintype.card {k : Fin m // owner k = i}).factorial : ℝ)) / (m.factorial : ℝ)) *
        ∏ i, A i (Fintype.card {k : Fin m // owner k = i})) =
      ∑ c ∈ Finset.univ.piAntidiag m, ∏ i, A i (c i) := by
  classical
  let C := (Finset.univ : Finset I).piAntidiag m
  let prof (owner : Fin m → I) : C :=
    ⟨sourceAllocationProfile owner, Finset.mem_piAntidiag.mpr
      ⟨sum_sourceAllocationProfile owner, fun i _ => Finset.mem_univ i⟩⟩
  let weight (c : I → ℕ) :=
    ((∏ i, ((c i).factorial : ℝ)) / (m.factorial : ℝ)) * ∏ i, A i (c i)
  change (∑ owner : Fin m → I, weight (prof owner).val) = _
  rw [← Finset.sum_coe_sort C (fun c => ∏ i, A i (c i))]
  rw [← Fintype.sum_fiberwise' prof (fun c => weight c.val)]
  apply Finset.sum_congr rfl
  intro c _
  let E := Equiv.subtypeEquivRight (p := fun o => prof o = c)
    (q := fun o => sourceAllocationProfile o = c.val) (fun _ => Subtype.ext_iff)
  have hc := sourceAllocationProfile_card_mul c.val (Finset.mem_piAntidiag.mp c.property).1
  have hn : ((m.factorial : ℝ)) ≠ 0 := by positivity
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_congr E]
  have he : ((Fintype.card {o : Fin m → I // sourceAllocationProfile o = c.val} : ℕ) : ℝ) *
      ∏ i, ((c.val i).factorial : ℝ) = (m.factorial : ℝ) := by exact_mod_cast hc
  dsimp only [weight]
  rw [← mul_assoc, ← mul_div_assoc, he, div_self hn, one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- At a fixed arity the positive order convolution is summable
whenever the child majorants are summable. Its sum is their product.
Inserting a radius weight in each child therefore costs one radius
power per labelled source, including for repeated physical edges. -/
theorem sourceAllocation_profile_tsum_of_summable {k : ℕ} (A : Fin k → ℕ → ℝ)
    (hA : ∀ i l, 0 ≤ A i l) (hs : ∀ i, Summable (A i)) :
    Summable (fun m => ∑ c ∈ (Finset.univ : Finset (Fin k)).piAntidiag m, ∏ i, A i (c i)) ∧
      (∑' m, ∑ c ∈ (Finset.univ : Finset (Fin k)).piAntidiag m, ∏ i, A i (c i)) =
      ∏ i, ∑' l, A i l := by
  classical
  let f (c : Fin k → ℕ) := ∏ i, A i (c i)
  let C (m : ℕ) := (Finset.univ : Finset (Fin k)).piAntidiag m
  let T (c : Fin k → ℕ) := ∑ i, c i
  let E : (Σ m : ℕ, C m) ≃ (Fin k → ℕ) :=
    (Equiv.sigmaCongrRight fun m => Equiv.subtypeEquivRight
      (fun c => by simp [C, T, Finset.mem_piAntidiag])).trans (Equiv.sigmaFiberEquiv T)
  have hn (c : Fin k → ℕ) : 0 ≤ f c := Finset.prod_nonneg fun i _ => hA i _
  have hChild (i : Fin k) : Summable fun l => ‖A i l‖ := by
    rw [show (fun l => ‖A i l‖) = A i from funext fun l => Real.norm_of_nonneg (hA i l)]
    exact hs i
  have hp := TiltedIsing.Impl.Interface.interfaceGas_tsum_finPi_prod k (fun _ => ℕ) A hChild
  have hS : Summable f := by
    have he : (fun c => ‖f c‖) = f :=
      funext fun c => Real.norm_of_nonneg (hn c)
    rw [← he]
    exact hp.1
  let row (u : Σ m : ℕ, C m) := f u.2.val
  have hSigma : Summable row :=
    (E.summable_iff (f := f)).mpr hS
  have hF (m : ℕ) : (∑' c : C m, f c.val) = ∑ c ∈ C m, f c := by
    rw [tsum_fintype, Finset.sum_coe_sort]
  have hrow : 0 ≤ row := fun u => hn u.2.val
  have hOrd := ((summable_sigma_of_nonneg hrow).mp hSigma).2
  let orders (m : ℕ) := ∑ c ∈ C m, f c
  have hOrders : (fun m => ∑' c : C m, row ⟨m, c⟩) = orders := funext hF
  change Summable orders ∧ (∑' m, orders m) = _
  rw [← hOrders]
  refine ⟨hOrd, ?_⟩
  have hSplit := hSigma.tsum_sigma
  have hAll : (∑' u, row u) = ∑' c, f c := E.tsum_eq f
  exact hSplit.symm.trans (hAll.trans hp.2)

end TiltedIsing.Impl.RG

end
