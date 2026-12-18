-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Tactic
public import TiltedIsing.Impl.RG.DiracParityWickGraphs

/-! # Connectedness under regrouping of current cycles

Regrouping the Wick permutations by their partition of the current
occurrences into cycles preserves the complete-vertex connectedness test.
This lets one sum the cyclic orders independently within those blocks
(§5.7.3 [`sec:height-gaussianity`]). -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Every two current occurrences in the same free cycle have reachable
owners in the complete-vertex Wick graph. -/
theorem referenceDensityWickGraph_reachable_of_sameCycle
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (owner : Fin q → V) (σ : Equiv.Perm (Fin q))
    {i j : Fin q} (h : σ.SameCycle i j) :
    (diracWickContractionGraph owner owner σ).reachableSetoid (owner j) (owner i) := by
  let P := (diracWickContractionGraph owner owner σ).reachableSetoid
  have hstep : ∀ k, P (owner (σ k)) (owner k) :=
    (diracWickContractionGraph_partition owner owner σ P).mp le_rfl
  obtain ⟨n, hn, rfl⟩ := h.exists_pow_eq'
  clear h hn
  change P (owner ((σ ^ n) i)) (owner i)
  induction n with
  | zero => exact P.refl _
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact P.trans (hstep ((σ ^ n) i)) ih

/-- Changing the cyclic order within each free cycle leaves the incidence
partition unchanged, including when ownership identifies several currents. -/
theorem referenceDensityWickGraph_reachableSetoid_eq_of_sameCycles
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (owner : Fin q → V) (σ τ : Equiv.Perm (Fin q))
    (h : ∀ i j, σ.SameCycle i j ↔ τ.SameCycle i j) :
    (diracWickContractionGraph owner owner σ).reachableSetoid =
      (diracWickContractionGraph owner owner τ).reachableSetoid := by
  apply le_antisymm
  · rw [diracWickContractionGraph_partition]
    intro i
    exact referenceDensityWickGraph_reachable_of_sameCycle owner τ
      ((h i (σ i)).mp (Equiv.Perm.SameCycle.refl σ i).apply_right)
  · rw [diracWickContractionGraph_partition]
    intro i
    exact referenceDensityWickGraph_reachable_of_sameCycle owner σ
      ((h i (τ i)).mpr (Equiv.Perm.SameCycle.refl τ i).apply_right)

/-- Permutations that preserve a current-block map are independent
permutations on its fibres. This is the finite reindexing used when
summing Wick permutations with a prescribed cycle partition. -/
noncomputable def referenceDensityWickPermFiberEquiv {A B : Type*} (f : A → B) :
    {σ : Equiv.Perm A // ∀ i, f (σ i) = f i} ≃
      ((b : B) → Equiv.Perm {i : A // f i = b}) where
  toFun σ b := σ.val.subtypePerm (fun i => by rw [σ.property i])
  invFun τ := ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight τ).trans (Equiv.sigmaFiberEquiv f)),
    fun i => (τ (f i) ⟨i, rfl⟩).property⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rfl
  right_inv τ := by
    funext b
    apply Equiv.ext
    rintro ⟨i, hi⟩
    subst b
    rfl

private theorem sameCycle_subtypePerm_iff {A : Type*} [Finite A]
    {p : A → Prop} (σ : Equiv.Perm A) (h : ∀ x, p (σ x) ↔ p x)
    (x y : Subtype p) :
    (σ.subtypePerm h).SameCycle x y ↔ σ.SameCycle x.val y.val := by
  have hpow (n : ℕ) : ((σ.subtypePerm h ^ n) x).val = (σ ^ n) x.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.subtypePerm_apply, ih]
  constructor
  · intro hxy
    obtain ⟨n, _, hn⟩ := hxy.exists_pow_eq'
    exact ⟨(n : ℤ), by rw [zpow_natCast, ← hpow, hn]⟩
  · intro hxy
    obtain ⟨n, _, hn⟩ := hxy.exists_pow_eq'
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast]
    exact Subtype.ext ((hpow n).trans hn)

/-- A permutation has precisely the prescribed current cycles if and only
if it restricts to a transitive permutation on each fibre. Singleton
fibres are allowed and correspond to one-current traces. -/
noncomputable def referenceDensityWickExactCycleFiberEquiv {A B : Type*} [Finite A] (f : A → B) :
    {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j ↔ f i = f j} ≃
      ((b : B) → {τ : Equiv.Perm {i : A // f i = b} // ∀ i j, τ.SameCycle i j}) := by
  let E := referenceDensityWickPermFiberEquiv f
  let Good (σ : {σ : Equiv.Perm A // ∀ i, f (σ i) = f i}) :=
    ∀ i j, σ.val.SameCycle i j ↔ f i = f j
  have hRestrict (σ : {σ : Equiv.Perm A // ∀ i, f (σ i) = f i}) (b : B)
      (i j : {i : A // f i = b}) :
      ((E σ) b).SameCycle i j ↔ σ.val.SameCycle i.val j.val :=
    sameCycle_subtypePerm_iff σ.val (fun a => by rw [σ.property a]) i j
  have hp (σ : {σ : Equiv.Perm A // ∀ i, f (σ i) = f i}) :
      Good σ ↔ ∀ b i j, ((E σ) b).SameCycle i j := by
    constructor
    · intro h b i j
      exact (hRestrict σ b i j).mpr ((h _ _).mpr (i.property.trans j.property.symm))
    · intro h i j
      constructor
      · intro hij
        obtain ⟨n, hn, rfl⟩ := hij.exists_pow_eq'
        clear hij hn
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, σ.property]
          exact ih
      · intro hij
        let i' : {i' : A // f i' = f i} := ⟨i, rfl⟩
        let j' : {i' : A // f i' = f i} := ⟨j, hij.symm⟩
        exact (hRestrict σ (f i) i' j').mp (h (f i) i' j')
  let e₁ : {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j ↔ f i = f j} ≃
      {σ // Good σ} :=
    { toFun := fun σ => ⟨⟨σ.val, fun i =>
        (σ.property (σ.val i) i).mp ((Equiv.Perm.SameCycle.refl σ.val i).apply_right.symm)⟩,
        σ.property⟩
      invFun := fun σ => ⟨σ.val.val, σ.property⟩
      left_inv := fun σ => Subtype.ext rfl
      right_inv := fun σ => Subtype.ext (Subtype.ext rfl) }
  exact e₁.trans ((E.subtypeEquiv hp).trans Equiv.subtypePiEquivPi)

/-- The cyclic order on a block acts by restriction of the original
permutation, with the original labels as the underlying values. -/
theorem referenceDensityWickExactCycleFiberEquiv_apply_val {A B : Type*} [Finite A]
    (f : A → B) (σ : {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j ↔ f i = f j})
    (b : B) (i : {i : A // f i = b}) :
    (((referenceDensityWickExactCycleFiberEquiv f σ) b).val i).val = σ.val i.val := by
  rfl

/-- For a prescribed partition of the current occurrences, the sum of Wick
products factors into the independent cyclic sums on its blocks. It applies
after extracting any sign or vertex coefficient constant on that partition. -/
theorem referenceDensityWickFactorizedCycleSum {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) (w : A → A → ℂ) :
    (∑ σ : {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j ↔ f i = f j},
      ∏ i : A, w (σ.val i) i) =
    ∏ b : B, ∑ τ : {τ : Equiv.Perm {i : A // f i = b} // ∀ i j, τ.SameCycle i j},
      ∏ i : {i : A // f i = b}, w (τ.val i).val i.val := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Fintype.sum_equiv (referenceDensityWickExactCycleFiberEquiv f)
  intro σ
  rw [← Fintype.prod_sigma']
  let E := Equiv.sigmaFiberEquiv f
  apply Fintype.prod_equiv E.symm
  intro i
  rw [referenceDensityWickExactCycleFiberEquiv_apply_val]
  rfl

private theorem transitive_apply_ne {A : Type*} [Nontrivial A]
    (σ : Equiv.Perm A) (hσ : ∀ i j, σ.SameCycle i j) (a : A) :
    σ a ≠ a :=
  (show σ.IsCycleOn Set.univ from
    ⟨σ.bijOn (fun _ => Iff.rfl), fun i _ j _ => hσ i j⟩).apply_ne Set.nontrivial_univ
    (Set.mem_univ a)

private theorem cons_tail_toList {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Equiv.Perm A) (a : A) (ha : a ∈ σ.support) :
    a :: (σ.toList a).tail = σ.toList a := by
  cases h : σ.toList a with
  | nil => exact False.elim ((Equiv.Perm.toList_eq_nil_iff.mp h) ha)
  | cons b t =>
    have hh := Equiv.Perm.toList_getElem_zero σ a ha
    have hb : b = a := by simpa [h] using hh
    simp [hb]

/-- A transitive permutation of a nontrivial current block is specified
by the ordered list of remaining occurrences after a fixed anchor.
Cutting the ring at this anchor counts each cyclic order exactly once. -/
noncomputable def referenceDensityAnchoredCycleEquiv {A : Type*}
    [Fintype A] [DecidableEq A] [Nontrivial A] (a : A) :
    {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j} ≃
      {t : List A // (a :: t).Nodup ∧ ∀ i, i ∈ a :: t} where
  toFun σ := ⟨(σ.val.toList a).tail, by
    have ha : a ∈ σ.val.support := Equiv.Perm.mem_support.mpr
      (transitive_apply_ne σ.val σ.property a)
    rw [cons_tail_toList σ.val a ha]
    exact ⟨Equiv.Perm.nodup_toList _ _, fun i =>
      Equiv.Perm.mem_toList_iff.mpr ⟨σ.property a i, ha⟩⟩⟩
  invFun t := ⟨(a :: t.val).formPerm, fun i j =>
    t.property.1.isCycleOn_formPerm.2 (t.property.2 i) (t.property.2 j)⟩
  left_inv σ := by
    apply Subtype.ext
    have ha := transitive_apply_ne σ.val σ.property a
    change (a :: (σ.val.toList a).tail).formPerm = σ.val
    rw [cons_tail_toList σ.val a (Equiv.Perm.mem_support.mpr ha),
      Equiv.Perm.formPerm_toList]
    apply Equiv.ext
    intro i
    exact (σ.property a i).cycleOf_apply
  right_inv t := by
    apply Subtype.ext
    obtain ⟨b, hb⟩ := exists_ne a
    have hne : t.val ≠ [] := by
      intro he
      exact hb (by simpa [he] using t.property.2 b)
    have hlen : 2 ≤ (a :: t.val).length := by
      have ht : 0 < t.val.length := List.length_pos_iff.mpr hne
      simp only [List.length_cons]
      omega
    have h := Equiv.Perm.toList_formPerm_nontrivial (a :: t.val) hlen t.property.1
    change (((a :: t.val).formPerm).toList a).tail = t.val
    exact congrArg List.tail h

/-- In the inverse anchor enumeration, the distinguished vertex starts
the ordered list used to form the cycle. -/
theorem referenceDensityAnchoredCycleEquiv_symm_val {A : Type*}
    [Fintype A] [DecidableEq A] [Nontrivial A] (a : A)
    (t : {t : List A // (a :: t).Nodup ∧ ∀ i, i ∈ a :: t}) :
    ((referenceDensityAnchoredCycleEquiv a).symm t).val = (a :: t.val).formPerm := by
  unfold referenceDensityAnchoredCycleEquiv
  rfl

private theorem sign_sigmaCongrRight {B : Type*} {F : B → Type*}
    [Fintype B] [DecidableEq B] [∀ b, Fintype (F b)] [∀ b, DecidableEq (F b)] (τ : ∀ b, Equiv.Perm (F b)) :
    Equiv.Perm.sign (Equiv.sigmaCongrRight τ) = ∏ b, Equiv.Perm.sign (τ b) := by
  classical
  let lhs : (∀ b, Equiv.Perm (F b)) →* ℤˣ :=
    Equiv.Perm.sign.comp (Equiv.Perm.sigmaCongrRightHom F)
  let rhs : (∀ b, Equiv.Perm (F b)) →* ℤˣ :=
    { toFun := fun ρ => ∏ b, Equiv.Perm.sign (ρ b)
      map_one' := by simp
      map_mul' := fun a b => by simp [Finset.prod_mul_distrib] }
  suffices h : lhs = rhs by exact DFunLike.congr_fun h τ
  apply MonoidHom.pi_ext
  intro b ρ
  let P : (Σ b, F b) → Prop := fun x => x.1 = b
  let e : F b ≃ Subtype P :=
    { toFun := fun x => ⟨⟨b, x⟩, rfl⟩
      invFun := fun x => x.property ▸ x.val.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨c, x⟩, hc⟩
        change c = b at hc
        subst c
        rfl }
  let single : (c : B) → Equiv.Perm (F c) := Pi.mulSingle b ρ
  let μ : Equiv.Perm (Σ b, F b) := Equiv.sigmaCongrRight single
  have hP (x : Σ b, F b) : P (μ x) ↔ P x := Iff.rfl
  have hfix (x : Σ b, F b) (hx : μ x ≠ x) : P x := by
    rcases x with ⟨c, x⟩
    by_contra hc
    apply hx
    change Sigma.mk c (single c x) = Sigma.mk c x
    simp [single, Pi.mulSingle_eq_of_ne (show c ≠ b from hc)]
  have hsub : μ.subtypePerm hP = e.permCongr ρ := by
    apply Equiv.ext
    rintro ⟨⟨c, x⟩, hc⟩
    change c = b at hc
    subst c
    apply Subtype.ext
    simp [μ, single, e, Equiv.sigmaCongrRight, Equiv.Perm.subtypePerm, Equiv.permCongr] <;> rfl
  change Equiv.Perm.sign μ = ∏ c, Equiv.Perm.sign (single c)
  rw [← Equiv.Perm.sign_subtypePerm μ hP hfix, hsub, Equiv.Perm.sign_permCongr]
  rw [Finset.prod_eq_single b]
  · simp [single]
  · intro c _ hc
    simp [single, Pi.mulSingle_eq_of_ne hc]
  · simp

/-- The Wick sign factors across the current-cycle fibres, with every
local sign computed on that block's occurrence type. -/
theorem referenceDensityWickExactCycleFiberEquiv_sign {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : A → B) (σ : {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j ↔ f i = f j}) :
    Equiv.Perm.sign σ.val = ∏ b, Equiv.Perm.sign
      ((referenceDensityWickExactCycleFiberEquiv f σ) b).val := by
  classical
  let E := Equiv.sigmaFiberEquiv f
  let τ := fun b => ((referenceDensityWickExactCycleFiberEquiv f σ) b).val
  have he : E.permCongr (Equiv.sigmaCongrRight τ) = σ.val := by
    apply Equiv.ext
    intro i
    change (τ (f i) ⟨i, rfl⟩).val = σ.val i
    exact referenceDensityWickExactCycleFiberEquiv_apply_val f σ (f i) ⟨i, rfl⟩
  rw [← he, Equiv.Perm.sign_permCongr]
  exact sign_sigmaCongrRight τ

/-- The signed Wick products also factor over a prescribed cycle partition.
The sign of each local permutation is evaluated on its own current block. -/
theorem referenceDensityWickFactorizedSignedCycleSum {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : A → B) (w : A → A → ℂ) :
    (∑ σ : {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j ↔ f i = f j},
      ((Equiv.Perm.sign σ.val : ℤ) : ℂ) * ∏ i : A, w (σ.val i) i) =
    ∏ b : B, ∑ τ : {τ : Equiv.Perm {i : A // f i = b} // ∀ i j, τ.SameCycle i j},
      ((Equiv.Perm.sign τ.val : ℤ) : ℂ) *
        ∏ i : {i : A // f i = b}, w (τ.val i).val i.val := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Fintype.sum_equiv (referenceDensityWickExactCycleFiberEquiv f)
  intro σ
  have hs := referenceDensityWickExactCycleFiberEquiv_sign f σ
  rw [hs]
  push_cast
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← Fintype.prod_sigma']
  let E := Equiv.sigmaFiberEquiv f
  apply Fintype.prod_equiv E.symm
  intro i
  rw [referenceDensityWickExactCycleFiberEquiv_apply_val]
  rfl

/-- The total transfer along a Wick cycle is zero. Along an open segment the
same identity gives the antiperiodic loop label by adding the successive
negative transfers to the starting label. -/
theorem referenceDensityWickMomentum_along {A G : Type*} [AddCommGroup G]
    (σ : Equiv.Perm A) (k p : A → G) (h : ∀ i, p i = k i - k (σ i))
    (a : A) (n : ℕ) :
    k ((σ ^ n) a) = k a - ∑ i ∈ Finset.range n, p ((σ ^ i) a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Finset.sum_range_succ,
      h ((σ ^ n) a), ih]
    abel

end TiltedIsing.Impl.RG
