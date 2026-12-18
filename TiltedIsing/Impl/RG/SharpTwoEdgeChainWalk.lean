-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityWickGraphs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

/-! # Walks of the paired two-source contractions

§5.7.2 [`sec:height-covariance`] (the chain of free current pairs at fixed transfer).
A connected pairing of two source occurrences and `r` two-port interaction
vertices is a single chain. The chain is read along the permutation
`g = σ * other`, where `other` exchanges the two ports of each interaction:
the `g`-orbit of the first source is everything, the second source sits
half way, and the first `r` steps visit every interaction exactly once.
-/

public section

open Classical

namespace TiltedIsing.Impl.RG

/-- Occurrence data of a two-source chain configuration. There are two
source occurrences and two ports for each of the `r` interaction vertices;
`other` exchanges the two ports of an interaction and fixes the sources. -/
structure TwoSourceChainPorts (V : Type*) (q r : ℕ) where
  owner : Fin q → V
  s₀ : Fin q
  s₁ : Fin q
  port : Fin r → Bool → Fin q
  v₀ : V
  v₁ : V
  vtx : Fin r → V
  other : Equiv.Perm (Fin q)
  owner_s₀ : owner s₀ = v₀
  owner_s₁ : owner s₁ = v₁
  owner_port : ∀ j c, owner (port j c) = vtx j
  v₀_ne_v₁ : v₀ ≠ v₁
  vtx_ne_v₀ : ∀ j, vtx j ≠ v₀
  vtx_ne_v₁ : ∀ j, vtx j ≠ v₁
  vtx_injective : Function.Injective vtx
  port_flip : ∀ j c c', port j c = port j c' → c = c'
  cover : ∀ x, x = s₀ ∨ x = s₁ ∨ ∃ j c, x = port j c
  vertex_cover : ∀ v, v = v₀ ∨ v = v₁ ∨ ∃ j, v = vtx j
  other_s₀ : other s₀ = s₀
  other_s₁ : other s₁ = s₁
  other_port : ∀ j c, other (port j c) = port j (!c)
  card : q = 2 * r + 2

namespace TwoSourceChainPorts

variable {V : Type*} {q r : ℕ} (C : TwoSourceChainPorts V q r)

theorem s₀_ne_s₁ : C.s₀ ≠ C.s₁ := fun h => C.v₀_ne_v₁ (by rw [← C.owner_s₀, h, C.owner_s₁])

theorem port_ne_s₀ (j : Fin r) (c : Bool) : C.port j c ≠ C.s₀ := fun h =>
  C.vtx_ne_v₀ j (by rw [← C.owner_port j c, h, C.owner_s₀])

theorem port_ne_s₁ (j : Fin r) (c : Bool) : C.port j c ≠ C.s₁ := fun h =>
  C.vtx_ne_v₁ j (by rw [← C.owner_port j c, h, C.owner_s₁])

theorem port_inj {j j' : Fin r} {c c' : Bool} (h : C.port j c = C.port j' c') :
    j = j' ∧ c = c' := by
  have hj : j = j' := C.vtx_injective (by rw [← C.owner_port j c, h, C.owner_port])
  subst hj
  exact ⟨rfl, C.port_flip j c c' h⟩

theorem other_involutive (x : Fin q) : C.other (C.other x) = x := by
  rcases C.cover x with rfl | rfl | ⟨j, c, rfl⟩
  · rw [C.other_s₀, C.other_s₀]
  · rw [C.other_s₁, C.other_s₁]
  · rw [C.other_port, C.other_port, Bool.not_not]

theorem other_mul_self : C.other * C.other = 1 :=
  Equiv.ext fun x => C.other_involutive x

theorem other_inv : C.other⁻¹ = C.other :=
  inv_eq_of_mul_eq_one_right C.other_mul_self

theorem owner_other (x : Fin q) : C.owner (C.other x) = C.owner x := by
  rcases C.cover x with rfl | rfl | ⟨j, c, rfl⟩
  · rw [C.other_s₀]
  · rw [C.other_s₁]
  · rw [C.other_port, C.owner_port, C.owner_port]

/-- Two occurrences of one vertex are equal or exchanged by `other`. -/
theorem eq_or_eq_other_of_owner_eq {x y : Fin q} (h : C.owner x = C.owner y) :
    y = x ∨ y = C.other x := by
  rcases C.cover x with rfl | rfl | ⟨j, c, rfl⟩
  · left
    rcases C.cover y with rfl | rfl | ⟨j', c', rfl⟩
    · rfl
    · exact False.elim (C.v₀_ne_v₁ (by rw [← C.owner_s₀, h, C.owner_s₁]))
    · exact False.elim (C.vtx_ne_v₀ j' (by rw [← C.owner_port j' c', ← h, C.owner_s₀]))
  · left
    rcases C.cover y with rfl | rfl | ⟨j', c', rfl⟩
    · exact False.elim (C.v₀_ne_v₁ (by rw [← C.owner_s₀, ← h, C.owner_s₁]))
    · rfl
    · exact False.elim (C.vtx_ne_v₁ j' (by rw [← C.owner_port j' c', ← h, C.owner_s₁]))
  · rcases C.cover y with rfl | rfl | ⟨j', c', rfl⟩
    · exact False.elim (C.vtx_ne_v₀ j (by rw [← C.owner_port j c, h, C.owner_s₀]))
    · exact False.elim (C.vtx_ne_v₁ j (by rw [← C.owner_port j c, h, C.owner_s₁]))
    · have hj : j' = j := C.vtx_injective (by rw [← C.owner_port j' c', ← h, C.owner_port])
      subst hj
      rw [C.other_port]
      cases c <;> cases c' <;> simp

/-- The only fixed points of `other` are the two sources. -/
theorem other_ne_self_of_ne {x : Fin q} (h₀ : x ≠ C.s₀) (h₁ : x ≠ C.s₁) : C.other x ≠ x := by
  rcases C.cover x with rfl | rfl | ⟨j, c, rfl⟩
  · exact absurd rfl h₀
  · exact absurd rfl h₁
  · rw [C.other_port]
    intro h
    have := (C.port_inj h).2
    cases c <;> simp at this

/-- The chain walk permutation: first exchange ports, then contract. -/
@[expose] def walk (σ : Equiv.Perm (Fin q)) : Equiv.Perm (Fin q) := σ * C.other

theorem walk_apply (σ : Equiv.Perm (Fin q)) (x : Fin q) : C.walk σ x = σ (C.other x) := rfl

section Walk

variable {σ : Equiv.Perm (Fin q)} (hinv : Function.Involutive σ)
include hinv

theorem contract_walk (x : Fin q) : σ (C.walk σ x) = C.other x := by
  rw [walk_apply, hinv]

theorem other_walk_pow_s₀ (n : ℕ) :
    C.other ((C.walk σ ^ n) C.s₀) = ((C.walk σ)⁻¹ ^ n) C.s₀ := by
  have hconj : C.other * C.walk σ * C.other = (C.walk σ)⁻¹ := by
    apply Equiv.ext
    intro x
    change C.other (σ (C.other (C.other x))) = (C.walk σ)⁻¹ x
    rw [C.other_involutive, Equiv.Perm.eq_inv_iff_eq, walk_apply, C.other_involutive, hinv]
  have hpow : C.other * C.walk σ ^ n * C.other = (C.walk σ)⁻¹ ^ n := by
    have h := conj_pow (a := C.other) (b := C.walk σ) (i := n)
    rw [C.other_inv] at h
    rw [← hconj]
    exact h.symm
  have h := congrArg (fun f : Equiv.Perm (Fin q) => f C.s₀) hpow
  simpa only [Equiv.Perm.mul_apply, C.other_s₀] using h

variable (hconn : (diracWickContractionGraph C.owner C.owner σ).Connected)
include hconn

/-- Connectedness forces the walk orbit of the first source to contain
every occurrence. The orbit is closed under port exchange and under the
contraction, so its vertices form a closed set of the contraction graph. -/
theorem walk_sameCycle (x : Fin q) : (C.walk σ).SameCycle C.s₀ x := by
  let g := C.walk σ
  have hother (y : Fin q) (hy : g.SameCycle C.s₀ y) : g.SameCycle C.s₀ (C.other y) := by
    obtain ⟨n, hn⟩ := hy.exists_nat_pow_eq
    rw [← hn, C.other_walk_pow_s₀ hinv n]
    exact ⟨-(n : ℤ), by rw [zpow_neg, zpow_natCast, inv_pow]⟩
  have hcontr (y : Fin q) (hy : g.SameCycle C.s₀ y) : g.SameCycle C.s₀ (σ y) := by
    have h := (Equiv.Perm.sameCycle_apply_right (f := g)).mpr (hother y hy)
    change g.SameCycle C.s₀ (σ (C.other (C.other y))) at h
    rwa [C.other_involutive] at h
  have hfiber (y z : Fin q) (hy : g.SameCycle C.s₀ y) (h : C.owner y = C.owner z) :
      g.SameCycle C.s₀ z := by
    rcases C.eq_or_eq_other_of_owner_eq h with rfl | rfl
    · exact hy
    · exact hother y hy
  let A : Set V := {v | ∃ y, C.owner y = v ∧ g.SameCycle C.s₀ y}
  have hA₀ : C.v₀ ∈ A := ⟨C.s₀, C.owner_s₀, Equiv.Perm.SameCycle.refl _ _⟩
  have hclosed (u v : V) (hu : u ∈ A)
      (huv : (diracWickContractionGraph C.owner C.owner σ).Adj u v) : v ∈ A := by
    obtain ⟨y, hy, hyc⟩ := hu
    obtain ⟨_, i, hi⟩ := huv
    rcases hi with ⟨hiu, hiv⟩ | ⟨hiv, hiu⟩
    · have hσi := hfiber y (σ i) hyc (hy.trans hiu.symm)
      refine ⟨i, hiv, ?_⟩
      have h := hcontr (σ i) hσi
      rwa [hinv] at h
    · exact ⟨σ i, hiv, hcontr i (hfiber y i hyc (hy.trans hiu.symm))⟩
  have hwalk (u v : V) (w : (diracWickContractionGraph C.owner C.owner σ).Walk u v)
      (hu : u ∈ A) : v ∈ A := by
    induction w with
    | nil => exact hu
    | cons h _ ih => exact ih (hclosed _ _ hu h)
  obtain ⟨w⟩ := hconn.preconnected C.v₀ (C.owner x)
  obtain ⟨y, hy, hyc⟩ := hwalk _ _ w hA₀
  exact hfiber y x hyc hy

/-- The walk has minimal period `q` at the first source. -/
theorem walk_minimalPeriod : Function.minimalPeriod (C.walk σ) C.s₀ = q := by
  let g := C.walk σ
  have hpos : 0 < orderOf g := orderOf_pos g
  have hper : C.s₀ ∈ Function.periodicPts g := by
    refine Function.mk_mem_periodicPts hpos ?_
    change ((g ^ orderOf g) C.s₀) = C.s₀
    rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]
  let m := Function.minimalPeriod g C.s₀
  have hm : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hper
  let F : Fin m → Fin q := fun i => (g ^ (i : ℕ)) C.s₀
  have hinj : Function.Injective F := by
    intro i j hij
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt hij)
  have hsurj : Function.Surjective F := by
    intro x
    obtain ⟨n, hn⟩ := (C.walk_sameCycle hinv hconn x).exists_nat_pow_eq
    refine ⟨⟨n % m, Nat.mod_lt n hm⟩, ?_⟩
    change g^[n % Function.minimalPeriod g C.s₀] C.s₀ = x
    rw [Function.iterate_mod_minimalPeriod_eq]
    exact hn
  have h := Fintype.card_of_bijective ⟨hinj, hsurj⟩
  simpa only [Fintype.card_fin] using h

theorem walk_pow_card : (C.walk σ ^ q) C.s₀ = C.s₀ := by
  have h := Function.iterate_minimalPeriod (f := C.walk σ) (x := C.s₀)
  rwa [C.walk_minimalPeriod hinv hconn] at h

theorem walk_pow_injOn {n n' : ℕ} (hn : n < q) (hn' : n' < q)
    (h : (C.walk σ ^ n) C.s₀ = (C.walk σ ^ n') C.s₀) : n = n' := by
  have hn₁ : n < Function.minimalPeriod (C.walk σ) C.s₀ := by
    rwa [C.walk_minimalPeriod hinv hconn]
  have hn₂ : n' < Function.minimalPeriod (C.walk σ) C.s₀ := by
    rwa [C.walk_minimalPeriod hinv hconn]
  exact Function.iterate_injOn_Iio_minimalPeriod hn₁ hn₂ h

theorem exists_walk_pow_eq (x : Fin q) : ∃ n < q, (C.walk σ ^ n) C.s₀ = x := by
  obtain ⟨n, hn⟩ := (C.walk_sameCycle hinv hconn x).exists_nat_pow_eq
  refine ⟨n % q, Nat.mod_lt n (by have := C.card; omega), ?_⟩
  have h := Function.iterate_mod_minimalPeriod_eq (f := C.walk σ) (x := C.s₀) (n := n)
  rw [C.walk_minimalPeriod hinv hconn] at h
  exact h.trans hn

/-- Exchanging ports reverses the walk. -/
theorem other_walk_pow_eq {n : ℕ} (hn : n ≤ q) :
    C.other ((C.walk σ ^ n) C.s₀) = (C.walk σ ^ (q - n)) C.s₀ := by
  rw [C.other_walk_pow_s₀ hinv n]
  let g := C.walk σ
  have h₁ : (g ^ (q - n)) ((g ^ n) ((g⁻¹ ^ n) C.s₀)) = (g ^ q) ((g⁻¹ ^ n) C.s₀) := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hn]
  have h₂ : (g ^ n) ((g⁻¹ ^ n) C.s₀) = C.s₀ := by
    rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply]
  have h₃ : (g ^ q) ((g⁻¹ ^ n) C.s₀) = (g⁻¹ ^ n) C.s₀ := by
    rw [← Equiv.Perm.mul_apply, (Commute.pow_pow (Commute.inv_right (Commute.refl g)) q n).eq,
      Equiv.Perm.mul_apply, C.walk_pow_card hinv hconn]
  rw [h₂] at h₁
  rw [h₁, h₃]

/-- The second source sits half way along the walk. -/
theorem walk_pow_half : (C.walk σ ^ (r + 1)) C.s₀ = C.s₁ := by
  have hq := C.card
  obtain ⟨k, hk, hks⟩ := C.exists_walk_pow_eq hinv hconn C.s₁
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact C.s₀_ne_s₁ (by simpa using hks)
  have hfix := C.other_walk_pow_eq hinv hconn hk.le
  rw [hks, C.other_s₁, ← hks] at hfix
  have heq := C.walk_pow_injOn hinv hconn hk (by omega) hfix
  have hk' : k = r + 1 := by omega
  rw [← hk', hks]

theorem walk_pow_ne_s₀ {n : ℕ} (h₁ : 1 ≤ n) (h₂ : n < q) : (C.walk σ ^ n) C.s₀ ≠ C.s₀ := by
  intro h
  have := C.walk_pow_injOn hinv hconn h₂ (n' := 0) (by have := C.card; omega)
    (by simpa using h)
  omega

theorem walk_pow_ne_s₁ {n : ℕ} (h₂ : n < q) (hn : n ≠ r + 1) : (C.walk σ ^ n) C.s₀ ≠ C.s₁ := by
  intro h
  rw [← C.walk_pow_half hinv hconn] at h
  exact hn (C.walk_pow_injOn hinv hconn h₂ (by have := C.card; omega) h)

/-- The first `r` steps of the walk are interaction ports. -/
theorem walk_pow_isPort {n : ℕ} (h₁ : 1 ≤ n) (h₂ : n ≤ r) :
    ∃ j c, (C.walk σ ^ n) C.s₀ = C.port j c := by
  have hq := C.card
  rcases C.cover ((C.walk σ ^ n) C.s₀) with h | h | h
  · exact False.elim (C.walk_pow_ne_s₀ hinv hconn h₁ (by omega) h)
  · exact False.elim (C.walk_pow_ne_s₁ hinv hconn (by omega) (by omega) h)
  · exact h

/-- The first `r` steps visit distinct interaction vertices. -/
theorem walk_pow_owner_injOn {n n' : ℕ} (h₁ : 1 ≤ n) (h₂ : n ≤ r) (h₁' : 1 ≤ n') (h₂' : n' ≤ r)
    (h : C.owner ((C.walk σ ^ n) C.s₀) = C.owner ((C.walk σ ^ n') C.s₀)) : n = n' := by
  have hq := C.card
  rcases C.eq_or_eq_other_of_owner_eq h with h | h
  · exact (C.walk_pow_injOn hinv hconn (by omega) (by omega) h).symm
  · rw [C.other_walk_pow_eq hinv hconn (by omega)] at h
    have := C.walk_pow_injOn hinv hconn (by omega) (by omega) h
    omega

end Walk

end TwoSourceChainPorts

end TiltedIsing.Impl.RG
