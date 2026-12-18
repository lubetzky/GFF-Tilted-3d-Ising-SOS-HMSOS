-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgePairedChain
import Mathlib.Tactic

/-! # The ordered chain in the two-source polarized coefficient

§5.7.2 [`sec:height-covariance`]; §5.7.3 [`sec:height-gaussianity`]. The full two-source polarized
coefficient of the finite torus reference model, at interaction order `r`,
is the alternating chain of bubbles plus the transfer-summed non-paired
remainder. The factor `1/r!` of the exponential is cancelled exactly by the
`r!` orderings of the interaction vertices along the chain.
-/

public section

open Classical

namespace TiltedIsing.Impl.RG

namespace TwoSourceChainPorts

variable {r : ℕ} (degree : Fin 2 ⊕ₗ Fin r → ℕ)
  (hs : ∀ i, degree (Sum.inl i) = 1) (hi : ∀ j, degree (Sum.inr j) = 2)

/-- The occurrence of source `x`. -/
@[expose] def encSrc (x : Fin 2) : Σ v, Fin (degree v) :=
  ⟨Sum.inl x, ⟨0, by have := hs x; omega⟩⟩

/-- Port `c` of interaction `j`: the first occurrence for `true`. -/
@[expose] def encPrt (j : Fin r) (c : Bool) : Σ v, Fin (degree v) :=
  ⟨Sum.inr j, ⟨if c then 0 else 1, by have := hi j; split_ifs <;> omega⟩⟩

/-- Reversal of each occurrence block. -/
@[expose] def encFlip : Equiv.Perm (Σ v, Fin (degree v)) :=
  Equiv.sigmaCongrRight fun _ => Fin.revPerm

include hs in
theorem encSrc_eq (x : Fin 2) (k : Fin (degree (Sum.inl x))) :
    (⟨Sum.inl x, k⟩ : Σ v, Fin (degree v)) = encSrc degree hs x := by
  have hk : k.val = 0 := by have := k.isLt; have := hs x; omega
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hk))

include hi in
theorem encPrt_exists (j : Fin r) (k : Fin (degree (Sum.inr j))) :
    ∃ c, (⟨Sum.inr j, k⟩ : Σ v, Fin (degree v)) = encPrt degree hi j c := by
  have hk := k.isLt
  have h2 := hi j
  by_cases h : k.val = 0
  · exact ⟨true, Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [encPrt, h])))⟩
  · exact ⟨false, Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [encPrt]; omega)))⟩

theorem encPrt_inj (j : Fin r) (c c' : Bool)
    (h : encPrt degree hi j c = encPrt degree hi j c') : c = c' := by
  have h2 := (Sigma.mk.inj_iff.mp h).2
  have h3 := congrArg Fin.val (eq_of_heq h2)
  cases c <;> cases c' <;> simp_all [encPrt]

theorem encCover (σ : Σ v, Fin (degree v)) :
    σ = encSrc degree hs 0 ∨ σ = encSrc degree hs 1 ∨ ∃ j c, σ = encPrt degree hi j c := by
  obtain ⟨v, k⟩ := σ
  change Fin 2 ⊕ Fin r at v
  cases v with
  | inl x =>
    have h := encSrc_eq degree hs x k
    fin_cases x
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  | inr j =>
    obtain ⟨c, h⟩ := encPrt_exists degree hi j k
    exact Or.inr (Or.inr ⟨j, c, h⟩)

include hs in
theorem encFlip_src (x : Fin 2) : encFlip degree (encSrc degree hs x) = encSrc degree hs x := by
  refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
  change (Fin.rev (⟨0, _⟩ : Fin (degree (Sum.inl x)))).val = 0
  rw [Fin.val_rev]
  have := hs x
  omega

include hi in
theorem encFlip_prt (j : Fin r) (c : Bool) :
    encFlip degree (encPrt degree hi j c) = encPrt degree hi j (!c) := by
  refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
  change (Fin.rev (⟨if c then 0 else 1, _⟩ : Fin (degree (Sum.inr j)))).val =
    (if !c then 0 else 1)
  rw [Fin.val_rev]
  have := hi j
  cases c <;> simp <;> omega

include hs hi in
theorem enc_card {q : ℕ} (e : (Σ v, Fin (degree v)) ≃ Fin q) : q = 2 * r + 2 := by
  let f : Fin 2 ⊕ (Fin r × Bool) → Fin q :=
    Sum.elim (fun x => e (encSrc degree hs x)) (fun jc => e (encPrt degree hi jc.1 jc.2))
  have hf : Function.Bijective f := by
    constructor
    · intro u w h
      rcases u with x | ⟨j, c⟩ <;> rcases w with x' | ⟨j', c'⟩ <;>
        simp only [f, Sum.elim_inl, Sum.elim_inr] at h <;> have h' := e.injective h
      · have := (Sigma.mk.inj_iff.mp h').1
        rw [Sum.inl_injective this]
      · exact absurd (Sigma.mk.inj_iff.mp h').1 Sum.inl_ne_inr
      · exact absurd (Sigma.mk.inj_iff.mp h').1 Sum.inr_ne_inl
      · have h1 : j = j' := Sum.inr_injective (Sigma.mk.inj_iff.mp h').1
        subst h1
        rw [encPrt_inj degree hi j c c' h']
    · intro x
      rcases encCover degree hs hi (e.symm x) with h | h | ⟨j, c, h⟩
      · exact ⟨Sum.inl 0, by simp [f, ← h]⟩
      · exact ⟨Sum.inl 1, by simp [f, ← h]⟩
      · exact ⟨Sum.inr (j, c), by simp [f, ← h]⟩
  have := Fintype.card_of_bijective hf
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at this
  omega

/-- The chain ports of an occurrence encoding with one occurrence per source
and two per interaction. Port `true` is the first occurrence of an
interaction; port exchange is the reversal of each occurrence block. -/
@[expose] noncomputable def ofEquiv {q : ℕ} (e : (Σ v, Fin (degree v)) ≃ Fin q) :
    TwoSourceChainPorts (Fin 2 ⊕ₗ Fin r) q r where
  owner i := (e.symm i).1
  s₀ := e (encSrc degree hs 0)
  s₁ := e (encSrc degree hs 1)
  port j c := e (encPrt degree hi j c)
  v₀ := Sum.inl 0
  v₁ := Sum.inl 1
  vtx j := Sum.inr j
  other := e.symm.trans ((encFlip degree).trans e)
  owner_s₀ := by rw [Equiv.symm_apply_apply]; rfl
  owner_s₁ := by rw [Equiv.symm_apply_apply]; rfl
  owner_port j c := by rw [Equiv.symm_apply_apply]; rfl
  v₀_ne_v₁ := fun h => absurd (Sum.inl_injective h) (by decide)
  vtx_ne_v₀ := fun _ => Sum.inr_ne_inl
  vtx_ne_v₁ := fun _ => Sum.inr_ne_inl
  vtx_injective := fun j j' h => Sum.inr_injective h
  port_flip := fun j c c' h => encPrt_inj degree hi j c c' (e.injective h)
  cover := by
    intro x
    rcases encCover degree hs hi (e.symm x) with h | h | ⟨j, c, h⟩
    · exact Or.inl (by rw [← h, Equiv.apply_symm_apply])
    · exact Or.inr (Or.inl (by rw [← h, Equiv.apply_symm_apply]))
    · exact Or.inr (Or.inr ⟨j, c, by rw [← h, Equiv.apply_symm_apply]⟩)
  vertex_cover := by
    intro v
    change Fin 2 ⊕ Fin r at v
    cases v with
    | inl x =>
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    | inr j => exact Or.inr (Or.inr ⟨j, rfl⟩)
  other_s₀ := by
    change e (encFlip degree (e.symm (e (encSrc degree hs 0)))) = _
    rw [Equiv.symm_apply_apply, encFlip_src]
  other_s₁ := by
    change e (encFlip degree (e.symm (e (encSrc degree hs 1)))) = _
    rw [Equiv.symm_apply_apply, encFlip_src]
  other_port j c := by
    change e (encFlip degree (e.symm (e (encPrt degree hi j c)))) = _
    rw [Equiv.symm_apply_apply, encFlip_prt]
  card := enc_card degree hs hi e

include hs hi in
/-- The transfer-summed paired weight of a two-source occurrence encoding
with one occurrence per source and two per interaction. The interaction
ports carry chirality `true` first and transfers `t` and `-t`. -/
theorem pairedWickWeight_transferSum_eq_chain_of_encoding
    (L : ℝ) (hL : 0 < L) (N : ℕ) (vHat : (ℤ × ℤ) → ℂ) (k₀ k₁ : ℤ × ℤ)
    (hv : vHat (-k₀) = vHat k₀) {q : ℕ} (e : (Σ v, Fin (degree v)) ≃ Fin q)
    (χd : (v : Fin 2 ⊕ₗ Fin r) → Fin (degree v) → Bool)
    (pd : (Fin r → ℤ × ℤ) → (v : Fin 2 ⊕ₗ Fin r) → Fin (degree v) → ℤ × ℤ) (a b : Bool)
    (hχ₀ : ∀ k, χd (Sum.inl 0) k = a) (hχ₁ : ∀ k, χd (Sum.inl 1) k = b)
    (hχi : ∀ j k, χd (Sum.inr j) k = decide (k.val = 0))
    (hp₀ : ∀ t k, pd t (Sum.inl 0) k = k₀) (hp₁ : ∀ t k, pd t (Sum.inl 1) k = k₁)
    (hpi : ∀ t j k, pd t (Sum.inr j) k = if k.val = 0 then t j else -t j) :
    (∑ t : Fin r → {p // p ∈ referenceDensityTorusDifferenceSet L hL N},
        (∏ j, (L : ℂ)^2 * vHat (t j).val) *
        referenceDensityTorusPairedWickWeight L hL N (fun i => (e.symm i).1)
          (fun i => χd (e.symm i).1 (e.symm i).2)
          (fun i => pd (fun j => (t j).val) (e.symm i).1 (e.symm i).2)) =
      (r.factorial : ℂ) * (if k₀ + k₁ = 0 then
        referenceDensityAlternatingChain
          (fun ω => -(((L : ℂ)^2)⁻¹ * referenceDensityTorusBubble L hL N ω k₀))
          ((L : ℂ)^2 * vHat k₀) r a b else 0) := by
  let C := ofEquiv degree hs hi e
  have hχ : ∀ j c, (fun i => χd (e.symm i).1 (e.symm i).2) (C.port j c) = c := by
    intro j c
    change χd (e.symm (e (encPrt degree hi j c))).1 (e.symm (e (encPrt degree hi j c))).2 = c
    rw [Equiv.symm_apply_apply]
    simp only [encPrt, hχi]
    cases c <;> simp
  have hs₀ : χd (e.symm C.s₀).1 (e.symm C.s₀).2 = a := by
    change χd (e.symm (e (encSrc degree hs 0))).1 (e.symm (e (encSrc degree hs 0))).2 = a
    rw [Equiv.symm_apply_apply]
    exact hχ₀ _
  have hs₁ : χd (e.symm C.s₁).1 (e.symm C.s₁).2 = b := by
    change χd (e.symm (e (encSrc degree hs 1))).1 (e.symm (e (encSrc degree hs 1))).2 = b
    rw [Equiv.symm_apply_apply]
    exact hχ₁ _
  have h := C.pairedWickWeight_transferSum_eq_chain L hL N vHat k₀ k₁ hv
    (fun i => χd (e.symm i).1 (e.symm i).2) hχ
    (fun t i => pd t (e.symm i).1 (e.symm i).2)
    (fun t => by
      change pd t (e.symm (e (encSrc degree hs 0))).1 (e.symm (e (encSrc degree hs 0))).2 = k₀
      rw [Equiv.symm_apply_apply]
      exact hp₀ t _)
    (fun t => by
      change pd t (e.symm (e (encSrc degree hs 1))).1 (e.symm (e (encSrc degree hs 1))).2 = k₁
      rw [Equiv.symm_apply_apply]
      exact hp₁ t _)
    (fun t j c => by
      change pd t (e.symm (e (encPrt degree hi j c))).1 (e.symm (e (encPrt degree hi j c))).2 = _
      rw [Equiv.symm_apply_apply]
      simp only [encPrt, hpi]
      cases c <;> simp)
  simp only [hs₀, hs₁] at h
  exact h

/-- Chirality labels of the two-source occurrence encoding. -/
@[expose] def twoSourceChirality (a b : Bool) (v : Fin 2 ⊕ₗ Fin r) (k : Fin (degree v)) : Bool :=
  Sum.elim (fun x : Fin 2 => if x = 0 then a else b) (fun _ => decide (k.val = 0)) (ofLex v)

/-- Transfer labels of the two-source occurrence encoding. -/
@[expose] def twoSourceTransfer (k₀ k₁ : ℤ × ℤ) (t : Fin r → ℤ × ℤ) (v : Fin 2 ⊕ₗ Fin r)
    (k : Fin (degree v)) : ℤ × ℤ :=
  Sum.elim (fun x : Fin 2 => if x = 0 then k₀ else k₁)
    (fun j => if k.val = 0 then t j else -t j) (ofLex v)

include hs hi in
/-- Regroup the full two-source polarized sum into the paired chain and the
non-paired remainder. The source components carry one unit term each; the
interaction components range over the retained differences. -/
theorem twoSourceGroupedSum_eq (L : ℝ) (hL : 0 < L) (N : ℕ) (vHat : (ℤ × ℤ) → ℂ)
    (k₀ k₁ : ℤ × ℤ) (hv : vHat (-k₀) = vHat k₀) (a₀ b₀ : Bool)
    {A : Fin 2 ⊕ₗ Fin r → Type*} (hA : ∀ i, Fintype (A i))
    (S : Finset ((i : Fin 2 ⊕ₗ Fin r) → A i)) (hS : ∀ a, a ∈ S)
    (hsub : ∀ x, Subsingleton (A (Sum.inl x))) (hne : ∀ x, Nonempty (A (Sum.inl x)))
    (val : ∀ j, A (Sum.inr j) ≃ {p // p ∈ referenceDensityTorusDifferenceSet L hL N})
    (c : (i : Fin 2 ⊕ₗ Fin r) → A i → ℂ) (hc₀ : ∀ x y, c (Sum.inl x) y = 1)
    (hci : ∀ j y, c (Sum.inr j) y = (L : ℂ)^2 * vHat (val j y).val)
    (χ : ((i : Fin 2 ⊕ₗ Fin r) → A i) → (v : Fin 2 ⊕ₗ Fin r) → Fin (degree v) → Bool)
    (hχ : ∀ a v k, χ a v k = twoSourceChirality degree a₀ b₀ v k)
    (p : ((i : Fin 2 ⊕ₗ Fin r) → A i) → (v : Fin 2 ⊕ₗ Fin r) → Fin (degree v) → ℤ × ℤ)
    (hp : ∀ a v k, p a v k =
      twoSourceTransfer degree k₀ k₁ (fun j => (val j (a (Sum.inr j))).val) v k) :
    let e := Fintype.equivFin (Σ v, Fin (degree v))
    (∑ a ∈ S, (∏ i, c i (a i)) *
        referenceDensityTorusGroupedWickWeight L hL N degree (χ a) (p a)) =
      (referenceDensityPairedOccurrenceFamily (fun i => (e.symm i).1)).wickSign *
        ((r.factorial : ℂ) * (if k₀ + k₁ = 0 then
            referenceDensityAlternatingChain
              (fun ω => -(((L : ℂ)^2)⁻¹ * referenceDensityTorusBubble L hL N ω k₀))
              ((L : ℂ)^2 * vHat k₀) r a₀ b₀ else 0) +
          ∑ t : Fin r → {p // p ∈ referenceDensityTorusDifferenceSet L hL N},
            (∏ j, (L : ℂ)^2 * vHat (t j).val) *
              referenceDensityTorusNonPairedWickWeight L hL N (fun i => (e.symm i).1)
                (fun i => twoSourceChirality degree a₀ b₀ (e.symm i).1 (e.symm i).2)
                (fun i => twoSourceTransfer degree k₀ k₁ (fun j => (t j).val)
                  (e.symm i).1 (e.symm i).2)) := by
  intro e
  have hSu : S = Finset.univ := Finset.eq_univ_of_forall hS
  subst hSu
  let DS := referenceDensityTorusDifferenceSet L hL N
  let sign := (referenceDensityPairedOccurrenceFamily (fun i => (e.symm i).1)).wickSign
  let G (t : Fin r → {p // p ∈ DS}) : ℂ := (∏ j, (L : ℂ)^2 * vHat (t j).val) *
    (sign * (referenceDensityTorusPairedWickWeight L hL N (fun i => (e.symm i).1)
        (fun i => twoSourceChirality degree a₀ b₀ (e.symm i).1 (e.symm i).2)
        (fun i => twoSourceTransfer degree k₀ k₁ (fun j => (t j).val) (e.symm i).1 (e.symm i).2) +
      referenceDensityTorusNonPairedWickWeight L hL N (fun i => (e.symm i).1)
        (fun i => twoSourceChirality degree a₀ b₀ (e.symm i).1 (e.symm i).2)
        (fun i => twoSourceTransfer degree k₀ k₁ (fun j => (t j).val) (e.symm i).1 (e.symm i).2)))
  let restrict (a : (i : Fin 2 ⊕ₗ Fin r) → A i) : Fin r → {p // p ∈ DS} :=
    fun j => val j (a (Sum.inr j))
  have hterm (a : (i : Fin 2 ⊕ₗ Fin r) → A i) :
      (∏ i, c i (a i)) * referenceDensityTorusGroupedWickWeight L hL N degree (χ a) (p a) =
        G (restrict a) := by
    rw [referenceDensityTorusGroupedWickWeight_eq_paired_add_nonPaired]
    have hprod : (∏ i, c i (a i)) = ∏ j, (L : ℂ)^2 * vHat (restrict a j).val := by
      change (∏ i : Fin 2 ⊕ Fin r, c (toLex i) (a (toLex i))) = _
      rw [Fintype.prod_sum_type]
      have h1 : (∏ x : Fin 2, c (toLex (Sum.inl x)) (a (toLex (Sum.inl x)))) = 1 :=
        Finset.prod_eq_one (fun x _ => hc₀ x _)
      rw [h1, one_mul]
      exact Finset.prod_congr rfl fun j _ => hci j _
    rw [hprod]
    simp only [hχ, hp]
    rfl
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  have hbij : Function.Bijective restrict := by
    constructor
    · intro a a' h
      funext i
      change Fin 2 ⊕ Fin r at i
      cases i with
      | inl x => exact (hsub x).elim _ _
      | inr j => exact (val j).injective (congrFun h j)
    · intro t
      refine ⟨fun i => @Sum.rec (Fin 2) (Fin r) (fun i => A (toLex i))
        (fun x => (hne x).some) (fun j => (val j).symm (t j)) (ofLex i), ?_⟩
      funext j
      exact (val j).apply_symm_apply (t j)
  rw [Fintype.sum_bijective restrict hbij _ G (fun _ => rfl)]
  have hpaired := pairedWickWeight_transferSum_eq_chain_of_encoding degree hs hi L hL N vHat
    k₀ k₁ hv e (twoSourceChirality degree a₀ b₀) (twoSourceTransfer degree k₀ k₁) a₀ b₀
    (fun k => rfl) (fun k => rfl) (fun j k => rfl) (fun t k => rfl) (fun t k => rfl)
    (fun t j k => rfl)
  simp only [G, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [← hpaired, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring

end TwoSourceChainPorts

end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.RG

/-- The two-source polarized coefficient in the paired-chain plus
remainder form, from any regrouped expansion of it that uses a two-source
occurrence encoding. -/
theorem referenceDensityTorusPolarizedCoefficient_twoSource_of_grouped
    (L : ℝ) (hL : 0 < L) (vHat : (ℤ × ℤ) → ℂ) (r : ℕ) (a b : Bool)
    (k₀ k₁ : ℤ × ℤ) (hv : vHat (-k₀) = vHat k₀)
    (degree : Fin 2 ⊕ₗ Fin r → ℕ)
    {A : ℕ → Fin 2 ⊕ₗ Fin r → Type} {S : ∀ N, Finset ((i : Fin 2 ⊕ₗ Fin r) → A N i)}
    {c : ∀ N (i : Fin 2 ⊕ₗ Fin r), A N i → ℂ}
    {χ : ∀ N, ((i : Fin 2 ⊕ₗ Fin r) → A N i) → (v : Fin 2 ⊕ₗ Fin r) → Fin (degree v) → Bool}
    {p : ∀ N, ((i : Fin 2 ⊕ₗ Fin r) → A N i) → (v : Fin 2 ⊕ₗ Fin r) → Fin (degree v) → ℤ × ℤ}
    (hgroup : ∀ N, referenceDensityTorusPolarizedCoefficient L hL N vHat
        (fun i : Fin 2 => if i = 0 then {⟨a, k₀, 1⟩} else {⟨b, k₁, 1⟩}) r =
      (r.factorial : ℂ)⁻¹ * ∑ x ∈ S N, (∏ i, c N i (x i)) *
        referenceDensityTorusGroupedWickWeight L hL N degree (χ N x) (p N x))
    (hs : ∀ x, degree (Sum.inl x) = 1) (hi : ∀ j, degree (Sum.inr j) = 2)
    (hA : ∀ N i, Fintype (A N i)) (hS : ∀ N x, x ∈ S N)
    (hsub : ∀ N x, Subsingleton (A N (Sum.inl x))) (hne : ∀ N x, Nonempty (A N (Sum.inl x)))
    (val : ∀ N j, A N (Sum.inr j) ≃ {p // p ∈ referenceDensityTorusDifferenceSet L hL N})
    (hc₀ : ∀ N x y, c N (Sum.inl x) y = 1)
    (hci : ∀ N j y, c N (Sum.inr j) y = (L : ℂ)^2 * vHat (val N j y).val)
    (hχ : ∀ N x v k, χ N x v k = TwoSourceChainPorts.twoSourceChirality degree a b v k)
    (hp : ∀ N x v k, p N x v k = TwoSourceChainPorts.twoSourceTransfer degree k₀ k₁
      (fun j => (val N j (x (Sum.inr j))).val) v k) (N : ℕ) :
    referenceDensityTorusPolarizedCoefficient L hL N vHat
        (fun i : Fin 2 => if i = 0 then {⟨a, k₀, 1⟩} else {⟨b, k₁, 1⟩}) r =
      (referenceDensityPairedOccurrenceFamily
          (fun i => ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1)).wickSign *
        ((if k₀ + k₁ = 0 then
            referenceDensityAlternatingChain
              (fun ω => -(((L : ℂ)^2)⁻¹ * referenceDensityTorusBubble L hL N ω k₀))
              ((L : ℂ)^2 * vHat k₀) r a b else 0) +
          (r.factorial : ℂ)⁻¹ *
            ∑ t : Fin r → {p // p ∈ referenceDensityTorusDifferenceSet L hL N},
              (∏ j, (L : ℂ)^2 * vHat (t j).val) *
                referenceDensityTorusNonPairedWickWeight L hL N
                  (fun i => ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1)
                  (fun i => TwoSourceChainPorts.twoSourceChirality degree a b
                    ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1
                    ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).2)
                  (fun i => TwoSourceChainPorts.twoSourceTransfer degree k₀ k₁
                    (fun j => (t j).val)
                    ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1
                    ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).2)) := by
  have hfac : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  rw [hgroup N, TwoSourceChainPorts.twoSourceGroupedSum_eq degree hs hi L hL N vHat k₀ k₁ hv a b
    (hA N) (S N) (hS N) (hsub N) (hne N) (val N) (c N) (hc₀ N) (hci N) (χ N) (hχ N) (p N) (hp N)]
  field_simp

/-- The two-source polarized coefficient at interaction order `r` is the
ordered chain plus the transfer-summed non-paired remainder, with the
fixed Wick sign of the occurrence encoding. The factor `1/r!` of the
exponential is cancelled by the `r!` orderings of the chain. The encoding
has one occurrence per source and two per interaction. -/
theorem referenceDensityTorusPolarizedCoefficient_twoSource_eq_chain_add_nonPaired
    (L : ℝ) (hL : 0 < L) (vHat : (ℤ × ℤ) → ℂ) (r : ℕ) (a b : Bool)
    (k₀ k₁ : ℤ × ℤ) (hv : vHat (-k₀) = vHat k₀) :
    ∃ degree : Fin 2 ⊕ₗ Fin r → ℕ, (∀ x, degree (Sum.inl x) = 1) ∧
      (∀ j, degree (Sum.inr j) = 2) ∧ ∀ N : ℕ,
      referenceDensityTorusPolarizedCoefficient L hL N vHat
          (fun i : Fin 2 => if i = 0 then {⟨a, k₀, 1⟩} else {⟨b, k₁, 1⟩}) r =
        (referenceDensityPairedOccurrenceFamily
            (fun i => ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1)).wickSign *
          ((if k₀ + k₁ = 0 then
              referenceDensityAlternatingChain
                (fun ω => -(((L : ℂ)^2)⁻¹ * referenceDensityTorusBubble L hL N ω k₀))
                ((L : ℂ)^2 * vHat k₀) r a b else 0) +
            (r.factorial : ℂ)⁻¹ *
              ∑ t : Fin r → {p // p ∈ referenceDensityTorusDifferenceSet L hL N},
                (∏ j, (L : ℂ)^2 * vHat (t j).val) *
                  referenceDensityTorusNonPairedWickWeight L hL N
                    (fun i => ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1)
                    (fun i => TwoSourceChainPorts.twoSourceChirality degree a b
                      ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1
                      ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).2)
                    (fun i => TwoSourceChainPorts.twoSourceTransfer degree k₀ k₁
                      (fun j => (t j).val)
                      ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1
                      ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).2)) := by
  let J : Fin 2 → ReferenceDensityTorusSource :=
    fun i => if i = 0 then {⟨a, k₀, 1⟩} else {⟨b, k₁, 1⟩}
  have hsrc (x : Fin 2) (y : ReferenceDensityTorusSourceTerm) (hy : y ∈ J x) :
      y = if x = 0 then ⟨a, k₀, 1⟩ else ⟨b, k₁, 1⟩ := by
    change y ∈ (if x = 0 then ({⟨a, k₀, 1⟩} : ReferenceDensityTorusSource) else {⟨b, k₁, 1⟩})
      at hy
    split_ifs at hy ⊢ <;> exact Finset.mem_singleton.mp hy
  exact ⟨_, by intro _; rfl, by intro _; rfl,
    referenceDensityTorusPolarizedCoefficient_twoSource_of_grouped L hL vHat r a b k₀ k₁ hv _
      (fun N => referenceDensityTorusPolarizedCoefficient_eq_grouped L hL N vHat
        (by norm_num) J r)
      (by intro _; rfl) (by intro _; rfl)
      (by
        intro N i
        change Fin 2 ⊕ Fin r at i
        cases i with
        | inl j => exact inferInstanceAs (Fintype {s // s ∈ J j})
        | inr _ =>
          exact inferInstanceAs (Fintype {p // p ∈ referenceDensityTorusDifferenceSet L hL N}))
      (by intro N x; simp)
      (by
        intro N x
        refine ⟨fun u w => Subtype.ext ?_⟩
        exact (hsrc x _ u.property).trans (hsrc x _ w.property).symm)
      (by
        intro N x
        refine ⟨⟨if x = 0 then ⟨a, k₀, 1⟩ else ⟨b, k₁, 1⟩, ?_⟩⟩
        change _ ∈ (if x = 0 then ({⟨a, k₀, 1⟩} : ReferenceDensityTorusSource) else {⟨b, k₁, 1⟩})
        split_ifs <;> simp)
      (fun N j => Equiv.refl _)
      (by
        intro N x y
        change y.val.coefficient = 1
        rw [hsrc x _ y.property]
        split_ifs <;> rfl)
      (by intro N j y; rfl)
      (by
        intro N x v k
        change Fin 2 ⊕ Fin r at v
        cases v with
        | inl j =>
          change (x (Sum.inl j)).val.chirality = if j = 0 then a else b
          rw [hsrc j _ (x (Sum.inl j)).property]
          split_ifs <;> rfl
        | inr j => rfl)
      (by
        intro N x v k
        change Fin 2 ⊕ Fin r at v
        cases v with
        | inl j =>
          change (x (Sum.inl j)).val.momentum = if j = 0 then k₀ else k₁
          rw [hsrc j _ (x (Sum.inl j)).property]
          split_ifs <;> rfl
        | inr j => rfl)⟩

end TiltedIsing.Impl.RG
