-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardPairedChain
public import TiltedIsing.Impl.RG.ReferenceLatticePolarizedCoefficient
public import TiltedIsing.Impl.RG.SharpTwoEdgePolarizedChain
import Mathlib.Tactic

/-! # Connected two-source coefficients on the general-lattice Ward carrier -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

namespace TwoSourceChainPorts

variable {r : ℕ} (degree : Fin 2 ⊕ₗ Fin r → ℕ)
  (hs : ∀ x, degree (Sum.inl x) = 1) (hi : ∀ j, degree (Sum.inr j) = 2)

include hs hi in
/-- The transfer-summed paired weight of a two-source occurrence encoding
with one occurrence per source and two per interaction. The interaction
ports carry chirality `true` first and transfers `t` and `-t`. -/
theorem lattice_pairedWickWeight_transferSum_eq_chain_of_encoding
    (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (vHat : (ℤ × ℤ) → ℂ) (k₀ k₁ : ℤ × ℤ)
    (hv : vHat (-k₀) = vHat k₀) {q : ℕ} (e : (Σ v, Fin (degree v)) ≃ Fin q)
    (χd : (v : Fin 2 ⊕ₗ Fin r) → Fin (degree v) → Bool)
    (pd : (Fin r → ℤ × ℤ) → (v : Fin 2 ⊕ₗ Fin r) → Fin (degree v) → ℤ × ℤ) (a b : Bool)
    (hχ₀ : ∀ k, χd (Sum.inl 0) k = a) (hχ₁ : ∀ k, χd (Sum.inl 1) k = b)
    (hχi : ∀ j k, χd (Sum.inr j) k = decide (k.val = 0))
    (hp₀ : ∀ t k, pd t (Sum.inl 0) k = k₀) (hp₁ : ∀ t k, pd t (Sum.inl 1) k = k₁)
    (hpi : ∀ t j k, pd t (Sum.inr j) k = if k.val = 0 then t j else -t j) :
    (∑ t : Fin r → {p // p ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum profile B hB N)},
        (∏ j, (referenceLatticeDatum profile B hB N).volume * vHat (t j).val) *
        referenceLatticeTorusPairedWickWeight profile B hB N (fun i => (e.symm i).1)
          (fun i => χd (e.symm i).1 (e.symm i).2)
          (fun i => pd (fun j => (t j).val) (e.symm i).1 (e.symm i).2)) =
      (r.factorial : ℂ) * (if k₀ + k₁ = 0 then
        referenceDensityAlternatingChain
          (fun ω => -(((referenceLatticeDatum profile B hB N).volume)⁻¹ * referenceLatticeTorusBubble profile B hB N ω k₀))
          ((referenceLatticeDatum profile B hB N).volume * vHat k₀) r a b else 0) := by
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
  have h := C.lattice_pairedWickWeight_transferSum_eq_chain profile B hB N vHat k₀ k₁ hv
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

include hs hi in
/-- Regroup the full two-source polarized sum into the paired chain and the
non-paired remainder. The source components carry one unit term each; the
interaction components range over the retained differences. -/
theorem lattice_twoSourceGroupedSum_eq (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (vHat : (ℤ × ℤ) → ℂ)
    (k₀ k₁ : ℤ × ℤ) (hv : vHat (-k₀) = vHat k₀) (a₀ b₀ : Bool)
    {A : Fin 2 ⊕ₗ Fin r → Type*} (hA : ∀ i, Fintype (A i))
    (S : Finset ((i : Fin 2 ⊕ₗ Fin r) → A i)) (hS : ∀ a, a ∈ S)
    (hsub : ∀ x, Subsingleton (A (Sum.inl x))) (hne : ∀ x, Nonempty (A (Sum.inl x)))
    (val : ∀ j, A (Sum.inr j) ≃ {p // p ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum profile B hB N)})
    (c : (i : Fin 2 ⊕ₗ Fin r) → A i → ℂ) (hc₀ : ∀ x y, c (Sum.inl x) y = 1)
    (hci : ∀ j y, c (Sum.inr j) y = (referenceLatticeDatum profile B hB N).volume * vHat (val j y).val)
    (χ : ((i : Fin 2 ⊕ₗ Fin r) → A i) → (v : Fin 2 ⊕ₗ Fin r) → Fin (degree v) → Bool)
    (hχ : ∀ a v k, χ a v k = twoSourceChirality degree a₀ b₀ v k)
    (p : ((i : Fin 2 ⊕ₗ Fin r) → A i) → (v : Fin 2 ⊕ₗ Fin r) → Fin (degree v) → ℤ × ℤ)
    (hp : ∀ a v k, p a v k =
      twoSourceTransfer degree k₀ k₁ (fun j => (val j (a (Sum.inr j))).val) v k) :
    let e := Fintype.equivFin (Σ v, Fin (degree v))
    (∑ a ∈ S, (∏ i, c i (a i)) *
        referenceLatticeCarrierGroupedWickWeight (referenceLatticeDatum profile B hB N) degree (χ a) (p a)) =
      (referenceDensityPairedOccurrenceFamily (fun i => (e.symm i).1)).wickSign *
        ((r.factorial : ℂ) * (if k₀ + k₁ = 0 then
            referenceDensityAlternatingChain
              (fun ω => -(((referenceLatticeDatum profile B hB N).volume)⁻¹ * referenceLatticeTorusBubble profile B hB N ω k₀))
              ((referenceLatticeDatum profile B hB N).volume * vHat k₀) r a₀ b₀ else 0) +
          ∑ t : Fin r → {p // p ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum profile B hB N)},
            (∏ j, (referenceLatticeDatum profile B hB N).volume * vHat (t j).val) *
              referenceLatticeTorusNonPairedWickWeight profile B hB N (fun i => (e.symm i).1)
                (fun i => twoSourceChirality degree a₀ b₀ (e.symm i).1 (e.symm i).2)
                (fun i => twoSourceTransfer degree k₀ k₁ (fun j => (t j).val)
                  (e.symm i).1 (e.symm i).2)) := by
  intro e
  have hSu : S = Finset.univ := Finset.eq_univ_of_forall hS
  subst hSu
  let DS := referenceLatticeCarrierDifferenceSet (referenceLatticeDatum profile B hB N)
  let sign := (referenceDensityPairedOccurrenceFamily (fun i => (e.symm i).1)).wickSign
  let G (t : Fin r → {p // p ∈ DS}) : ℂ := (∏ j, (referenceLatticeDatum profile B hB N).volume * vHat (t j).val) *
    (sign * (referenceLatticeTorusPairedWickWeight profile B hB N (fun i => (e.symm i).1)
        (fun i => twoSourceChirality degree a₀ b₀ (e.symm i).1 (e.symm i).2)
        (fun i => twoSourceTransfer degree k₀ k₁ (fun j => (t j).val) (e.symm i).1 (e.symm i).2) +
      referenceLatticeTorusNonPairedWickWeight profile B hB N (fun i => (e.symm i).1)
        (fun i => twoSourceChirality degree a₀ b₀ (e.symm i).1 (e.symm i).2)
        (fun i => twoSourceTransfer degree k₀ k₁ (fun j => (t j).val) (e.symm i).1 (e.symm i).2)))
  let restrict (a : (i : Fin 2 ⊕ₗ Fin r) → A i) : Fin r → {p // p ∈ DS} :=
    fun j => val j (a (Sum.inr j))
  have hterm (a : (i : Fin 2 ⊕ₗ Fin r) → A i) :
      (∏ i, c i (a i)) * referenceLatticeCarrierGroupedWickWeight (referenceLatticeDatum profile B hB N) degree (χ a) (p a) =
        G (restrict a) := by
    rw [referenceLatticeCarrierGroupedWickWeight_eq_paired_add_nonPaired]
    have hprod : (∏ i, c i (a i)) = ∏ j, (referenceLatticeDatum profile B hB N).volume * vHat (restrict a j).val := by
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
  have hpaired := lattice_pairedWickWeight_transferSum_eq_chain_of_encoding degree hs hi profile B hB N vHat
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

/-- The two-source polarized coefficient in the paired-chain plus
remainder form, from any regrouped expansion of it that uses a two-source
occurrence encoding. -/
theorem referenceLatticeTorusPolarizedCoefficient_twoSource_of_grouped
    (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (vHat : (ℤ × ℤ) → ℂ) (r : ℕ) (a b : Bool)
    (k₀ k₁ : ℤ × ℤ) (hv : vHat (-k₀) = vHat k₀)
    (degree : Fin 2 ⊕ₗ Fin r → ℕ)
    {A : ℕ → Fin 2 ⊕ₗ Fin r → Type} {S : ∀ N, Finset ((i : Fin 2 ⊕ₗ Fin r) → A N i)}
    {c : ∀ N (i : Fin 2 ⊕ₗ Fin r), A N i → ℂ}
    {χ : ∀ N, ((i : Fin 2 ⊕ₗ Fin r) → A N i) → (v : Fin 2 ⊕ₗ Fin r) → Fin (degree v) → Bool}
    {p : ∀ N, ((i : Fin 2 ⊕ₗ Fin r) → A N i) → (v : Fin 2 ⊕ₗ Fin r) → Fin (degree v) → ℤ × ℤ}
    (hgroup : ∀ N, referenceLatticeCarrierPolarizedCoefficient (referenceLatticeDatum profile B hB N) vHat
        (fun i : Fin 2 => if i = 0 then {⟨a, k₀, 1⟩} else {⟨b, k₁, 1⟩}) r =
      (r.factorial : ℂ)⁻¹ * ∑ x ∈ S N, (∏ i, c N i (x i)) *
        referenceLatticeCarrierGroupedWickWeight (referenceLatticeDatum profile B hB N) degree (χ N x) (p N x))
    (hs : ∀ x, degree (Sum.inl x) = 1) (hi : ∀ j, degree (Sum.inr j) = 2)
    (hA : ∀ N i, Fintype (A N i)) (hS : ∀ N x, x ∈ S N)
    (hsub : ∀ N x, Subsingleton (A N (Sum.inl x))) (hne : ∀ N x, Nonempty (A N (Sum.inl x)))
    (val : ∀ N j, A N (Sum.inr j) ≃ {p // p ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum profile B hB N)})
    (hc₀ : ∀ N x y, c N (Sum.inl x) y = 1)
    (hci : ∀ N j y, c N (Sum.inr j) y = (referenceLatticeDatum profile B hB N).volume * vHat (val N j y).val)
    (hχ : ∀ N x v k, χ N x v k = TwoSourceChainPorts.twoSourceChirality degree a b v k)
    (hp : ∀ N x v k, p N x v k = TwoSourceChainPorts.twoSourceTransfer degree k₀ k₁
      (fun j => (val N j (x (Sum.inr j))).val) v k) (N : ℕ) :
    referenceLatticeCarrierPolarizedCoefficient (referenceLatticeDatum profile B hB N) vHat
        (fun i : Fin 2 => if i = 0 then {⟨a, k₀, 1⟩} else {⟨b, k₁, 1⟩}) r =
      (referenceDensityPairedOccurrenceFamily
          (fun i => ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1)).wickSign *
        ((if k₀ + k₁ = 0 then
            referenceDensityAlternatingChain
              (fun ω => -(((referenceLatticeDatum profile B hB N).volume)⁻¹ * referenceLatticeTorusBubble profile B hB N ω k₀))
              ((referenceLatticeDatum profile B hB N).volume * vHat k₀) r a b else 0) +
          (r.factorial : ℂ)⁻¹ *
            ∑ t : Fin r → {p // p ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum profile B hB N)},
              (∏ j, (referenceLatticeDatum profile B hB N).volume * vHat (t j).val) *
                referenceLatticeTorusNonPairedWickWeight profile B hB N
                  (fun i => ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1)
                  (fun i => TwoSourceChainPorts.twoSourceChirality degree a b
                    ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1
                    ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).2)
                  (fun i => TwoSourceChainPorts.twoSourceTransfer degree k₀ k₁
                    (fun j => (t j).val)
                    ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1
                    ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).2)) := by
  have hfac : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  rw [hgroup N, TwoSourceChainPorts.lattice_twoSourceGroupedSum_eq degree hs hi profile B hB N vHat k₀ k₁ hv a b
    (hA N) (S N) (hS N) (hsub N) (hne N) (val N) (c N) (hc₀ N) (hci N) (χ N) (hχ N) (p N) (hp N)]
  field_simp

/-- The two-source polarized coefficient at interaction order `r` is the
ordered chain plus the transfer-summed non-paired remainder, with the
fixed Wick sign of the occurrence encoding. The factor `1/r!` of the
exponential is cancelled by the `r!` orderings of the chain. The encoding
has one occurrence per source and two per interaction. -/
theorem referenceLatticeTorusPolarizedCoefficient_twoSource_eq_chain_add_nonPaired
    (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (vHat : (ℤ × ℤ) → ℂ) (r : ℕ) (a b : Bool)
    (k₀ k₁ : ℤ × ℤ) (hv : vHat (-k₀) = vHat k₀) :
    ∃ degree : Fin 2 ⊕ₗ Fin r → ℕ, (∀ x, degree (Sum.inl x) = 1) ∧
      (∀ j, degree (Sum.inr j) = 2) ∧ ∀ N : ℕ,
      referenceLatticeCarrierPolarizedCoefficient (referenceLatticeDatum profile B hB N) vHat
          (fun i : Fin 2 => if i = 0 then {⟨a, k₀, 1⟩} else {⟨b, k₁, 1⟩}) r =
        (referenceDensityPairedOccurrenceFamily
            (fun i => ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1)).wickSign *
          ((if k₀ + k₁ = 0 then
              referenceDensityAlternatingChain
                (fun ω => -(((referenceLatticeDatum profile B hB N).volume)⁻¹ * referenceLatticeTorusBubble profile B hB N ω k₀))
                ((referenceLatticeDatum profile B hB N).volume * vHat k₀) r a b else 0) +
            (r.factorial : ℂ)⁻¹ *
              ∑ t : Fin r → {p // p ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum profile B hB N)},
                (∏ j, (referenceLatticeDatum profile B hB N).volume * vHat (t j).val) *
                  referenceLatticeTorusNonPairedWickWeight profile B hB N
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
    referenceLatticeTorusPolarizedCoefficient_twoSource_of_grouped profile B hB vHat r a b k₀ k₁ hv _
      (fun N => referenceLatticeCarrierPolarizedCoefficient_eq_grouped (referenceLatticeDatum profile B hB N) vHat
        (by norm_num) J r)
      (by intro _; rfl) (by intro _; rfl)
      (by
        intro N i
        change Fin 2 ⊕ Fin r at i
        cases i with
        | inl j => exact inferInstanceAs (Fintype {s // s ∈ J j})
        | inr _ =>
          exact inferInstanceAs (Fintype {p // p ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum profile B hB N)}))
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
