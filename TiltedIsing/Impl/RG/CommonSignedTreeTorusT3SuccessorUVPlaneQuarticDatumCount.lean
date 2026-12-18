-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalIndex
import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.NatCard
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # Finite slices of the canonical plane quartic correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- Correction data with four retained occurrences and `k` pairs beyond
the `r` selected lines of a tree on `r + 1` children. -/
abbrev UVPlaneQuarticDatum (r k : ℕ) :=
  {d : JetKernelOneStepColorDatum (r+1) // d.external = 4 ∧ d.pairs = r+k}

private abbrev degreeSlice (r k : ℕ) :=
  {f : Fin (r+1) → ℕ // ∑ i, f i = 2*k+2}

private abbrev wordChoices {r : ℕ} (f : Fin (r+1) → ℕ) :=
  (∀ i, Finset (Fin (f i + 2))) × (∀ i, Fin (f i + 2) → Bool)

private theorem quarticDatum_degreeSum {r k : ℕ} (d : UVPlaneQuarticDatum r k) :
    ∑ i, d.val.degree i = 2*k+2 := by
  have h := d.val.total_degree
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, d.property.1, d.property.2] at h
  omega

private def quarticDatumChoices {r k : ℕ} (d : UVPlaneQuarticDatum r k) :
    Σ f : degreeSlice r k, wordChoices f.val :=
  ⟨⟨d.val.degree, quarticDatum_degreeSum d⟩, (fun i => (d.val.selection i).val), d.val.color⟩

private theorem quarticDatumChoices_injective (r k : ℕ) :
    Function.Injective (@quarticDatumChoices r k) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  have hdegree : a.degree = b.degree := congrArg (fun x => x.1.val) hab
  cases a with
  | mk ar da ea Sa ca ba na va =>
    cases b with
    | mk br db eb Sb cb bb nb vb =>
      dsimp only at hdegree
      subst db
      have hd : ∑ i, da i = 2*k+2 := quarticDatum_degreeSum (r := r) (k := k) ⟨_,ha⟩
      let f : degreeSlice r k := ⟨da, hd⟩
      change (⟨f, ((fun i => (Sa i).val), ca)⟩ : Σ f : degreeSlice r k, wordChoices f.val) =
        ⟨f, ((fun i => (Sb i).val), cb)⟩ at hab
      have hw : ((fun i => (Sa i).val), ca) = ((fun i => (Sb i).val), cb) :=
        eq_of_heq (Sigma.mk.inj_iff.mp hab).2
      have hc : ca = cb := congrArg Prod.snd hw
      have hs (i : Fin (r+1)) : (Sa i).val = (Sb i).val :=
        congrFun (congrArg Prod.fst hw) i
      have he : ea = eb := by
        funext i
        exact (Sa i).property.symm.trans ((congrArg Finset.card (hs i)).trans (Sb i).property)
      subst eb
      have hS : Sa = Sb := funext fun i => Subtype.ext (hs i)
      subst Sb
      subst cb
      rfl

/-- Degree, retained occurrences and colors form a finite index at fixed arity and pair count. -/
@[no_expose] noncomputable instance instFintypeUVPlaneQuarticDatum (r k : ℕ) :
    Fintype (UVPlaneQuarticDatum r k) := by
  letI : Fintype (degreeSlice r k) := Fintype.ofEquiv (Sym (Fin (r+1)) (2*k+2))
    (Sym.equivNatSumOfFintype _ _)
  exact Fintype.ofInjective quarticDatumChoices (quarticDatumChoices_injective r k)

/-- The complete degree profile uses `2k+2` excess slots. A
profile determines the child lengths, and retaining and colouring
labelled occurrences cost at most four choices per original slot. -/
theorem uvPlaneQuarticDatum_card_le (r k : ℕ) :
    Fintype.card (UVPlaneQuarticDatum r k) ≤ 1024 * 32^r * 64^k := by
  let : Fintype (degreeSlice r k) := Fintype.ofEquiv (Sym (Fin (r+1)) (2*k+2))
    (Sym.equivNatSumOfFintype _ _)
  have hD : Fintype.card (degreeSlice r k) ≤ 2^(r+(2*k+2)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (Sym.equivNatSumOfFintype _ _),
      Sym.natCard_sym_eq_choose, Nat.card_fin]
    have he : r+1+(2*k+2)-1 = r+(2*k+2) := by omega
    rw [he]
    exact Nat.choose_le_two_pow _ _
  have hW (f : degreeSlice r k) : Fintype.card (wordChoices f.val) = 4^(2*(r+k)+4) := by
    have hsum : ∑ i, (f.val i + 2) = 2*(r+k)+4 := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, f.property]
      omega
    simp only [wordChoices, Fintype.card_prod, Fintype.card_pi, Fintype.card_finset]
    simp only [Fintype.card_bool, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    simp only [Finset.prod_pow_eq_pow_sum, hsum]
    rw [← mul_pow]
    norm_num
  calc
    _ ≤ Fintype.card (Σ f : degreeSlice r k, wordChoices f.val) :=
      Fintype.card_le_of_injective quarticDatumChoices (quarticDatumChoices_injective r k)
    _ = Fintype.card (degreeSlice r k) * 4^(2*(r+k)+4) := by
      simp only [Fintype.card_sigma, hW, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ 2^(r+(2*k+2)) * 4^(2*(r+k)+4) := Nat.mul_le_mul_right _ hD
    _ = _ := by
      have h₄ : (4 : ℕ) = 2^2 := by decide
      conv_lhs => arg 2; rw [h₄]
      rw [← pow_mul, ← pow_add]
      have he : r+(2*k+2)+2*(2*(r+k)+4) = 10+5*r+6*k := by omega
      change 2^(r+(2*k+2)+2*(2*(r+k)+4)) = _
      rw [he, pow_add, pow_add, pow_mul, pow_mul]
      rfl

/-- A quartic correction with a compatible tree has at least one
child of degree above two. Thus one ordinary activity can always be
charged even when every other child is compensating. -/
theorem uvPlaneQuarticDatum_exists_largeChild {r k : ℕ} (d : UVPlaneQuarticDatum r k) :
    ∃ i, 2 < (d.val.family.words i).length := by
  by_contra! h
  have hz : ∀ i, d.val.degree i = 0 := by
    intro i
    have hi := h i
    rw [d.val.length] at hi
    omega
  have hd := quarticDatum_degreeSum d
  simp only [hz, Finset.sum_const_zero] at hd
  omega

end TiltedIsing.Impl.RG.Packet3
