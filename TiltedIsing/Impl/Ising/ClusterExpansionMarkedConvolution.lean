-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ClusterExpansionInterface
import TiltedIsing.Impl.Ising.ClusterExpansionLabelledCoeffs

/-!
# The marked-component convolution

The sum with one marked vertex and finitely many labelled free vertices has two evaluations.
Summing its edges independently yields the deletion at the root. Grouping by the root
component yields the product of the two labelled coefficients for each vertex subset.
-/

public section

noncomputable section

namespace TiltedIsing.Impl.ClusterExpansion

open scoped BigOperators Classical

variable {P V : Type}

private def splitLabels [Fintype V] [DecidableEq V] (s : Finset V) :
    (V → P) ≃ (↥s → P) × (↥sᶜ → P) where
  toFun x := (fun a => x a.val, fun a => x a.val)
  invFun xy a := if h : a ∈ s then xy.1 ⟨a, h⟩ else xy.2 ⟨a, Finset.mem_compl.mpr h⟩
  left_inv x := by
    funext a
    by_cases ha : a ∈ s <;> simp [ha]
  right_inv xy := by
    apply Prod.ext
    · funext a
      exact dite_eq_left a.property
    · funext a
      exact dite_eq_right (Finset.mem_compl.mp a.property)

private theorem sum_splitLabels [Fintype P] [Fintype V] [DecidableEq V] (s : Finset V)
    (f : (↥s → P) → ℂ) (g : (↥sᶜ → P) → ℂ) :
    (∑ x : V → P, f (fun a => x a.val) * g (fun a => x a.val)) =
      (∑ y, f y) * ∑ z, g z := by
  calc
    (∑ x : V → P, f (fun a => x a.val) * g (fun a => x a.val)) =
        ∑ yz : (↥s → P) × (↥sᶜ → P), f yz.1 * g yz.2 :=
      ((splitLabels s).sum_comp fun yz => f yz.1 * g yz.2)
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum, ← Finset.sum_mul]

private theorem sum_polymerComponentLabels [Fintype P] [Fintype V] [DecidableEq V]
    (I : PolymerRel P) (w : P → ℂ) (s : Finset V) (conn : (↥sᶜ → P) → ℂ) :
    (∑ x : V → P,
      ((if SeparatedLabels I (fun a : ↥s => x a.val) then (1 : ℂ) else 0) *
        conn (fun a => x a.val)) * ∏ a, w (x a)) =
      labelledPartitionCoeff ↥s I w * ∑ z, conn z * ∏ a, w (z a) := by
  unfold labelledPartitionCoeff
  let f := fun y : ↥s → P => if SeparatedLabels I y then ∏ a, w (y a) else 0
  let g := fun z : ↥sᶜ → P => conn z * ∏ a, w (z a)
  have hsep := sum_splitLabels s f g
  change _ = (∑ y, f y) * ∑ z, g z
  rw [← hsep]
  apply Finset.sum_congr rfl
  intro x _
  have hprod : (∏ a, w (x a)) =
      (∏ a : ↥s, w (x a.val)) * ∏ a : ↥sᶜ, w (x a.val) := by
    calc
      (∏ a, w (x a)) = (∏ a ∈ s, w (x a)) * ∏ a ∈ sᶜ, w (x a) :=
        (Finset.prod_mul_prod_compl s (fun a => w (x a))).symm
      _ = _ := congrArg₂ (· * ·)
        (Finset.prod_coe_sort s (fun a => w (x a))).symm
        (Finset.prod_coe_sort sᶜ (fun a => w (x a))).symm
  rw [hprod]
  dsimp only [f, g]
  by_cases hx : SeparatedLabels I (fun a : ↥s => x a.val)
  · simp only [ite_eq_left hx, one_mul]
    ac_rfl
  · simp only [ite_eq_right hx, zero_mul]

private theorem sum_markedGraphActivity_split [Fintype P] [Fintype V] [DecidableEq V]
    {I : PolymerRel P} (hI : HardCore I) (w : P → ℂ) (r : P) :
    (∑ x : V → P, (∑ G : SimpleGraph (Option V),
      polymerGraphActivity hI (rootLabels r x) G) * ∏ a, w (x a)) =
      ∑ s : Finset V, labelledPartitionCoeff ↥s I w * labelledRootedCoeff ↥sᶜ hI w r := by
  have hpointwise (x : V → P) :
      (∑ G : SimpleGraph (Option V), polymerGraphActivity hI (rootLabels r x) G) *
        (∏ a, w (x a)) =
        ∑ s : Finset V,
          ((∑ G : SimpleGraph ↥s, polymerGraphActivity hI (fun a : ↥s => x a.val) G) *
            (∑ H : SimpleGraph (Option ↥sᶜ), if H.Preconnected then
              polymerGraphActivity hI (rootLabels r fun a : ↥sᶜ => x a.val) H else 0)) *
            ∏ a, w (x a) := by
    rw [sum_polymerGraphActivity_rootComponents hI r x, Finset.sum_mul]
  simp_rw [hpointwise]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  let conn := fun z : ↥sᶜ → P =>
    ∑ H : SimpleGraph (Option ↥sᶜ),
      if H.Preconnected then polymerGraphActivity hI (rootLabels r z) H else 0
  calc
    _ = ∑ x : V → P,
        ((if SeparatedLabels I (fun a : ↥s => x a.val) then (1 : ℂ) else 0) *
          conn (fun a => x a.val)) * ∏ a, w (x a) := by
      apply Finset.sum_congr rfl
      intro x _
      exact congrArg
        (fun weight => (weight * conn (fun a => x a.val)) * ∏ a, w (x a))
        (sum_polymerGraphActivity hI (fun a : ↥s => x a.val))
    _ = _ := sum_polymerComponentLabels I w s conn

private theorem sum_labelledComponentCoeffs [Fintype P] {I : PolymerRel P}
    (hI : HardCore I) (w : P → ℂ) (r : P) (n : ℕ) :
    (∑ s : Finset (Fin n), labelledPartitionCoeff ↥s I w * labelledRootedCoeff ↥sᶜ hI w r) =
      (n.factorial : ℂ) * ∑ i ∈ Finset.range (n + 1),
        polymerPartitionCoeff I w i * rootedClusterCoeff I w r (n - i) := by
  let f := fun s : Finset (Fin n) =>
    labelledPartitionCoeff ↥s I w * labelledRootedCoeff ↥sᶜ hI w r
  have hm (s : Finset (Fin n)) (_ : s ∈ Finset.univ) :
      s.card ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using s.card_le_univ))
  change (∑ s, f s) = _
  rw [← Finset.sum_fiberwise_of_maps_to hm f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hset : (Finset.univ.filter fun s : Finset (Fin n) => s.card = i) =
      (Finset.univ : Finset (Fin n)).powersetCard i := by
    ext s
    simp
  simp only [hset]
  have hval (s : Finset (Fin n)) (hs : s ∈ (Finset.univ : Finset (Fin n)).powersetCard i) :
      f s = ((i.factorial : ℂ) * polymerPartitionCoeff I w i) *
        (((n - i).factorial : ℂ) * rootedClusterCoeff I w r (n - i)) := by
    have hc := Finset.mem_powersetCard_univ.mp hs
    simp only [f, labelledPartitionCoeff_eq hI, labelledRootedCoeff_eq hI,
      Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hc]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfact : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  rw [← hfact]
  ac_rfl

/-- The finite marked-component convolution, with the normalization of the sealed rooted
coefficient (Friedli–Velenik, Proposition 5.3 and Scott–Sokal, finite deletion identity (3.5)).

For each finite hard-core gas and each activity, root and degree, the coefficient of the
product of the partition and rooted series is the partition coefficient after deletion. -/
theorem markedComponentConvolution : MarkedComponentConvolution := by
  intro P _ I hI w r n
  have hdeletion := sum_markedGraphActivity_eq_labelledPartitionCoeff (V := Fin n) hI w r
  have hcomponents := sum_markedGraphActivity_split (V := Fin n) hI w r
  rw [labelledPartitionCoeff_eq hI, Fintype.card_fin] at hdeletion
  have hsum := hcomponents.trans (sum_labelledComponentCoeffs hI w r n)
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    (hsum.symm.trans hdeletion)

end TiltedIsing.Impl.ClusterExpansion
