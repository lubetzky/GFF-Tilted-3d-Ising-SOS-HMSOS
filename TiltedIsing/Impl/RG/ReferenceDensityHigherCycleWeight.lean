-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityOrderedTraceWeight
public import TiltedIsing.Impl.RG.ReferenceDensityTorusOrderedCycles
import Mathlib.Tactic

/-! # Symmetrizing the retained higher-cycle weights -/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

private theorem mem_anchor_permutations
    {A : Type*} [Fintype A] [DecidableEq A] (a : A) (t : List A) :
    t ∈ (Finset.univ.erase a).toList.permutations' ↔
      (a :: t).Nodup ∧ ∀ i, i ∈ a :: t := by
  rw [List.mem_permutations']
  constructor
  · intro h
    have hn := h.nodup_iff.mpr (Finset.nodup_toList _)
    constructor
    · exact List.nodup_cons.mpr ⟨fun ha => by simpa using h.mem_iff.mp ha, hn⟩
    · intro i
      by_cases hi : i = a
      · simp [hi]
      · exact List.mem_cons_of_mem _ (h.mem_iff.mpr (by simp [hi]))
  · rintro ⟨hn, hall⟩
    rcases List.nodup_cons.mp hn with ⟨ha, ht⟩
    apply (List.perm_ext_iff_of_nodup ht (Finset.nodup_toList _)).mpr
    intro i
    simp only [Finset.mem_toList, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · exact fun hi he => ha (he ▸ hi)
    · intro hi
      exact (List.mem_cons.mp (hall i)).resolve_left hi

private theorem anchor_permutations_sum
    {A : Type*} [Fintype A] [DecidableEq A] [Nontrivial A]
    (a : A) (F : Equiv.Perm A → ℂ) :
    (∑ σ : {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j}, F σ.val) =
      (((Finset.univ.erase a).toList.permutations').map
        (fun t => F ((a :: t).formPerm))).sum := by
  let l := (Finset.univ.erase a).toList.permutations'
  let g := fun t : List A => F ((a :: t).formPerm)
  have hn : l.Nodup := ((List.permutations_perm_permutations' _).nodup_iff).mp
    (List.nodup_permutations _ (Finset.nodup_toList _))
  rw [← List.sum_toFinset g hn]
  let e := referenceDensityAnchoredCycleEquiv a
  letI : Fintype {t : List A // (a :: t).Nodup ∧ ∀ i, i ∈ a :: t} :=
    Fintype.ofEquiv _ e
  rw [Finset.sum_subtype _ (fun t => (List.mem_toFinset).trans (mem_anchor_permutations a t)) g]
  apply Fintype.sum_equiv e
  intro σ
  change F σ.val = F ((a :: (e σ).val).formPerm)
  rw [← referenceDensityAnchoredCycleEquiv_symm_val, e.symm_apply_apply]

private theorem formPerm_anchor_last {A : Type*} [DecidableEq A]
    (a : A) (t : List A) (ht : (a :: t).Nodup) :
    (t ++ [a]).formPerm = (a :: t).formPerm := by
  simpa using List.formPerm_rotate_one (a :: t) ht

/-- At fixed volume a homogeneous chiral block of at least three currents
with nonzero transfer has vanishing ultraviolet cycle sum. The signed
exact-cycle grouping counts each order with the same permutation sign. -/
theorem referenceDensityGroupedCycleWeight_tendsto_zero_of_nonzeroTransfer
    {A : Type*} [Fintype A] [DecidableEq A]
    (L : ℝ) (hL : 0 < L) (ω : Bool) (p : A → ℤ × ℤ)
    (hlen : 3 ≤ Fintype.card A) (hclose : (∑ i, p i) = 0)
    (s : A) (hs : p s ≠ 0) :
    let D := fun N i => referenceDensityTorusDensityMatrix L hL N ω (p i)
    let G := fun N i => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
      (referenceDensityTorusDecode L hL N i).1 (referenceDensityTorusDecode L hL N i).2
    Tendsto (fun N => referenceDensityGroupedCycleWeight (D N) (G N)) atTop (𝓝 0) := by
  intro D G
  letI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let a := s
  let base := (Finset.univ.erase a).toList
  let t := base.map (fun i => -p i)
  let q := -p a
  have hbase : base.length + 1 = Fintype.card A := by
    simp [base, Finset.card_erase_of_mem (Finset.mem_univ a)]
    omega
  have ht : 2 ≤ t.length := by simp [t]; omega
  have hsum (l : List A) (hn : l.Nodup) (hall : ∀ i, i ∈ l) : (l.map p).sum = 0 := by
    have hU : l.toFinset = Finset.univ := Finset.eq_univ_of_forall fun i =>
      List.mem_toFinset.mpr (hall i)
    rw [← List.sum_toFinset p hn, hU, hclose]
  have hclose' : t.sum + q = 0 := by
    have h := hsum (a :: base) ((mem_anchor_permutations a base).mp
      (List.mem_permutations'.mpr (List.Perm.refl _))).1
      ((mem_anchor_permutations a base).mp (List.mem_permutations'.mpr (List.Perm.refl _))).2
    simp only [List.map_cons, List.sum_cons] at h
    have ht' : t = (base.map p).map Neg.neg := by simp [t, Function.comp_def]
    rw [ht', ← List.sum_neg]
    change -(base.map p).sum + (-p a) = 0
    rw [← neg_add, add_comm, h, neg_zero]
  have H (N : ℕ) : referenceDensityGroupedCycleWeight (D N) (G N) =
      (-(-1 : ℂ) ^ Fintype.card A * (((L : ℂ)^2)⁻¹) ^ Fintype.card A) *
        ∑' k : ℤ × ℤ, (t.permutations'.map (fun u =>
          ((referenceDensityCycleOffsets 0 (u ++ [q])).map (fun b =>
            referenceDensityRawPropagatorMultiplier L hL N ω (k + b))).prod)).sum := by
    unfold referenceDensityGroupedCycleWeight
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    let B (σ : Equiv.Perm A) := ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∑ b : A → Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)),
        ∏ i, D N i (b i) (b (σ i)) * G N (b i)
    change (∑ σ : {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j}, B σ.val) = _
    rw [anchor_permutations_sum a B]
    let F (u : List A) (k : ℤ × ℤ) :=
      ((referenceDensityCycleOffsets 0 ((u ++ [a]).map (fun i => -p i))).map (fun b =>
        referenceDensityRawPropagatorMultiplier L hL N ω (k + b))).prod
    let C := -(-1 : ℂ) ^ Fintype.card A * (((L : ℂ)^2)⁻¹) ^ Fintype.card A
    have hterm (u : List A) (hu : u ∈ base.permutations') :
        ((Equiv.Perm.sign ((a :: u).formPerm) : ℤ) : ℂ) *
          (∑ b : A → Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)),
            ∏ i, D N i (b i) (b ((a :: u).formPerm i)) * G N (b i)) =
            C * ∑' k, F u k := by
      obtain ⟨hn, hall⟩ := (mem_anchor_permutations a u).mp hu
      have hrot : (a :: u).rotate 1 = u ++ [a] := by simp
      have hn' : (u ++ [a]).Nodup := hrot ▸ (List.nodup_rotate.mpr hn)
      have hall' (i : A) : i ∈ u ++ [a] := by rw [← hrot, List.mem_rotate]; exact hall i
      have hlen' : 2 ≤ (a :: u).length := by
        have h := (List.mem_permutations'.mp hu).length_eq
        simp only [List.length_cons]
        omega
      have hc := List.isCycle_formPerm hn hlen'
      have hsupport : (a :: u).formPerm.support = Finset.univ := by
        rw [List.support_formPerm_of_nodup _ hn (fun x he => by simp [he] at hlen')]
        exact Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (hall i))
      rw [hc.sign, hsupport, Finset.card_univ]
      have he := referenceDensityCycleOrderWeight_eq_orderedTrace L hL N ω (u ++ [a])
        hn' hall' a p (hsum (u ++ [a]) hn' hall')
      rw [formPerm_anchor_last a u hn] at he
      rw [he]
      push_cast
      exact (mul_assoc _ _ _).symm
    have hsumm (u : List A) (hu : u ∈ base.permutations') : Summable (F u) := by
      have hl := (List.mem_permutations'.mp hu).length_eq
      apply (referenceDensityCutoffCycleProduct_norm_summable L hL N ω _ _).of_norm
      simp [hl]
      omega
    have hlist (l : List (List A)) (hl : ∀ u ∈ l, u ∈ base.permutations') :
        (l.map (fun u => C * ∑' k, F u k)).sum =
          C * ∑' k, (l.map (fun u => F u k)).sum := by
      have hsum' (l' : List (List A)) (hl' : ∀ u ∈ l', u ∈ base.permutations') :
          Summable (fun k => (l'.map (fun u => F u k)).sum) := by
        induction l' with
        | nil => simp
        | cons u l' ih =>
          exact (hsumm u (hl' u (by simp))).add (ih (fun v hv => hl' v (by simp [hv])))
      induction l with
      | nil => simp
      | cons u l ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [(hsumm u (hl u (by simp))).tsum_add (hsum' l (fun v hv => hl v (by simp [hv]))),
          mul_add, ih (fun v hv => hl v (by simp [hv]))]
    rw [List.map_congr_left (fun u hu => hterm u hu), hlist _ (fun _ h => h)]
    rw [← List.map_permutations']
    congr 1
    apply tsum_congr
    intro k
    rw [List.map_map]
    simp [F, q, Function.comp_def]
  simp_rw [H]
  simpa only [mul_zero] using
    (referenceDensityCutoffOrderedCycle_tendsto_zero_of_nonzeroTransfer
      L hL ω t q ht hclose' (Or.inl (neg_ne_zero.mpr hs))).const_mul
      (-(-1 : ℂ) ^ Fintype.card A * (((L : ℂ)^2)⁻¹) ^ Fintype.card A)

/-- For a homogeneous chiral block with all transfers zero, each
cyclic order has the same one-loop trace. Its limit exists in degree
at least three, including when the limiting vacuum trace is nonzero. -/
theorem referenceDensityGroupedCycleWeight_tendsto_of_zeroTransfers
    {A : Type*} [Fintype A] [DecidableEq A]
    (L : ℝ) (hL : 0 < L) (ω : Bool) (hlen : 3 ≤ Fintype.card A) (a : A) :
    let D := fun N (_ : A) => referenceDensityTorusDensityMatrix L hL N ω 0
    let G := fun N i => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
      (referenceDensityTorusDecode L hL N i).1 (referenceDensityTorusDecode L hL N i).2
    ∃ c : ℂ, Tendsto (fun N => referenceDensityGroupedCycleWeight (D N) (G N)) atTop (𝓝 c) := by
  intro D G
  let s := List.replicate (Fintype.card A) (0 : ℤ × ℤ)
  let F := fun N k => ((s.map fun b =>
    referenceDensityRawPropagatorMultiplier L hL N ω (k + b))).prod
  let c : ℂ :=
    (∑ σ : {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j}, ((Equiv.Perm.sign σ.val : ℤ) : ℂ)) *
      (((L : ℂ)^2)⁻¹) ^ Fintype.card A
  have h (N : ℕ) : referenceDensityGroupedCycleWeight (D N) (G N) = c * ∑' k, F N k := by
    unfold referenceDensityGroupedCycleWeight
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have H (σ : {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j}) :
        (∑ b : A → Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)),
          ∏ i, D N i (b i) (b (σ.val i)) * G N (b i)) =
          (((L : ℂ)^2)⁻¹) ^ Fintype.card A * ∑' k, F N k := by
      rw [referenceDensityCycleOrderWeight_eq_retained L hL N ω σ.val (fun _ : A => 0),
        referenceDensityCycleTrace_eq_singleLoop_of_offsets L hL N ω σ.val σ.property
          (fun _ : A => 0) (fun _ => 0) (fun _ => sub_zero _) a]
      congr 1
      apply tsum_congr
      intro k
      simp [F, s, List.map_replicate, List.prod_replicate]
    simp_rw [H, ← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
  simp_rw [h]
  exact ⟨_, (referenceDensityCycleProduct_tendsto_uncut L hL ω s
    (by simp [s]; omega)).const_mul c⟩

end TiltedIsing.Impl.RG
