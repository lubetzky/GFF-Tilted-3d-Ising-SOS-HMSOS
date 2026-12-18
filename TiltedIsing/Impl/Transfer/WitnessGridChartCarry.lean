-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessGridChartPairlessColors
public import TiltedIsing.Impl.Transfer.WitnessGridChartPairlessMasked
public import TiltedIsing.Impl.RG.JetKernelSeries
import TiltedIsing.Impl.RG.JetKernelOneStepAlternatingMass
import Mathlib.Tactic

/-! # Reassembling the pairless carry -/

public section
open Classical
open scoped ENNReal
namespace TiltedIsing.Impl.Transfer
open RG

private theorem outputSlots_heq {m n k l : ℕ} (a : GaussianOccurrenceFamily (Fin 1) m)
    (b : GaussianOccurrenceFamily (Fin 1) n) (hab : HEq a b)
    (hm : m = k) (hn : n = k) (ha : (a.words 0).length = l) (hb : (b.words 0).length = l) :
    witnessGridUnaryOutputSlots a hm ∘ Fin.cast ha.symm =
      witnessGridUnaryOutputSlots b hn ∘ Fin.cast hb.symm := by
  subst m
  subst n
  cases eq_of_heq hab
  rfl

private noncomputable def carrySlots {k : ℕ} (hk : Even (k + 2)) (b : Fin (k + 2) → Bool) :
    Fin (k + 2) → Fin (k + 2) :=
  let d := witnessGridPairlessColor k hk b
  witnessGridUnaryOutputSlots d.family (by
    change d.pairs + d.pairs + d.external = k + 2
    have hp := witnessGridPairlessColor_pairs k hk b
    have hn := witnessGridPairlessColor_external k hk b
    change d.pairs = 0 at hp
    change d.external = k + 2 at hn
    omega) ∘ Fin.cast (d.length 0).symm

private theorem carrySlots_eq {k : ℕ} (hk : Even (k + 2)) (b c : Fin (k + 2) → Bool) :
    carrySlots hk b = carrySlots hk c := by
  unfold carrySlots
  exact outputSlots_heq _ _ (witnessGridPairlessColor_family_heq k hk b c) _ _
    ((witnessGridPairlessColor k hk b).length 0) ((witnessGridPairlessColor k hk c).length 0)

set_option backward.isDefEq.respectTransparency false in
private theorem alt_mask_eq {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (g : JetKernelOneStepPairingData p) (k : ℕ) (hk : Even (k + 2))
    (b : Fin (k + 2) → Bool) (α : Fin (k + 2) → JetLeg) (x : Fin (k + 2) → ℤ × ℤ) :
    (JetKernel.oneStepColorContraction g 1 (witnessGridPairlessColor k hk b) (fun _ => V)).value
        (k + 2) α x =
      jetKernelOneStepAlternating (fun a y =>
        if jetKernelOneStepWordColorMask b (a ∘ carrySlots hk (fun _ => false)) then
          V.value (k + 2) a y else 0) α x := by
  let d := witnessGridPairlessColor k hk b
  have hp : d.pairs = 0 := witnessGridPairlessColor_pairs k hk b
  have hn : d.external = k + 2 := witnessGridPairlessColor_external k hk b
  have he : Even d.external := hn.symm ▸ hk
  have hN : d.pairs + d.pairs + d.external = d.external := by omega
  let slots := witnessGridUnaryOutputSlots d.family hN
  let out : Fin (k + 2) → Fin (k + 2) := carrySlots hk (fun _ => false)
  have hslots : out = (Fin.cast hn) ∘ slots ∘ Fin.cast (d.length 0).symm := by
    rw [show out = carrySlots hk b from (carrySlots_eq hk b _).symm]
    funext j
    apply Fin.ext
    rfl
  have hmask (a : Fin d.external → JetLeg) :
      d.mask 0 (a ∘ slots) ↔
        jetKernelOneStepWordColorMask b ((a ∘ Fin.cast hn.symm) ∘ out) := by
    have h := d.mask_original 0 ((a ∘ Fin.cast hn.symm) ∘ out)
    change (d.mask 0 _) ↔ jetKernelOneStepWordColorMask b ((a ∘ Fin.cast hn.symm) ∘ out) at h
    rw [← h]
    have hh : (fun j => ((a ∘ Fin.cast hn.symm) ∘ out) (Fin.cast (d.length 0) j)) =
        a ∘ slots := by
      rw [hslots]
      funext j
      simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
    rw [hh]
  have hcoeff (a : Fin d.external → JetLeg) (y : Fin d.external → ℤ × ℤ) :
      (if d.mask 0 (a ∘ slots) then V.value d.external a y else 0) =
        if jetKernelOneStepWordColorMask b ((a ∘ Fin.cast hn.symm) ∘ out) then
          V.value (k + 2) (a ∘ Fin.cast hn.symm) (y ∘ Fin.cast hn.symm) else 0 := by
    rw [hmask]
    split_ifs
    · exact (witnessGridValue_cast V hn.symm a y).symm
    · rfl
  -- Carry the alternating average across the equality of degrees.
  have htransport (n : ℕ) (h : n = k + 2)
      (F : (Fin (k + 2) → JetLeg) → (Fin (k + 2) → ℤ × ℤ) → ℂ) :
      jetKernelOneStepAlternating (fun (a : Fin n → JetLeg) (y : Fin n → ℤ × ℤ) =>
        F (a ∘ Fin.cast h.symm) (y ∘ Fin.cast h.symm))
        (h.symm ▸ α) (h.symm ▸ x) = jetKernelOneStepAlternating F α x := by
    subst n
    rfl
  change (JetKernel.oneStepColorContraction g 1 d (fun _ => V)).value
    (k + 2) α x = _
  have eqDegree (K : JetKernel p) (m : ℕ) (hm : m = k + 2) :
      K.value (k + 2) α x = K.value m (hm.symm ▸ α) (hm.symm ▸ x) := by
    subst m
    rfl
  have hsector : (JetKernel.oneStepColorContraction g 1 d (fun _ => V)).value
      (k + 2) α x = (JetKernel.oneStepColorContraction g 1 d (fun _ => V)).value
        d.external (hn.symm ▸ α) (hn.symm ▸ x) := eqDegree _ _ hn
  rw [hsector, JetKernel.oneStepColorContraction_value, jetKernelOneStepAlternatingContraction]
  let F (a : Fin (k + 2) → JetLeg) (y : Fin (k + 2) → ℤ × ℤ) :=
    if jetKernelOneStepWordColorMask b (a ∘ out) then V.value (k + 2) a y else 0
  have hvalue :
      jetKernelOneStepNormalizedContraction (q := d.pairs) (n := d.external)
        d.family g.value (jetKernelOneStepMaskedInput d.family d.mask (fun _ => V)) =
      fun a y => F (a ∘ Fin.cast hn.symm) (y ∘ Fin.cast hn.symm) := by
    funext a y
    exact (witnessGrid_pairless_maskedNormalized V hp d.family he g d.mask a y).trans (hcoeff a y)
  change jetKernelOneStepAlternating
    (jetKernelOneStepNormalizedContraction (q := d.pairs) (n := d.external)
      d.family g.value (jetKernelOneStepMaskedInput d.family d.mask (fun _ => V)))
    (hn.symm ▸ α) (hn.symm ▸ x) = jetKernelOneStepAlternating F α x
  rw [hvalue]
  exact htransport d.external hn F

private theorem carry_for_degree {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (g : JetKernelOneStepPairingData p) (k : ℕ) (hk : Even (k + 2))
    (α : Fin (k + 2) → JetLeg) (x : Fin (k + 2) → ℤ × ℤ) :
    (∑ b : Fin (k + 2) → Bool,
      (JetKernel.oneStepColorContraction g 1 (witnessGridPairlessColor k hk b) (fun _ => V)).value
        (k + 2) α x) = V.value (k + 2) α x := by
  simp_rw [alt_mask_eq]
  unfold jetKernelOneStepAlternating
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum (π : Equiv.Perm (Fin (k + 2))) :
      (∑ b : Fin (k + 2) → Bool,
        if jetKernelOneStepWordColorMask b ((α ∘ π) ∘ carrySlots hk (fun _ => false)) then
          V.value (k + 2) (α ∘ π) (x ∘ π) else 0) =
        V.value (k + 2) (α ∘ π) (x ∘ π) := by
    simp [jetKernelOneStepWordColorMask_iff]
  simp_rw [← Finset.mul_sum, hsum]
  have hterm (π : Equiv.Perm (Fin (k + 2))) :
      (Equiv.Perm.sign π : ℂ) * V.value (k + 2) (α ∘ π) (x ∘ π) = V.value (k + 2) α x := by
    rw [V.antisymmetric, ← mul_assoc]
    rcases Int.isUnit_iff.mp (Equiv.Perm.sign π).isUnit with h | h <;> simp [h]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (k + 2)), one_mul]

private theorem carry_offSector {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (g : JetKernelOneStepPairingData p) (d : JetKernelOneStepColorDatum 1)
    (n : ℕ) (hn : n ≠ d.external) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (JetKernel.oneStepColorContraction g 1 d (fun _ => V)).value n a x = 0 := by
  simp only [JetKernel.oneStepColorContraction, JetKernel.oneStepMaskedContraction,
    JetKernel.oneStepSector]
  exact dite_eq_right hn

private theorem carryColor_injective (k : ℕ) (hk : Even (k + 2)) :
    Function.Injective (witnessGridPairlessColor k hk) := by
  intro b c h
  have hh := congrArg (fun d : JetKernelOneStepColorDatum 1 =>
    (⟨d.degree, d.color⟩ : Σ ds : Fin 1 → ℕ, (i : Fin 1) → Fin (ds i + 2) → Bool)) h
  exact congrFun (eq_of_heq (Sigma.mk.inj_iff.mp hh).2) 0

/-- Summing the pairless one-input data is the original kernel. Every
output degree uses exactly its complete-word color masks. -/
theorem witnessGridPairlessCarry_eq
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (V : JetKernel p) :
    JetKernel.tsum (fun d : {d : JetKernelOneStepColorDatum 1 // ¬ 0 < d.pairs} =>
      JetKernel.oneStepColorContraction g 1 d.val (fun _ => V)) = V := by
  apply JetKernel.ext_value
  funext n a x
  by_cases hn : 2 ≤ n ∧ Even n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    let E : (Fin (k + 2) → Bool) ↪ {d : JetKernelOneStepColorDatum 1 // ¬ 0 < d.pairs} :=
      ⟨fun b => ⟨witnessGridPairlessColor k hn.2 b, by
          rw [witnessGridPairlessColor_pairs]
          exact Nat.lt_irrefl 0⟩,
        fun _ _ h => carryColor_injective k hn.2 (congrArg Subtype.val h)⟩
    change (∑' d : {d : JetKernelOneStepColorDatum 1 // ¬ 0 < d.pairs},
      (JetKernel.oneStepColorContraction g 1 d.val (fun _ => V)).value (k + 2) a x) =
      V.value (k + 2) a x
    rw [tsum_eq_sum (s := Finset.univ.map E), Finset.sum_map]
    · exact carry_for_degree V g k hn.2 a x
    · intro d hd
      apply carry_offSector
      intro h
      have hp : d.val.pairs = 0 := Nat.eq_zero_of_not_pos d.property
      obtain ⟨b, hb⟩ := witnessGridPairlessColor_exists d.val hp h.symm hn.2
      exact hd (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, Subtype.ext hb⟩)
  · have hsup : ¬ (2 ≤ n ∧ Even n ∧ InfraredBalancedLabels (fun i => (a i).1)) :=
      fun h => hn ⟨h.1, h.2.1⟩
    rw [JetKernel.support _ n a hsup, V.support n a hsup]

private theorem carry_norm_for_degree {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (g : JetKernelOneStepPairingData p) (ζ : ℂ) (k : ℕ) (hk : Even (k + 2))
    (α : Fin (k + 2) → JetLeg) (x : Fin (k + 2) → ℤ × ℤ) :
    (∑ b : Fin (k + 2) → Bool,
      ‖((JetKernel.oneStepColorContraction g 1 (witnessGridPairlessColor k hk b)
        (fun _ => V)).normalize ζ).value (k + 2) α x‖ₑ) ≤
      ‖(V.normalize ζ).value (k + 2) α x‖ₑ := by
  let mask (b : Fin (k + 2) → Bool) (a : Fin (k + 2) → JetLeg) (y : Fin (k + 2) → ℤ × ℤ) :=
    if jetKernelOneStepWordColorMask b (a ∘ carrySlots hk (fun _ => false)) then
      V.value (k + 2) a y else 0
  have hmask (b) : (JetKernel.oneStepColorContraction g 1 (witnessGridPairlessColor k hk b)
      (fun _ => V)).value (k + 2) α x = jetKernelOneStepAlternating (mask b) α x :=
    alt_mask_eq V g k hk b α x
  have hsum (π : Equiv.Perm (Fin (k + 2))) :
      (∑ b, ‖mask b (α ∘ π) (x ∘ π)‖) = ‖V.value (k + 2) α x‖ := by
    rcases Int.isUnit_iff.mp (Equiv.Perm.sign π).isUnit with h | h <;>
      simp [mask, jetKernelOneStepWordColorMask_iff, apply_ite, V.antisymmetric, h]
  have hbase : (∑ b, ‖jetKernelOneStepAlternating (mask b) α x‖) ≤ ‖V.value (k + 2) α x‖ := by
    calc
      _ ≤ ∑ b, ((k + 2).factorial : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (k + 2)), ‖mask b (α ∘ π) (x ∘ π)‖ :=
        Finset.sum_le_sum fun b _ => jetKernelOneStep_alternating_pointwise (mask b) α x
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [hsum]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  simp only [JetKernel.normalize, hmask, enorm_mul, ← Finset.mul_sum]
  have he := ENNReal.ofReal_le_ofReal hbase
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)] at he
  simp only [ofReal_norm] at he
  gcongr

private theorem pairless_coeff_mass {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : JetKernel p) (ζ : ℂ) (k : ℕ) (a : Fin (k + 2) → JetLeg) (x : Fin (k + 2) → ℤ × ℤ) :
    (∑' d : {d : JetKernelOneStepColorDatum 1 // ¬ 0 < d.pairs},
      ‖((JetKernel.oneStepColorContraction g 1 d.val (fun _ => V)).normalize ζ).value
        (k + 2) a x‖ₑ) ≤ ‖(V.normalize ζ).value (k + 2) a x‖ₑ := by
  by_cases hk : Even (k + 2)
  · let E : (Fin (k + 2) → Bool) ↪ {d : JetKernelOneStepColorDatum 1 // ¬ 0 < d.pairs} :=
      ⟨fun b => ⟨witnessGridPairlessColor k hk b, by
          rw [witnessGridPairlessColor_pairs]
          exact Nat.lt_irrefl 0⟩,
        fun _ _ h => carryColor_injective k hk (congrArg Subtype.val h)⟩
    rw [tsum_eq_sum (s := Finset.univ.map E), Finset.sum_map]
    · exact carry_norm_for_degree V g ζ k hk a x
    · intro d hd
      have hne : k + 2 ≠ d.val.external := by
        intro h
        have hp : d.val.pairs = 0 := Nat.eq_zero_of_not_pos d.property
        obtain ⟨b, hb⟩ := witnessGridPairlessColor_exists d.val hp h.symm hk
        exact hd (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, Subtype.ext hb⟩)
      simp only [JetKernel.normalize, carry_offSector V g d.val _ hne a x, mul_zero, enorm_zero]
  · have hzero (K : JetKernel p) : K.value (k + 2) a x = 0 :=
      K.support _ _ (fun h => hk h.2.1) _
    simp only [hzero, enorm_zero, tsum_zero, le_refl]

/-- The sum of the pairless datum norms costs one normalized input.
The masks partition before the lattice and degree masses are summed. -/
theorem witnessGridPairlessCarry_norm_sum_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (V : JetKernel p) (ζ : ℂ)
    (κ ρ s : ℝ) :
    (∑' d : {d : JetKernelOneStepColorDatum 1 // ¬ 0 < d.pairs},
      ((JetKernel.oneStepColorContraction g 1 d.val (fun _ => V)).normalize ζ).normAt κ ρ s) ≤
      (V.normalize ζ).normAt κ ρ s := by
  let K (d : {d : JetKernelOneStepColorDatum 1 // ¬ 0 < d.pairs}) :=
    (JetKernel.oneStepColorContraction g 1 d.val (fun _ => V)).normalize ζ
  change (∑' d, (K d).normAt κ ρ s) ≤ _
  unfold JetKernel.normAt
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => mul_le_mul_right ?_ _
  unfold JetKernel.degreeNorm
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_right ?_ _
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun a => ?_
  simp_rw [JetKernel.sectorNorm_eq_at _ κ s (k + 1) a 0, add_zero]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun x => ?_
  simp only [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ENNReal.tsum_mul_right]
  exact mul_le_mul_left (pairless_coeff_mass g V ζ k a x.val) _

end TiltedIsing.Impl.Transfer
