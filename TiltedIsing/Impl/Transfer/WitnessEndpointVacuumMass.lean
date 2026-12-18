-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointDifferentiatedPlacement
public import TiltedIsing.Impl.Transfer.WitnessEndpointVacuumDatum
import Mathlib.Tactic

/-! # The field-free coefficient bound for a distinguished shell vertex -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

private theorem witnessEndpoint_vacuum_alternating_eq {L X : Type*} {n : ℕ} (hn : n = 0)
    (K : (Fin n → L) → (Fin n → X) → ℂ) (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepAlternating K α x = K α x := by
  subst n
  have hp (π : Equiv.Perm (Fin 0)) : π = 1 := Subsingleton.elim _ _
  simp [jetKernelOneStepAlternating, hp]

private theorem witnessEndpoint_vacuumSelf_treeCount (cap : Fin 1 → ℕ) :
    Nat.card (JetKernelOneStepAssignedWickTrees cap) ≤ 1 := by
  refine Finite.card_le_one_iff_subsingleton.mpr ⟨?_⟩
  rintro ⟨T, a⟩ ⟨U, b⟩
  have hempty (S : {S : Finset (ForestPair (Fin 1)) // S ∈ wickSpanningTrees}) : S.val = ∅ := by
    have h := wickSpanningTrees_card S.property
    simp only [Fintype.card_fin] at h
    exact Finset.card_eq_zero.mp (by omega)
  have : U = T := Subtype.ext ((hempty U).trans (hempty T).symm)
  subst U
  apply congrArg (Sigma.mk T)
  funext i
  apply Function.Embedding.ext
  intro j
  exact Fin.elim0 (Fin.cast (SimpleGraph.degree_eq_zero_of_subsingleton i) j)

set_option backward.isDefEq.respectTransparency false in
/-- A scalar contraction of the actual raw vacuum datum with nonempty marked slots obeys the branching
tree reserve with no external derivative or factorial. The ordinary and
marked rows are charged in their differentiated shell norm. The estimate
keeps the symmetry factor (1/(r+1)!) of the scalar increment
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_vacuumContraction_le_of_differentiatedRows
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : SourceRGVacuumColorDatum (r + 1))
    (marked : Finset (Fin (r + 1))) (hmarked : marked.Nonempty)
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (K : Fin (r + 1) → SourceRGRawKernel)
    (hK : ∀ i, i ∉ marked → ∀ k α x t,
      ‖K i k α (fun j => x j + t)‖ = ‖K i k α x‖)
    (κ s c₁ cΓ : ℝ) (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (A : Fin (r + 1) → ℝ) (hA : ∀ i, 0 ≤ A i) :
    let q := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
      (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack
    let Aorder : ℝ := if r = 0 then 1 else
      ((r - 1).factorial : ℝ) / ((r + 1).factorial * 2 ^ (r + 1))
    let W (i : Fin (r + 1)) (z : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ)) :=
      (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (z j).2) *
        ‖(s : ℂ) ^ jetWordOrder (fun j => (z j).1) *
          sourceRGRawMaskedInput d.family d.mask K i (fun j => (z j).1) (fun j => (z j).2)‖
    (∀ i ∈ marked, Summable (W i)) →
    (∀ i ∈ marked, (∑' z, W i z) ≤ (d.degree i + 2).factorial * A i) →
    (∀ i ∉ marked, Summable (fun z : {z // (z (pivot i)).2 = 0} => W i z.val)) →
    (∀ i ∉ marked, (∑' z : {z // (z (pivot i)).2 = 0}, W i z.val) ≤
      (d.degree i + 2).factorial * A i) →
    ‖((r + 1).factorial : ℂ)⁻¹ * sourceRGVacuumContraction g (r + 1) d K‖ ≤
      (s ^ 2 * (cΓ * s) ^ q * (c₁ / cΓ) ^ r * Aorder) *
      ∏ i, (4 : ℝ) ^ (d.degree i + 2) * A i := by
  intro q Aorder W hroot hrootA hsum hsumA
  obtain ⟨root, hrootMem⟩ := hmarked
  let C := sourceRGRawMaskedInput d.family d.mask K
  let M (i : Fin (r + 1)) := ((d.degree i + 2).factorial : ℝ) * A i
  have hC (i) (hi : i ∉ marked) (α) (x) (t : ℤ × ℤ) :
      ‖C i α (fun j => x j + t)‖ = ‖C i α x‖ := by
    by_cases hm : d.mask i α <;> simp [C, sourceRGRawMaskedInput, hm, hK i hi]
  let b : Fin (firstTreeRoleCount (jetKernelOneStepInputRole d.selection
      (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external) → JetLeg :=
    fun i => (Fin.cast d.vacuum i).elim0
  let x : Fin (firstTreeRoleCount (jetKernelOneStepInputRole d.selection
      (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external) → ℤ × ℤ :=
    fun i => (Fin.cast d.vacuum i).elim0
  have heven (i) : Even (d.family.words i).length := (d.length i).symm ▸ d.even i
  have h := witnessEndpoint_normalizedContraction_le_of_differentiatedRows g (q := q)
    d.family heven marked root hrootMem pivot C hC κ s c₁ cΓ S M
    (fun i => mul_nonneg (Nat.cast_nonneg _) (hA i)) hroot hrootA hsum hsumA b x
  have hext : jetWordOrder b = 0 := by
    unfold jetWordOrder
    have hU : (Finset.univ : Finset (Fin (firstTreeRoleCount
        (jetKernelOneStepInputRole d.selection
          (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external))) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun i _ => (Fin.cast d.vacuum i).elim0)
    rw [hU, Finset.sum_empty]
  have hv : sourceRGVacuumContraction g (r + 1) d K =
      jetKernelOneStepNormalizedContraction d.family g.value C b x :=
    witnessEndpoint_vacuum_alternating_eq d.vacuum _ b x
  rw [hext, pow_zero, one_mul, ← hv] at h
  have hnorm : ‖jetKernelOneStepDatumNormalization (q := q) d.family‖ =
      (∏ i, ((d.degree i + 2).factorial : ℝ))⁻¹ := by
    simp [jetKernelOneStepDatumNormalization, d.vacuum, d.length, norm_prod, one_div]
  rw [hnorm] at h
  have hfac : (∏ i : Fin (r + 1), ((d.degree i + 2).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast Nat.factorial_ne_zero (d.degree i + 2))
  dsimp only [M] at h
  rw [Finset.prod_mul_distrib] at h
  let T : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
    Nat.card {j : Fin q ⊕ Fin q // Sum.elim d.family.blackVertex d.family.whiteVertex j = i}))
  change ‖sourceRGVacuumContraction g (r + 1) d K‖ ≤
    ((cΓ * s) ^ q * (∏ i, ((d.degree i + 2).factorial : ℝ))⁻¹ * s ^ 2) *
      (T * (((∏ i, ((d.degree i + 2).factorial : ℝ)) * ∏ i, A i) * (c₁ / cΓ) ^ r)) at h
  rw [show ((cΓ * s) ^ q * (∏ i, ((d.degree i + 2).factorial : ℝ))⁻¹ * s ^ 2) *
      (T * (((∏ i, ((d.degree i + 2).factorial : ℝ)) * ∏ i, A i) * (c₁ / cΓ) ^ r)) =
      s ^ 2 * (cΓ * s) ^ q * (c₁ / cΓ) ^ r * T * ∏ i, A i by field_simp [hfac]] at h
  let F := ((r + 1).factorial : ℝ)
  let B := ∏ i : Fin (r + 1), (4 : ℝ) ^ (d.degree i + 2)
  have hF : 0 < F := by dsimp [F]; exact_mod_cast Nat.factorial_pos (r + 1)
  have htree : F⁻¹ * T ≤ Aorder * B := by
    by_cases hr : r = 0
    · have hT : T ≤ 1 := by
        unfold T
        clear h
        subst r
        exact_mod_cast witnessEndpoint_vacuumSelf_treeCount _
      have hB : 1 ≤ B := Finset.one_le_prod₀ (fun i _ => one_le_pow₀ (by norm_num))
      simpa only [F, Aorder, hr, ite_true, zero_add, Nat.factorial_one, Nat.cast_one,
        inv_one, one_mul] using hT.trans hB
    · have hcount := witnessEndpoint_vacuum_treeCount_le (by omega : 2 ≤ r + 1) d
      have hbound : T ≤ ((r - 1).factorial : ℝ) * B / 2 ^ (r + 1) := by
        apply (le_div_iff₀ (by positivity)).mpr
        rw [mul_comm]
        have he : r + 1 - 2 = r - 1 := by omega
        dsimp only at hcount
        rw [he] at hcount
        unfold T B
        exact_mod_cast hcount
      calc
        _ ≤ F⁻¹ * (((r - 1).factorial : ℝ) * B / 2 ^ (r + 1)) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hF.le)
        _ = _ := by simp only [Aorder, F, hr, ite_false, div_eq_mul_inv, mul_inv_rev]; ring
  let pref := s ^ 2 * (cΓ * s) ^ q * (c₁ / cΓ) ^ r
  have hpref : 0 ≤ pref := by
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (mul_pos S.gram_pos S.scale_pos).le _))
      (pow_nonneg (div_nonneg S.line_pos.le S.gram_pos.le) _)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hF.le)).trans ?_
  change F⁻¹ * (pref * T * ∏ i, A i) ≤ pref * Aorder * ∏ i, (4 : ℝ) ^ (d.degree i + 2) * A i
  rw [Finset.prod_mul_distrib]
  change _ ≤ pref * Aorder * (B * ∏ i, A i)
  calc
    _ = pref * (F⁻¹ * T) * ∏ i, A i := by ring
    _ ≤ pref * (Aorder * B) * ∏ i, A i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htree hpref)
        (Finset.prod_nonneg fun i _ => hA i)
    _ = _ := by ring

end TiltedIsing.Impl.Transfer
