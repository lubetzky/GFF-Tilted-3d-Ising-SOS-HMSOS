-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBarePhysicalVacuum
public import TiltedIsing.Impl.Transfer.WitnessEndpointQuotientAnchoredMass
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import Mathlib.Tactic

/-! # Signed contraction of a physical vacuum colour block -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

set_option backward.isDefEq.respectTransparency false in
/-- The scalar of a field-free signed BBF block is the connected
contraction of its original input rows. The ordered complete words are
carried to the black/white contraction order, including its sign.
There is a single empty outgoing word (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareVacuumChoice_eq_contraction
    {L X : Type*} [Fintype L] [Fintype X] {r m d : ℕ}
    (a : SourceRGVacuumColorDatum (r + 1))
    (C : Matrix (Fin m) (Fin m) ℂ) (idx : L × X → Fin m)
    (v : L × X → GeneratorSpace d)
    (K : (i : Fin (r + 1)) → (Fin (a.family.words i).length → L) →
      (Fin (a.family.words i).length → X) → ℂ) :
    let slot := jetKernelOneStepInputEnum (fun i => a.degree i + 2)
    let role := jetKernelOneStepInputRole a.selection
      (fun i j => jetKernelOneStepColorRepresentative (a.color i j))
    (∑ y : (i : Fin (r + 1)) → Fin (a.degree i + 2) → L × X,
      let coord := fun k => y (slot.symm k).1 (slot.symm k).2
      (∏ i, K i (fun j => (y i (Fin.cast (a.length i) j)).1)
          (fun j => (y i (Fin.cast (a.length i) j)).2)) *
        grassmannScalarPart d (finiteVolumeBBFChoicePolynomial C
          (jetKernelOneStepInputFamily (fun i => a.degree i + 2))
          role a.balanced (idx ∘ coord) (idx ∘ coord) (v ∘ coord))) =
      jetKernelOneStepContraction a.family (fun l z => C (idx l) (idx z)) K
        (fun i => (Fin.cast a.vacuum i).elim0) (fun i => (Fin.cast a.vacuum i).elim0) := by
  intro slot role
  let σ := firstTreeBalancedRoleEnum role a.balanced
  let q := firstTreeRoleCount role .fastBlack
  let n := firstTreeRoleCount role .external
  have hn : n = 0 := a.vacuum
  let α : Fin n → L := fun i => (Fin.cast hn i).elim0
  let x : Fin n → X := fun i => (Fin.cast hn i).elim0
  let E : ((i : Fin (r + 1)) → Fin (a.degree i + 2) → L × X) ≃
      (Fin (q + q + n) → L × X) :=
    { toFun := fun y j => y (slot.symm (σ j)).1 (slot.symm (σ j)).2
      invFun := fun z i j => z (σ.symm (slot ⟨i, j⟩))
      left_inv := by
        intro y
        funext i j
        change (fun p : JetKernelOneStepInputSlots _ => y p.1 p.2)
          (slot.symm (σ (σ.symm (slot ⟨i, j⟩)))) = y i j
        rw [σ.apply_symm_apply, slot.symm_apply_apply]
      right_inv := by
        intro z
        funext j
        change z (σ.symm (slot (slot.symm (σ j)))) = z j
        rw [slot.apply_symm_apply]
        exact congrArg z (σ.symm_apply_apply j) }
  have hword (i : Fin (r + 1)) (j : Fin (a.family.words i).length) :
      (a.family.words i).get j = σ.symm (slot ⟨i, Fin.cast (a.length i) j⟩) := by
    simp only [SourceRGVacuumColorDatum.family, jetKernelOneStepColorFamily,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
    rfl
  have hscalar (k : ℕ) (hk : k = 0) (w : Fin k → GeneratorSpace d) :
      grassmannScalarPart d (ExteriorAlgebra.ιMulti ℂ k w) = 1 := by
    subst k
    rw [ExteriorAlgebra.ιMulti_zero_apply, grassmannScalarPart_eq_augmentation]
    exact map_one (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)
  let g (l z : L × X) := C (idx l) (idx z)
  let P (z : Fin (q + q + n) → L × X) := jetKernelOneStepInputProduct a.family K z *
    renormalizedVertexCumulant a.family (jetKernelOneStepCovariance g (fun j => z (Fin.castAdd n j)))
  calc
    _ = ∑ z, P z := by
      rw [← E.symm.sum_comp]
      apply Finset.sum_congr rfl
      intro z _
      have hzero : firstTreeRoleCount role .external = 0 := hn
      simp only [P, finiteVolumeBBFChoicePolynomial, Function.comp_apply, map_smul,
        hscalar _ hzero, smul_eq_mul, mul_one]
      rw [renormalizedVertexCumulant_eq_forest a.family (fun i => (a.length i).symm ▸ a.even i)]
      have hz (j : Fin (q + q + n)) :
          E.symm z (slot.symm (σ j)).1 (slot.symm (σ j)).2 = z j :=
        congrFun (E.apply_symm_apply z) j
      dsimp only [σ] at hz
      simp only [hz, jetKernelOneStepInputProduct, hword]
      rfl
    _ = _ := by
      rw [← (jetWickExternalEquiv (q := q) (n := n)).sum_comp P, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      have hα (b : Fin n → L) : b = α := funext fun i => (Fin.cast hn i).elim0
      have hx (y : Fin n → X) : y = x := funext fun i => (Fin.cast hn i).elim0
      rw [Finset.sum_eq_single α
        (fun b _ hb => (hb (hα b)).elim) (fun h => (h (Finset.mem_univ _)).elim),
        Finset.sum_eq_single x
          (fun y _ hy => (hy (hx y)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
      simp only [jetKernelOneStepContraction, tsum_fintype]
      apply Finset.sum_congr rfl
      intro z _
      simp only [P, jetWickExternalEquiv, Equiv.coe_fn_mk, jetKernelOneStepOccurrences, Fin.append_left]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- The scalar of the signed vacuum block in unit coordinates satisfies
the anchored tree estimate. The outgoing word is empty, so restoring its
scalar normalization contributes \(s^2\), with no quotient-volume factor
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareVacuumChoice_le_of_unitRows
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {r d m : ℕ}
    (a : SourceRGVacuumColorDatum (r + 1))
    (C : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × ((ℤ × ℤ) ⧸ Γ) → Fin m)
    (v : JetLeg × ((ℤ × ℤ) ⧸ Γ) → GeneratorSpace d)
    (κ s Λ : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (hΛ : 0 ≤ Λ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.family.words i).length)
    (anchor : (ℤ × ℤ) ⧸ Γ)
    (K : (i : Fin (r + 1)) → (Fin (a.family.words i).length → JetLeg) →
      (Fin (a.family.words i).length → (ℤ × ℤ) ⧸ Γ) → ℂ)
    (N : Fin (r + 1) → ℝ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × ((ℤ × ℤ) ⧸ Γ) → H) :
    let Q := (ℤ × ℤ) ⧸ Γ
    let J (l m : JetLeg × Q) := C (idx l) (idx m)
    (∀ t l m, J (l.1, l.2 + t) (m.1, m.2 + t) = J l m) →
    (∀ l m, (∑' x, ‖J (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
    (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    (∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖) →
    let W (i : Fin (r + 1)) (x : Fin (a.family.words i).length → JetLeg × Q) :=
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (x j).2)
    (∀ i, i ≠ root →
      (∑ x : {x : Fin (a.family.words i).length → JetLeg × Q // (x (pivot i)).2 = 0},
        W i x.val * ‖K i (fun j => (x.val j).1) (fun j => (x.val j).2)‖) ≤ N i) →
    ((∑ x : Fin (a.family.words root).length → JetLeg × Q,
        (W root x * finiteVolumeJetBBFLineWeight Γ κ s (anchor - (x (pivot root)).2)) *
          ‖K root (fun j => (x j).1) (fun j => (x j).2)‖) ≤ N root) →
    let slot := jetKernelOneStepInputEnum (fun i => a.degree i + 2)
    let role := jetKernelOneStepInputRole a.selection
      (fun i j => jetKernelOneStepColorRepresentative (a.color i j))
    let q := firstTreeRoleCount role .fastBlack
    ‖∑ y : (i : Fin (r + 1)) → Fin (a.degree i + 2) → JetLeg × Q,
      let coord := fun k => y (slot.symm k).1 (slot.symm k).2
      (∏ i, K i (fun j => (y i (Fin.cast (a.length i) j)).1)
          (fun j => (y i (Fin.cast (a.length i) j)).2)) *
        grassmannScalarPart d (finiteVolumeBBFChoicePolynomial C
          (jetKernelOneStepInputFamily (fun i => a.degree i + 2))
          role a.balanced (idx ∘ coord) (idx ∘ coord) (v ∘ coord))‖ ≤
      s ^ 2 * ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
        Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.family.blackVertex a.family.whiteVertex j = i})) : ℝ) *
        ((∏ i, N i) * Λ ^ r)) := by
  intro Q J ht hline hg hA hB hK W hN hroot slot role q
  let n := firstTreeRoleCount role .external
  have hn : n = 0 := a.vacuum
  let α : Fin n → JetLeg := fun i => (Fin.cast hn i).elim0
  let x : Fin n → Q := fun i => (Fin.cast hn i).elim0
  rw [witnessEndpoint_bareVacuumChoice_eq_contraction a C idx v K]
  have h := witnessEndpoint_quotientAnchoredContraction_le Γ a.family J ht κ s Λ hκ hs hΛ hline
    root pivot anchor K hK N A B hg hA hB (fun i => (a.length i).symm ▸ a.even i) hN hroot
  have hα (b : Fin n → JetLeg) : b = α := funext fun i => (Fin.cast hn i).elim0
  have hx (y : Fin n → Q) : y = x := funext fun i => (Fin.cast hn i).elim0
  rw [Finset.sum_eq_single α
    (fun b _ hb => (hb (hα b)).elim) (fun hz => (hz (Finset.mem_univ _)).elim),
    Finset.sum_eq_single x
      (fun y _ hy => (hy (hx y)).elim) (fun hz => (hz (Finset.mem_univ _)).elim)] at h
  have hw : 1 ≤ finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor x) :=
    Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  have hb := (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr (sq_nonneg s)))
  rw [mul_one] at hb
  have h' := (mul_le_mul_of_nonneg_right hb
    (norm_nonneg (jetKernelOneStepContraction a.family J K α x))).trans h
  have hs₂ : 0 < s ^ 2 := pow_pos hs _
  exact (div_le_iff₀ hs₂).mp (by simpa only [div_eq_inv_mul] using h') |>.trans_eq (mul_comm _ _)

end TiltedIsing.Impl.Transfer
