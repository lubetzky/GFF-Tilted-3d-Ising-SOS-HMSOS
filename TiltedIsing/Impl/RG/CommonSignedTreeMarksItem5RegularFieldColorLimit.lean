-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FieldColorExhaustion

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TaylorWickLimit
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteAssembly
import Mathlib.Tactic

/-! # Regular-color convergence with the actual exterior-dependent cutoff -/

public section

open Classical Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem regularContraction_eq_finite {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (e : SourceWord)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : SourceWord → Raw)
    (V : SourceWord → Fin (r + 1) → Item5InputComponent → Item5InputComponent.Value)
    (hV : ∀ f i, V f i .regular = ⟨U f, none⟩)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    item5CenteredContraction a mask Z e g (fun _ => {.regular}) V l x =
    (e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a *
      ∑ owner : Fin e.length → Fin (r + 1),
        (∏ i, ((subword e owner i).length.factorial : ℂ)) *
        jetKernelOneStepFiniteContraction a g Z
          (sourceRGRawMaskedInput a mask (fun i => U (subword e owner i))) l x := by
  have hsingle :
      (Finset.univ : Finset (Fin (r + 1))).pi (fun _ => ({Item5InputComponent.regular} : Finset _)) =
        {fun _ _ => Item5InputComponent.regular} := by
    ext c
    simp only [Finset.mem_pi, Finset.mem_singleton]
    constructor
    · intro h
      exact funext fun i => funext fun hi => h i hi
    · rintro rfl i hi
      rfl
  simp only [item5CenteredContraction, hsingle, Finset.sum_singleton, hV, item5_centeredRow_regular,
    jetKernelOneStepFiniteContraction_apply]
  apply congrArg (fun z : ℂ => (e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
    jetKernelOneStepDatumNormalization a * z)
  apply Finset.sum_congr rfl
  intro owner _
  apply congrArg (fun z : ℂ => (∏ i, ((subword e owner i).length.factorial : ℂ)) * z)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [item5_bbf_eq_sum_channels _ heven, Finset.mul_sum]
  rfl

private theorem allocate_one {e : SourceWord} (U : SourceWord → Raw) (row : (Fin 1 → Raw) → ℂ) :
    allocate e U row = row (fun _ => U e) := by
  have hs (f : Fin e.length → Fin 1) (i : Fin 1) : subword e f i = e := by
    unfold subword
    have he : ∀ k, f k = i := fun _ => Subsingleton.elim _ _
    simp only [List.ofFn_eq_map, List.filterMap_map, he, ite_true, Function.comp_apply,
      List.filterMap_eq_map']
    rw [← List.ofFn_eq_map, List.ofFn_get]
  simp only [allocate, hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
    Fintype.sum_unique]
  have hn : (e.length.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero e.length
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

private theorem colorContraction_eq_external_sum {p : Fin 2 → ℝ × ℝ} {r n : ℕ}
    (g : JetKernelOneStepPairingData p) (d : JetKernelOneStepColorDatum r)
    (K : Fin r → Raw) (h : d.external = n) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    sourceRGRawColorContraction g r d K n l x =
      (n.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
        (Equiv.Perm.sign π : ℂ) * jetKernelOneStepDatumNormalization d.family *
          jetKernelOneStepContraction d.family g.value (sourceRGRawMaskedInput d.family d.mask K)
            (fun i => l (π (Fin.cast h i))) (fun i => x (π (Fin.cast h i))) := by
  subst n
  change sourceRGRawSector (n := d.external)
    (jetKernelOneStepAlternatingContraction d.family g.value (sourceRGRawMaskedInput d.family d.mask K))
      d.external l x = _
  rw [sourceRGRawSector, dite_eq_left rfl]
  simp only [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
    jetKernelOneStepNormalizedContraction, Fin.cast_refl, id, mul_assoc]
  rfl

/-- The complete regular color, with its center window recomputed at each
exterior permutation, converges to the production color on exhaustion.
This applies to Taylor shells and to shell zero on either chart. -/
theorem Item5FieldColor.tendsto_finiteCoefficient_regular_of_dominated
    {D : KernelChart} {j n : ℕ} (d : Item5FieldColor (n + 1))
    (VF : Item5Cutoff → Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (g : JetKernelOneStepPairingData D.p)
    (U : SourceWord → Raw) (e : SourceWord) (l : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → Pt)
    (hreg : D.loc = .taylor ∨ j = 0)
    (hinput : ∀ f k a y, Tendsto (fun F => (VF F).prepared H Γ f k a y) Item5Cutoff.exhaustion
      (𝓝 (U f k a y))) :
    let c := d.datum
    let lπ (π : Equiv.Perm (Fin (n + 1))) (i : Fin c.external) := l (π (Fin.cast d.external_eq i))
    let xπ (π : Equiv.Perm (Fin (n + 1))) (i : Fin c.external) := x (π (Fin.cast d.external_eq i))
    ∀ (B : (Fin e.length → Fin (d.siblings + 1)) → Equiv.Perm (Fin (n + 1)) →
        (Fin (c.pairs + c.pairs) → JetLeg × Pt) → ℝ),
      (∀ owner π, Summable (B owner π)) → (∀ owner π z, 0 ≤ B owner π z) →
      (∀ owner π, ∀ᶠ F : Item5Cutoff in Item5Cutoff.exhaustion,
        ∀ z ∈ (F.1.lattice j).internalAt (xπ π) c.pairs,
          ‖jetKernelOneStepInputProduct c.family
              (sourceRGRawMaskedInput c.family c.mask
                (fun i => (VF F).prepared H Γ (subword e owner i)))
                (jetKernelOneStepOccurrences z (lπ π) (xπ π)) *
            renormalizedVertexCumulant c.family (jetKernelOneStepCovariance g.value z)‖ ≤ B owner π z) →
      Tendsto (fun F => d.finiteCoefficient (VF F) H Γ (F.1.lattice j) g e l x)
        Item5Cutoff.exhaustion (𝓝 (d.productionCoefficient g U e l x)) := by
  intro c lπ xπ B hB hB₀ hdom
  let Z (π : Equiv.Perm (Fin (n + 1))) (F : Item5Cutoff) :=
    (F.1.lattice j).internalAt (xπ π) c.pairs
  let K (A : SourceWord → Raw) (owner : Fin e.length → Fin (d.siblings + 1)) :=
    sourceRGRawMaskedInput c.family c.mask (fun i => A (subword e owner i))
  have hz (π : Equiv.Perm (Fin (n + 1))) : Tendsto (Z π) Item5Cutoff.exhaustion atTop :=
    Item5Cutoff.tendsto_centers_at j c.pairs (xπ π) (Fin.cast d.external_eq.symm 0)
  have hK (owner : Fin e.length → Fin (d.siblings + 1)) (i : Fin (d.siblings + 1)) (a y) :
      Tendsto (fun F => K ((VF F).prepared H Γ) owner i a y) Item5Cutoff.exhaustion
        (𝓝 (K U owner i a y)) := by
    simp only [K, sourceRGRawMaskedInput]
    split
    · exact hinput _ _ _ _
    · exact tendsto_const_nhds
  have hlim (owner : Fin e.length → Fin (d.siblings + 1)) (π : Equiv.Perm (Fin (n + 1))) :=
    tendsto_finiteContraction_of_dominated c.family g.value (Z π) (hz π)
      (fun F => K ((VF F).prepared H Γ) owner) (K U owner) (hK owner) (lπ π) (xπ π)
      (B owner π) (hB owner π) (hB₀ owner π) (hdom owner π)
  let w (owner : Fin e.length → Fin (d.siblings + 1)) (π : Equiv.Perm (Fin (n + 1))) :=
    ((n + 1).factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ) * (e.length.factorial : ℂ)⁻¹ *
      ((d.siblings + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization c.family *
        (∏ i, ((subword e owner i).length.factorial : ℂ))
  have hsum := tendsto_finsetSum Finset.univ fun π _ =>
    tendsto_finsetSum Finset.univ fun owner _ => (tendsto_const_nhds (x := w owner π)).mul (hlim owner π)
  have hsplit : ¬ (D.loc = .sine ∧ j ≠ 0) := by
    rcases hreg with ht | h0
    · simp [ht]
    · simp [h0]
  have hF (F : Item5Cutoff) :
      d.finiteCoefficient (VF F) H Γ (F.1.lattice j) g e l x =
        ∑ π, ∑ owner, w owner π * jetKernelOneStepFiniteContraction c.family g.value (Z π F)
          (K ((VF F).prepared H Γ) owner) (lπ π) (xπ π) := by
    have heven (i : Fin (d.siblings + 1)) : Even (c.family.words i).length := by
      rw [c.length]
      exact c.even i
    have hselection : Item5CenteredState.selection D j = fun _ => {.regular} := by
      funext f
      simp only [Item5CenteredState.selection, ← and_assoc, hsplit, false_and, ite_false]
    have hV (f : SourceWord) (i : Fin (d.siblings + 1)) :
        (VF F).component H Γ f .regular = ⟨(VF F).prepared H Γ f, none⟩ := by
      simp only [Item5CenteredState.component, ← and_assoc, hsplit, false_and, ite_false]
    simp only [Item5FieldColor.finiteCoefficient, jetKernelOneStepAlternating, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    change _ * (_ * item5CenteredContraction c.family c.mask (Z π F)
        e g.value (Item5CenteredState.selection D j) (fun f _ => (VF F).component H Γ f)
        (lπ π) (xπ π)) = _
    rw [hselection, regularContraction_eq_finite c.family heven c.mask (Z π F) e g.value
      ((VF F).prepared H Γ) (fun f _ => (VF F).component H Γ f) hV (lπ π) (xπ π)]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro owner _
    unfold w K
    ac_rfl
  have hProd :
      (∑ π, ∑ owner, w owner π *
          jetKernelOneStepContraction c.family g.value (K U owner) (lπ π) (xπ π)) =
        d.productionCoefficient g U e l x := by
    have halloc :
        d.productionCoefficient g U e l x = ((d.siblings + 1).factorial : ℂ)⁻¹ *
           allocate e U (fun A => sourceRGRawColorContraction g (d.siblings + 1) c A (n + 1) l x) := by
      cases d <;> simp only [Item5FieldColor.productionCoefficient, Item5FieldColor.siblings,
        c, Item5FieldColor.datum, allocate_one, Nat.zero_add, Nat.factorial_one, Nat.cast_one,
        inv_one, one_mul, add_assoc]
    rw [halloc]
    simp only [allocate, colorContraction_eq_external_sum g c _ (show c.external = n + 1 from d.external_eq), Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro owner _
    apply Finset.sum_congr rfl
    intro π _
    unfold w K lπ xπ
    ac_rfl
  rw [← hProd]
  exact hsum.congr fun F => (hF F).symm

end TiltedIsing.Impl.RG.Packet3
