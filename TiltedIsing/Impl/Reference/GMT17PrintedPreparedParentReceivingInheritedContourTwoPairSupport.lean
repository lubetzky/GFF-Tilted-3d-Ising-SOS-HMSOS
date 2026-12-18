-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourFinite
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourFinite
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePacket
import TiltedIsing.Impl.RG.JetKernelOneStepWickFubini
import Mathlib.Tactic

/-! # Finite internal sums at a fixed retained contour slot -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Once one retained position is fixed, the complete bare coefficient has
finite support in the full tuple of labels and positions. The fixed slot
can belong to the final retained block of a two-shell contraction. -/
theorem printedPreparedBareTerm_finite_fixedSlot (a : ℝ) (e : BareEndpoint)
    (i : Fin (2 * (e.degree + 1))) (x₀ : Position) :
    let n := 2 * (e.degree + 1)
    let K := printedPreparedBareTerm a e
    {v : Fin n → JetLeg × Position |
      (v i).2 = x₀ ∧ K.value n (fun j => (v j).1) (fun j => (v j).2) ≠ 0}.Finite := by
  classical
  intro n K
  let σ := Equiv.swap (0 : Fin n) i
  let U (α : Fin n → JetLeg) :=
    {u : {x : Fin n → Position // x 0 = 0} | K.value n α u.val ≠ 0}
  have hU (α : Fin n → JetLeg) : (U α).Finite := bareContour_pinned_support a e α
  let Y (α : Fin n → JetLeg) (u : {x : Fin n → Position // x 0 = 0}) :
      Fin n → JetLeg × Position :=
    fun j => (α (σ.symm j), u.val (σ.symm j) + x₀)
  refine ((Set.finite_univ (α := Fin n → JetLeg)).biUnion
    (fun α _ => (hU α).image (Y α))).subset ?_
  intro v hv
  let α (j : Fin n) := (v (σ j)).1
  let u : {x : Fin n → Position // x 0 = 0} := ⟨fun j => (v (σ j)).2 - x₀, by
    change (v (Equiv.swap 0 i 0)).2 - x₀ = 0
    rw [Equiv.swap_apply_left, hv.1, sub_self]⟩
  refine Set.mem_iUnion₂.mpr ⟨α, Set.mem_univ α, u, ?_, ?_⟩
  · intro hz
    apply hv.2
    have hperm := K.antisymmetric n (fun j => (v j).1) (fun j => (v j).2) σ
    have ht := K.translate n α u.val x₀
    have hu : (fun j => u.val j + x₀) = fun j => (v (σ j)).2 :=
      funext fun j => sub_add_cancel _ _
    rw [hu, hz, zero_mul] at ht
    have hzero := hperm.symm.trans ht
    have hsign : (Equiv.Perm.sign σ : ℂ) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    exact (mul_eq_zero.mp hzero).resolve_left hsign
  · funext j
    simp [Y, α, u]

/-- The summable majorant for a bare coefficient with any fixed
retained block. Every additional factor can be kept inside the term,
including both signed fast covariance entries. -/
theorem printedPreparedBareTerm_summable_internal_of_fixedSlot
    (a : ℝ) (e : BareEndpoint) {m N : ℕ} (hN : 0 < N)
    (hn : m + N = 2 * (e.degree + 1)) (α : Fin N → JetLeg) (x : Fin N → Position)
    (f : (Fin m → JetLeg × Position) → ℂ) :
    let v (y : Fin m → JetLeg × Position) (j : Fin (2 * (e.degree + 1))) :=
      Fin.append y (fun i => (α i, x i)) (Fin.cast hn.symm j)
    Summable (fun y =>
      (printedPreparedBareTerm a e).value _ (fun j => (v y j).1) (fun j => (v y j).2) * f y) := by
  classical
  intro v
  let j₀ : Fin N := ⟨0, hN⟩
  let i := Fin.cast hn (Fin.natAdd m j₀)
  have hv (y : Fin m → JetLeg × Position) : (v y i).2 = x j₀ := by
    simp only [v, i, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right]
  have hinj : Function.Injective v := by
    intro y z h
    funext j
    have hj := congrFun h (Fin.cast hn (Fin.castAdd N j))
    simpa only [v, Fin.cast_cast, Fin.cast_eq_self, Fin.append_left] using hj
  let F (y : Fin m → JetLeg × Position) :=
    (printedPreparedBareTerm a e).value _ (fun j => (v y j).1) (fun j => (v y j).2) * f y
  have hF : (Function.support F).Finite := by
    refine ((printedPreparedBareTerm_finite_fixedSlot a e i (x j₀)).preimage hinj.injOn).subset ?_
    intro y hy
    change (v y i).2 = x j₀ ∧
      (printedPreparedBareTerm a e).value _ (fun j => (v y j).1) (fun j => (v y j).2) ≠ 0
    exact ⟨hv y, (mul_ne_zero_iff.mp hy).1⟩
  exact summable_of_ne_finset_zero (s := hF.toFinset) (fun y hy => by
    by_contra hf
    exact hy (hF.mem_toFinset.mpr hf))

private theorem unary_normalizedContraction_eq_maskedDet
    {m N : ℕ} (A : GaussianOccurrenceFamily (Fin 1) (m + m + N))
    (heven : ∀ j, Even (A.words j).length) (K : JetKernel chartCellFermi)
    (mask : (j : Fin 1) → (Fin (A.words j).length → JetLeg) → Prop)
    (g : JetKernelOneStepPairingData chartCellFermi) (α : Fin N → JetLeg) (x : Fin N → Position) :
    let f := m + m + N
    jetKernelOneStepNormalizedContraction A g.value (jetKernelOneStepMaskedInput A mask (fun _ => K)) α x =
      (jetKernelOneStepDatumNormalization A * pairNormalization m) *
        ∑' z : Fin (m + m) → JetLeg × Position,
          let v := jetKernelOneStepOccurrences z α x
          if mask 0 (fun j => (v ((A.words 0).get j)).1) then
            K.value f (fun j => (v j).1) (fun j => (v j).2) *
              (jetKernelOneStepCovariance g.value z).det
          else 0 := by
  classical
  intro f
  let P := jetKernelOneStepMaskedInput A mask (fun _ => K)
  let U (v : Fin f → JetLeg × Position) (z : Fin (m + m) → JetLeg × Position) :=
    if mask 0 (fun j => (v ((A.words 0).get j)).1) then
      K.value f (fun j => (v j).1) (fun j => (v j).2) * (jetKernelOneStepCovariance g.value z).det
    else 0
  have hrow (z : Fin (m + m) → JetLeg × Position) :
      let v := jetKernelOneStepOccurrences z α x
      jetKernelOneStepInputProduct A P v * renormalizedVertexCumulant A
        (jetKernelOneStepCovariance g.value z) = pairNormalization m * U v z := by
    intro v
    have hp : (fun j => v (Fin.castAdd N j)) = z := by
      funext j
      simp only [v, jetKernelOneStepOccurrences, Fin.append_left]
    have h := unary_masked_wick_sum A K mask g.value v
    rw [hp] at h
    have hsum :
        jetKernelOneStepInputProduct A P v * renormalizedVertexCumulant A
          (jetKernelOneStepCovariance g.value z) =
        ∑ σ : Equiv.Perm (Fin m), A.wickSign * jetWickMatchingTerm A g.value P σ v := by
      rw [jetKernelOneStep_cumulant_eq_wick_graph_sum A heven, ← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      simp only [jetWickMatchingTerm, hp, unary_matching_connected, ite_true]
      ring
    exact hsum.trans h
  unfold jetKernelOneStepNormalizedContraction jetKernelOneStepContraction
  change jetKernelOneStepDatumNormalization A *
    (∑' z, jetKernelOneStepInputProduct A P (jetKernelOneStepOccurrences z α x) *
      renormalizedVertexCumulant A (jetKernelOneStepCovariance g.value z)) = _
  simp_rw [hrow]
  rw [tsum_mul_left, mul_assoc]

/-- Coefficient of a raw canonical unary datum on a fixed retained tuple.
The identity precedes its outer low form and can be used inside a second
contraction before either spatial sum is reordered. -/
theorem printedPreparedUnary_value_eq_maskedDet
    (g : JetKernelOneStepPairingData chartCellFermi) (i : JetKernelOneStepCanonicalSelfIndex)
    (K : JetKernel chartCellFermi) (α : Fin i.datum.external → JetLeg)
    (x : Fin i.datum.external → Position) :
    let d := i.datum
    let m := d.pairs
    let N := d.external
    let f := m + m + N
    (JetKernel.oneStepCanonicalSelf g i K).value N α x =
      (printedPreparedFibreFactor f * pairNormalization m) *
        ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) *
          ∑' z : Fin (m + m) → JetLeg × Position,
            let v := jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)
            if d.mask 0 (fun j => (v ((d.family.words 0).get j)).1) then
              K.value f (fun j => (v j).1) (fun j => (v j).2) *
                (jetKernelOneStepCovariance g.value z).det
            else 0 := by
  classical
  intro d m N f
  let A : GaussianOccurrenceFamily (Fin 1) (m + m + N) := d.family
  let P := jetKernelOneStepMaskedInput A d.mask (fun _ => K)
  have hEven (j : Fin 1) : Even (A.words j).length := (d.length j).symm ▸ d.even j
  have hnorm : jetKernelOneStepDatumNormalization A =
      (N.factorial : ℂ) / (f.factorial : ℂ) := by
    rw [jetKernelOneStepDatumNormalization, Fin.prod_univ_one, jetKernelOneStep_single_word_length]
  have hfactor : (N.factorial : ℂ)⁻¹ * (jetKernelOneStepDatumNormalization A * pairNormalization m) =
      printedPreparedFibreFactor f * pairNormalization m := by
    rw [hnorm, printedPreparedFibreFactor]
    have hn : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
    field_simp
  change (JetKernel.oneStepColorContraction g 1 d (fun _ => K)).value N α x = _
  rw [JetKernel.oneStepColorContraction_value]
  change jetKernelOneStepAlternatingContraction A g.value P α x = _
  unfold jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
  have h := unary_normalizedContraction_eq_maskedDet A hEven K d.mask g
  change ∀ (β : Fin N → JetLeg) (y : Fin N → Position),
    jetKernelOneStepNormalizedContraction A g.value P β y = _ at h
  simp_rw [h]
  have hcomm (π : Equiv.Perm (Fin N)) (v : ℂ) :
      (Equiv.Perm.sign π : ℂ) * ((jetKernelOneStepDatumNormalization A * pairNormalization m) * v) =
        (jetKernelOneStepDatumNormalization A * pairNormalization m) * ((Equiv.Perm.sign π : ℂ) * v) := by
    ring
  simp_rw [hcomm, ← Finset.mul_sum]
  rw [← mul_assoc, hfactor]
  rfl

end TiltedIsing.Impl.Reference.GMT17Printed
