-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairJoint
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareOrderedSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairSupport
import Mathlib.Tactic

/-! # Sum of raw unary colour masks at fixed retained sites -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Coefficient of a unary colour datum on a fixed retained tuple.
The identity precedes its outer low form and can be used inside a second
contraction before either spatial sum is reordered. -/
private theorem unaryColour_value_eq_maskedDet
    (g : JetKernelOneStepPairingData chartCellFermi) (d : JetKernelOneStepColorDatum 1)
    (K : JetKernel chartCellFermi) (α : Fin d.external → JetLeg)
    (x : Fin d.external → Position) :
    let m := d.pairs
    let N := d.external
    let f := m + m + N
    (JetKernel.oneStepColorContraction g 1 d (fun _ => K)).value N α x =
      (printedPreparedFibreFactor f * pairNormalization m) *
        ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) *
          ∑' z : Fin (m + m) → JetLeg × Position,
            let v := jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)
            if d.mask 0 (fun j => (v ((d.family.words 0).get j)).1) then
              K.value f (fun j => (v j).1) (fun j => (v j).2) *
                (jetKernelOneStepCovariance g.value z).det
            else 0 := by
  classical
  intro m N f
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

/-- The raw input coefficient times the fast determinant at fixed retained sites. -/
@[expose] noncomputable def printedPreparedUnaryFixedSiteRow {m N : ℕ}
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    (v : Fin N → JetLeg × Position) (z : Fin (m + m) → JetLeg × Position) : ℂ :=
  let V := Fin.append z v
  K.value (m + m + N) (fun j => (V j).1) (fun j => (V j).2) *
    (jetKernelOneStepCovariance g.value z).det

private theorem unaryFixedSiteRow_summable {m N : ℕ}
    (K : JetKernel chartCellFermi) (j₀ : Fin N)
    (hK : ∀ i x, {v : Fin (m + m + N) → JetLeg × Position |
      (v i).2 = x ∧ K.value (m + m + N) (fun j => (v j).1) (fun j => (v j).2) ≠ 0}.Finite)
    (v : Fin N → JetLeg × Position) (f : (Fin (m + m) → JetLeg × Position) → ℂ) :
    Summable (fun z =>
      K.value (m + m + N) (fun j => (Fin.append z v j).1) (fun j => (Fin.append z v j).2) * f z) := by
  let U (z : Fin (m + m) → JetLeg × Position) := Fin.append z v
  have hU : Function.Injective U := by
    intro y z h
    funext j
    simpa only [U, Fin.append_left] using congrFun h (Fin.castAdd N j)
  let F (z : Fin (m + m) → JetLeg × Position) :=
    K.value (m + m + N) (fun j => (U z j).1) (fun j => (U z j).2) * f z
  have hF : (Function.support F).Finite := by
    refine ((hK (Fin.natAdd (m + m) j₀) (v j₀).2).preimage hU.injOn).subset ?_
    intro z hz
    exact ⟨congrArg Prod.snd (Fin.append_right z v j₀), (mul_ne_zero_iff.mp hz).1⟩
  exact summable_of_ne_finset_zero (s := hF.toFinset) (fun z hz => by
    by_contra hf
    exact hz (hF.mem_toFinset.mpr hf))

private theorem unaryColour_value_reindex {m N : ℕ}
    (g : JetKernelOneStepPairingData chartCellFermi) (d : JetKernelOneStepColorDatum 1)
    (hm : d.pairs = m) (hN : d.external = N)
    (K : JetKernel chartCellFermi) (v : Fin N → JetLeg × Position) :
    let hc : d.pairs + d.pairs + d.external = m + m + N := by rw [hm, hN]
    (JetKernel.oneStepColorContraction g 1 d (fun _ => K)).value N
        (fun j => (v j).1) (fun j => (v j).2) =
      (printedPreparedFibreFactor (m + m + N) * pairNormalization m) *
        ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) *
          ∑' z : Fin (m + m) → JetLeg × Position,
            if d.mask 0 (fun j => (Fin.append z (v ∘ π)
              (Fin.cast hc ((d.family.words 0).get j))).1)
            then printedPreparedUnaryFixedSiteRow g K (v ∘ π) z else 0 := by
  subst m N
  exact unaryColour_value_eq_maskedDet g d K (fun j => (v j).1) (fun j => (v j).2)

private theorem unaryFixedSiteRow_withMask_summable {m N : ℕ}
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    (j₀ : Fin N) (v : Fin N → JetLeg × Position)
    (hK : ∀ i x, {u : Fin (m + m + N) → JetLeg × Position |
      (u i).2 = x ∧ K.value (m + m + N) (fun j => (u j).1) (fun j => (u j).2) ≠ 0}.Finite)
    (P : (Fin (m + m) → JetLeg × Position) → Prop) [DecidablePred P] :
    Summable (fun z => if P z then printedPreparedUnaryFixedSiteRow g K v z else 0) := by
  refine (unaryFixedSiteRow_summable K j₀ hK v
    (fun z => if P z then (jetKernelOneStepCovariance g.value z).det else 0)).congr ?_
  intro z
  by_cases h : P z <;> simp only [h, ite_true, ite_false, printedPreparedUnaryFixedSiteRow, mul_zero]

private theorem unaryFixedSiteRow_perm {m N : ℕ}
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    (π : Equiv.Perm (Fin N)) (v : Fin N → JetLeg × Position) (z : Fin (m + m) → JetLeg × Position) :
    printedPreparedUnaryFixedSiteRow g K (v ∘ π) z = (Equiv.Perm.sign π : ℂ) * printedPreparedUnaryFixedSiteRow g K v z := by
  let σ := Equiv.Perm.sumCongr (Equiv.refl (Fin (m + m))) π
  let E := finSumFinEquiv (m := m + m) (n := N)
  let τ := E.permCongr σ
  let V := Fin.append z v
  have hv (j : Fin (m + m + N)) : Fin.append z (v ∘ π) j = V (τ j) := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp [τ, σ, E, V, Equiv.permCongr_apply]
    · simp [τ, σ, E, V, Equiv.permCongr_apply]
  have hτ : Equiv.Perm.sign τ = Equiv.Perm.sign π := by
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, one_mul]
  unfold printedPreparedUnaryFixedSiteRow
  simp_rw [hv]
  let α (j : Fin (m + m + N)) := (V j).1
  let x (j : Fin (m + m + N)) := (V j).2
  let c := (jetKernelOneStepCovariance g.value z).det
  change K.value _ (α ∘ τ) (x ∘ τ) * c = (Equiv.Perm.sign π : ℂ) * (K.value _ α x * c)
  rw [K.antisymmetric _ α x τ, hτ, mul_assoc]

end TiltedIsing.Impl.Reference.GMT17Printed
