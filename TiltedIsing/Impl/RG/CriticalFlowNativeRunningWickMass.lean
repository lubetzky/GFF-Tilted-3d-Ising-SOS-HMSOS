-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningAllocations
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWick
import Mathlib.Tactic

/-! # Absolute masses of the signed native Wick rows -/

public section

namespace TiltedIsing.Impl.RG

/-- The fixed-source Wick mass is bounded by the allocation sum on complete
occurrence words. The retained permutation preserves the spatial weight
and jet order. Source slots stay at their prescribed edges throughout the
reindexing (§5.5.1 [`sec:bulk-sources`]). -/
theorem sourceRGOutgoingWickTerm_mass_le_of_restrictedAllocations
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (input : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    {E : Finset CoefficientRgEdge}
    (hRes : ∀ {F} (hFE : F ⊆ E) A, input E (coefficientRgSourceExtend hFE A) = input F A)
    (hA : ∀ n a x, AnalyticAt ℂ (fun t => input E t n a x) 0)
    {s : ℝ} (hs : 0 < s) (κ : ℝ)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (e : Fin m → E)
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (π : Equiv.Perm (Fin d.external)) :
    let count (o : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :=
      Fintype.card {k : Fin m // o k = i}
    ∃ labels : ∀ o i, Fin (count o i) ≃ {k : Fin m // o k = i},
    let row (o : Fin m → Fin (r + 1)) (X : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      let a := fun k => (X (Fin.natAdd (d.pairs + d.pairs) k)).1
      let x := fun k => (X (Fin.natAdd (d.pairs + d.pairs) k)).2
      let B := jetKernelOneStepDatumNormalization d.family *
        renormalizedVertexBBFChannel d.family
          (jetKernelOneStepCovariance g.value (fun k => X (Fin.castAdd d.external k))) h.1.val h.2.val
      s ^ jetWordOrder a * sourceRGFixedMarkOutgoingWeight κ s x (Subtype.val ∘ e) *
        ((‖B‖ / (d.external.factorial : ℝ)) * ∏ i,
          ‖coefficientRgSourceTupleReadout
            (fun F t => sourceRGRawMaskedInput d.family d.mask (fun _ => input F t) i
              (fun l => (X ((d.family.words i).get l)).1) (fun l => (X ((d.family.words i).get l)).2))
            (fun l => (e (labels o i l).val).val)‖)
    let mass (u : (Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) ×
        (Fin d.external → JetLeg × (ℤ × ℤ))) :=
      let a := fun k => (u.2 k).1
      let x := fun k => (u.2 k).2
      s ^ jetWordOrder a * sourceRGFixedMarkOutgoingWeight κ s x (Subtype.val ∘ e) *
        ‖coefficientRgSourceTaylorReadout
          (fun t => sourceRGOutgoingWickTerm g d (fun _ => input E t) a x (π, u.1, h)) e‖
    (∀ o, Summable (row o)) →
    Summable mass ∧ (∑' u, mass u) ≤
      ∑ o, ((∏ i, ((count o i).factorial : ℝ)) / (m.factorial : ℝ)) * ∑' X, row o X := by
  classical
  intro count
  obtain ⟨labels, hAlloc⟩ := sourceRGOutgoingWickTerm_readout_eq_allocations_of_restriction
    g input hRes hA d e
  refine ⟨labels, ?_⟩
  intro row mass hRow
  let Occ := JetLeg × (ℤ × ℤ)
  let I := (Fin (d.pairs + d.pairs) → Occ) × (Fin d.external → Occ)
  let reindex : I ≃ (Fin (d.pairs + d.pairs + d.external) → Occ) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr π.symm (Equiv.refl _))).trans
      (Fin.appendEquiv _ _)
  have hReindex (u : I) : reindex u =
      jetKernelOneStepOccurrences (q := d.pairs) u.1
        ((fun k => (u.2 k).1) ∘ π) ((fun k => (u.2 k).2) ∘ π) := by
    funext k
    refine Fin.addCases ?_ ?_ k
    · intro l
      simp [reindex, jetKernelOneStepOccurrences]
      rfl
    · intro l
      simp [reindex, jetKernelOneStepOccurrences]
      rfl
  let c (o : Fin m → Fin (r + 1)) := (∏ i, ((count o i).factorial : ℝ)) / (m.factorial : ℝ)
  let major (u : I) := ∑ o, c o * row o (reindex u)
  have hMajor : Summable major :=
    summable_sum fun o _ => ((reindex.summable_iff.mpr (hRow o)).mul_left (c o))
  have h₀ (u : I) : 0 ≤ mass u := by
    unfold mass sourceRGFixedMarkOutgoingWeight
    positivity
  have hLe (u : I) : mass u ≤ major u := by
    let a : Fin d.external → JetLeg := fun k => (u.2 k).1
    let x : Fin d.external → ℤ × ℤ := fun k => (u.2 k).2
    let X := jetKernelOneStepOccurrences (q := d.pairs) u.1 (a ∘ π) (x ∘ π)
    let B := jetKernelOneStepDatumNormalization d.family *
      renormalizedVertexBBFChannel d.family (jetKernelOneStepCovariance g.value u.1) h.1.val h.2.val
    let K (owner : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :=
      coefficientRgSourceTupleReadout
        (fun F t => sourceRGRawMaskedInput d.family d.mask (fun _ => input F t) i
          (fun l => (X ((d.family.words i).get l)).1) (fun l => (X ((d.family.words i).get l)).2))
        (fun l => (e (labels owner i l).val).val)
    let W := s ^ jetWordOrder a * sourceRGFixedMarkOutgoingWeight κ s x (Subtype.val ∘ e)
    have hW : 0 ≤ W := by unfold W sourceRGFixedMarkOutgoingWeight; positivity
    change W * ‖coefficientRgSourceTaylorReadout _ e‖ ≤ _
    rw [hAlloc a x π u.1 h]
    change W * ‖((d.external.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)) *
      ((m.factorial : ℂ)⁻¹ * B * ∑ o, ∏ i, ((count o i).factorial : ℂ) * K o i)‖ ≤ _
    simp only [norm_mul, norm_inv, Complex.norm_natCast, firstTree_unitSign_norm, mul_one]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity))
      (by positivity)) hW).trans_eq ?_
    have hExt (k : Fin d.external) : X (Fin.natAdd (d.pairs + d.pairs) k) = u.2 (π k) := by
      simp [X, jetKernelOneStepOccurrences, a, x]
    have hOrder : jetWordOrder (fun k => (u.2 (π k)).1) = jetWordOrder a := jetWordOrder_comp a π
    have hRange : Set.range (fun k => rgIntegerDisplacement (x (π k))) =
        Set.range (fun k => rgIntegerDisplacement (x k)) :=
      π.surjective.range_comp (fun k => rgIntegerDisplacement (x k))
    simp only [major, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    rw [hReindex u]
    change _ = c o * (s ^ jetWordOrder (fun k => (X (Fin.natAdd _ k)).1) *
      sourceRGFixedMarkOutgoingWeight κ s (fun k => (X (Fin.natAdd _ k)).2) (Subtype.val ∘ e) *
        ((‖jetKernelOneStepDatumNormalization d.family *
          renormalizedVertexBBFChannel d.family (jetKernelOneStepCovariance g.value
            (fun k => X (Fin.castAdd d.external k))) h.1.val h.2.val‖ /
              (d.external.factorial : ℝ)) * ∏ i, ‖K o i‖))
    simp only [hExt, hOrder]
    have hWeight :
        sourceRGFixedMarkOutgoingWeight κ s (fun k => (u.2 (π k)).2) (Subtype.val ∘ e) =
          sourceRGFixedMarkOutgoingWeight κ s x (Subtype.val ∘ e) := by
      unfold sourceRGFixedMarkOutgoingWeight
      rw [show Set.range (fun k => rgIntegerDisplacement (u.2 (π k)).2) =
        Set.range (fun k => rgIntegerDisplacement (x k)) from hRange]
    have hCov :
        jetKernelOneStepCovariance g.value
          (fun k : Fin (d.pairs + d.pairs) => X (Fin.castAdd d.external k)) =
          jetKernelOneStepCovariance g.value u.1 := by
      apply congrArg (jetKernelOneStepCovariance g.value (q := d.pairs))
      funext k
      simp [X, jetKernelOneStepOccurrences]
    rw [hWeight]
    let B' := jetKernelOneStepDatumNormalization d.family *
      renormalizedVertexBBFChannel d.family
        (jetKernelOneStepCovariance g.value (fun k => X (Fin.castAdd d.external k))) h.1.val h.2.val
    have hB : B' = B := congrArg (fun M =>
      jetKernelOneStepDatumNormalization d.family *
        renormalizedVertexBBFChannel d.family M h.1.val h.2.val) hCov
    change W * ((d.external.factorial : ℝ)⁻¹ * (((m.factorial : ℝ)⁻¹ * ‖B‖) *
      ‖∏ i, ((count o i).factorial : ℂ) * K o i‖)) =
        c o * (W * ((‖B'‖ / (d.external.factorial : ℝ)) * ∏ i, ‖K o i‖))
    rw [hB]
    rw [norm_prod]
    simp only [c, norm_mul, Complex.norm_natCast, Finset.prod_mul_distrib, div_eq_mul_inv]
    ring_nf
  have hMass := hMajor.of_nonneg_of_le h₀ hLe
  refine ⟨hMass, (hMass.tsum_le_tsum hLe hMajor).trans_eq ?_⟩
  change (∑' u, ∑ o, c o * (row o ∘ reindex) u) = _
  rw [Summable.tsum_finsetSum (fun o _ => ((reindex.summable_iff.mpr (hRow o)).mul_left (c o)))]
  apply Finset.sum_congr rfl
  intro o _
  rw [tsum_mul_left]
  exact congrArg (c o * ·) (reindex.tsum_eq (row o))

end TiltedIsing.Impl.RG
