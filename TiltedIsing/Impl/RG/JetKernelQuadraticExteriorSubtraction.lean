-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuadraticSectorSelection
import Mathlib.Tactic

/-! # Exterior assembly of complete quadratic subtraction
 All output words and all anchors are retained.
The sole summable occurrence is transported through every exterior permutation.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Full quadratic remainder subtraction on reduced input. Reduction is
an exact coefficient property here; the physical null-sector theorem
supplies it for the general-input assembly. -/
theorem JetKernel.FiniteAt.quadratic_trimRemainder_lowForm_subtraction_of_reduce_eq
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hred : K.reduce = K) (D : InfraredShellData) (k : ℕ)
    (hd : JetSamplingKernel.Valid D k) (hRpos : 0 < R)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hRπ : R < Real.pi)
    (φ : JetLowFamily R 2) (hφ : φ.SummableFirst) :
    (JetKernel.ofRelative p (K.trimRelativeCoefficients D k)).lowForm 0 φ =
      K.removedSectors.lowForm 0 φ -
        (JetKernel.localize p (infraredScale D k) (K.localReadout (infraredScale D k))).lowForm 0 φ := by
  let L := JetKernel.localize p (infraredScale D k) (K.localReadout (infraredScale D k))
  let f := K.trimRelativeCoefficients D k
  let g := fun (n : ℕ) (a : Fin (n+1) → JetLeg) (z : RGAnchoredPositionTuple n) => K.removedSectors.value (n+1) a z.val
  let d := fun (n : ℕ) (a : Fin (n+1) → JetLeg) (z : RGAnchoredPositionTuple n) => L.value (n+1) a z.val
  have hf (a : Fin 2 → JetLeg) : Summable (fun z : RGAnchoredPositionTuple 1 => ‖f 1 a z‖) :=
    hK.trimRelativeCoefficients_summable_norm hκ hρ hs D k hd 1 a
  have hg (a : Fin 2 → JetLeg) : Summable (fun z : RGAnchoredPositionTuple 1 => ‖g 1 a z‖) := by
    apply (hK.pinned_summable hκ.le hρ hs 0 a).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro z
    dsimp only [g]
    rw [K.removedSectors_value]
    split_ifs
    · simp only [norm_zero]; exact norm_nonneg _
    · exact le_rfl
  have ht : 0 < infraredScale D k := div_pos D.dStar.property (by positivity)
  have hL : L.FiniteAt κ ρ (infraredScale D k) := JetKernel.localize_finiteAt p κ ρ _ _
  have hdrel (a : Fin 2 → JetLeg) : Summable (fun z : RGAnchoredPositionTuple 1 => ‖d 1 a z‖) :=
    hL.pinned_summable hκ.le hρ ht 0 a
  have hh := JetKernel.ofRelative_lowForm_sub_of_anchor_traces p f g d 0 φ hφ hf hg hdrel (by
    intro π α ha
    let ψ := fun i : Fin 2 => φ (π i) (α i)
    by_cases hnc : ¬ jetCrossQuadratic (fun i => (α i,JetMultiIndex.zero))
    · have hmom := jetQuadratic_balanced_not_cross_momentum p α ha.2 hnc
      have hchar (x : ℤ × ℤ) :
          renormalizedLatticeCharacter (jetWordMomentum p (fun i => (α i,JetMultiIndex.zero))) x = 1 := by
        rw [hmom]
        simp [renormalizedLatticeCharacter, sourceMomentumDot]
      simp only [hchar, one_mul]
      change (∑' x : ℤ × ℤ, ∑ m : Fin 2 → JetMultiIndex, ∑' z : RGAnchoredPositionTuple 1,
        K.trimRelativeCoefficients D k 1 (fun i => (α i,m i)) z *
          jetTranslatedJetProduct ψ m (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ) z.val) =
        (∑' x : ℤ × ℤ, K.removedSectors.quadraticPinnedPairing α ψ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)) -
        ∑' x : ℤ × ℤ, L.quadraticPinnedPairing α ψ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)
      simp_rw [K.trimRelativeCoefficients_quadratic_pinned_pairing D k α hnc,
        K.removedSectors_quadratic_pinned_pairing α hnc]
      have hF := jetRestoreRelative_label_trace_summable p f 0 (fun i => φ (π i)) α ha
        (jetRestoreRelative_permuted_tests_summable_norm p f 0 φ hφ hf π)
      have hG := jetRestoreRelative_label_trace_summable p g 0 (fun i => φ (π i)) α ha
        (jetRestoreRelative_permuted_tests_summable_norm p g 0 φ hφ hg π)
      have hLoc := jetRestoreRelative_label_trace_summable p d 0 (fun i => φ (π i)) α ha
        (jetRestoreRelative_permuted_tests_summable_norm p d 0 φ hφ hdrel π)
      simp only [hchar,one_mul] at hF hG hLoc
      change Summable (fun x : ℤ × ℤ => ∑ m : Fin 2 → JetMultiIndex, ∑' z : RGAnchoredPositionTuple 1,
        K.trimRelativeCoefficients D k 1 (fun i => (α i,m i)) z *
          jetTranslatedJetProduct ψ m (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ) z.val) at hF
      simp_rw [K.trimRelativeCoefficients_quadratic_pinned_pairing D k α hnc] at hF
      change Summable (fun x : ℤ × ℤ => K.removedSectors.quadraticPinnedPairing α ψ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)) at hG
      simp_rw [K.removedSectors_quadratic_pinned_pairing α hnc] at hG
      change Summable (fun x : ℤ × ℤ => L.quadraticPinnedPairing α ψ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)) at hLoc
      have hside : (∀ m, Summable (fun x : ℤ × ℤ => ‖((ψ 0).jet m).latticeValue x‖)) ∨
          (∀ m, Summable (fun x : ℤ × ℤ => ‖((ψ 1).jet m).latticeValue x‖)) := by
        have hp : π 0 = 0 ∨ π 1 = 0 := by
          obtain ⟨i,hi⟩ := π.surjective 0
          fin_cases i
          · exact Or.inl hi
          · exact Or.inr hi
        rcases hp with hp | hp
        · left; intro m
          simpa only [ψ,hp,JetLowFamily.jetValue,JetLowFunction.latticeValue] using hφ (α 0,m)
        · right; intro m
          simpa only [ψ,hp,JetLowFamily.jetValue,JetLowFunction.latticeValue] using hφ (α 1,m)
      have hparts (e : Fin 2) := (ψ 0).summationByParts_either (ψ 1) hRpos hRπ hside e
      rcases jetQuadratic_balanced_not_cross_cases α ha.2 hnc with ⟨w,hα⟩ | ⟨w,hα⟩
      · subst α
        exact hK.quadratic_canonical_anchor_subtraction_of_parts hκ hρ hs w ψ D k hd hR hRπ.le hparts hF hG hLoc
      · subst α
        exact hK.quadratic_reverse_anchor_subtraction_of_parts hκ hρ hs w ψ D k hd hR hRπ.le hparts hF hG hLoc
    · have hc : jetCrossQuadratic (fun i => (α i,JetMultiIndex.zero)) := not_not.mp hnc
      have hcm (m : Fin 2 → JetMultiIndex) : jetCrossQuadratic (fun i => (α i,m i)) := hc
      have hz (m : Fin 2 → JetMultiIndex) (z : RGAnchoredPositionTuple 1) :
          K.value 2 (fun i => (α i,m i)) z.val = 0 := by
        rw [← hred]
        simp only [JetKernel.reduce,if_pos (hcm m)]
      simp only [f,g,d,L,K.trimRelativeCoefficients_quadratic,if_pos (hcm _),
        K.removedSectors_value,hz,ite_self,JetKernel.localize_value_cross p _ _ _ (hcm _) _,
        zero_mul,tsum_zero,Finset.sum_const_zero,mul_zero,sub_zero])
  change (JetKernel.ofRelative p f).lowForm 0 φ =
    (JetKernel.ofRelative p (fun n a z => K.removedSectors.value (n+1) a z.val)).lowForm 0 φ -
      (JetKernel.ofRelative p (fun n a z => L.value (n+1) a z.val)).lowForm 0 φ at hh
  rw [K.removedSectors.ofRelative_value,L.ofRelative_value] at hh
  exact hh

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.FiniteAt.quadratic_trimRemainder_lowForm_subtraction_of_reduce_eq`

```lean
theorem JetKernel.FiniteAt.quadratic_trimRemainder_lowForm_subtraction_of_reduce_eq
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s R: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (hred: K.reduce = K) (D: InfraredShellData) (k: ℕ)
 (hd: JetSamplingKernel.Valid D k) (hRpos: 0 < R)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hRπ : R < Real.pi)
 (φ : JetLowFamily R 2) (hφ : φ.SummableFirst):
 (JetKernel.ofRelative p (K.trimRelativeCoefficients D k)).lowForm 0 φ =
 K.removedSectors.lowForm 0 φ -
 (JetKernel.localize p (infraredScale D k) (K.localReadout (infraredScale D k))).lowForm 0 φ
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
