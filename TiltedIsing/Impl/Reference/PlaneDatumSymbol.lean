-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneOrderedSymbolT
public import TiltedIsing.Impl.Reference.PlaneLabelPerms
public import TiltedIsing.Impl.Reference.SelectedShellSupport
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickProjectedPhase
import Mathlib.Tactic

/-! # The symbol of the contraction of one selection datum, expanded in labels

Step (b4-datum). For the selected chart, the symbol of the masked contraction of one
datum with the input kernels `K v` is the alternation of the Wick sign times the lattice routed sum
(`oneStepMaskedContraction_symbol_eq_latticeRoutedSumT`). If every `K v` satisfies the plane leaf
invariant, the symbol is the sum over the tuples of labels of the alternation of the signed
slot-permutation sums (`oneStepMaskedContraction_symbol_hasSum_labels`). -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51

/-- A tuple of momenta in the adapted region at conserved total momentum is on the physical
carrier of the enlarged sampling radius. -/
theorem jetPhysicalCarrier_of_adapted (D : AdaptedInfraredCutoffData) (j : ℕ) {n : ℕ}
    (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (hu : ∀ i, momentumNorm (D.A (u i)) < 2 * infraredScale D.shell j)
    (hc : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0) :
    JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) α u := by
  refine ⟨fun i => ?_, ?_⟩
  · let z : ℂ := ⟨(u i).1, (u i).2⟩
    have hz : z ∈ jetAdaptedLowRegion D j := by
      change momentumNorm (D.A (z.re, z.im)) ≤ 2 * infraredScale D.shell j
      exact (hu i).le
    have h := jetAdaptedLowRegion_subset_enlargedBall D j hz
    rw [Metric.mem_closedBall, dist_zero_right] at h
    simpa only [z, ← jetKernelOneStep_momentumNorm] using h
  · rw [hc]
    exact ⟨0, 0, by ext <;> simp⟩

section Datum

variable {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
  {b₀ : ℝ} (B : VacuumPacketOneMember W support s b₀)
  (i : W.weights × DressedSourceParameter s.val b₀) (z : ℕ → ℂ) (j : ℕ)

/-- The symbol of the masked contraction of one selection datum with retained degree `t = m + 2`
is the alternation over the output of the Wick sign times the lattice routed sum with the symbols
of the input kernels as leaves. -/
theorem oneStepMaskedContraction_symbol_eq_latticeRoutedSumT (hz : ‖z j‖ < 1)
    {r q t m : ℕ} [Nonempty (Fin r)] (hm : m + 2 = t)
    (A : GaussianOccurrenceFamily (Fin r) (q + q + t)) (ht2 : 2 ≤ t)
    (heven : ∀ v, Even (A.words v).length)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel (packet7C3SelectedChart B i).shell.p)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) κ s' c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hK : ∀ v, (K v).FiniteAt κ ρ s')
    (hExact : ∀ v, (K v).ExactMomentumSupport
      (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j)
    (hcons : ∑ k, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u k = 0) :
    let D := packet7C3SelectedChart B i
    let g := sourceRGShellPairing D (criticalComplexShells D z true j)
    let M (v : Fin r) (c : Fin (A.words v).length → JetLeg) :=
      mask v (fun k => (c (Fin.cast (hd v).symm k)).1)
    (JetKernel.oneStepMaskedContraction g A ht2 heven M K).symbol (m + 1) α u =
      (t.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin t), (Equiv.Perm.sign π : ℂ) *
        (A.wickSign * latticeRoutedSumT D z j (by omega) A
          (fun k => α (finCongr hm.symm (π k))) (fun k => u (finCongr hm.symm (π k))) d hd
          (fun v β' p' => (K v).symbol (d v + 1) β' p') mask) := by
  subst hm
  intro D g M
  let pivot (v : Fin r) : Fin (A.words v).length := ⟨0, by rw [hd]; omega⟩
  have hword (v : Fin r) : 2 ≤ (A.words v).length := by rw [hd]; omega
  have hp : JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) α u :=
    jetPhysicalCarrier_of_adapted D j α u huA hcons
  have hs := (coefficientRgOrderedSymbol_eq_wickExpansion_of_shellControl A pivot hword heven
    M K S hκ hρ hK α u).1
  rw [JetKernel.oneStepMaskedContraction_symbol_eq_of_pinned A heven M K g α u hp hs]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  have h := coefficientRgOrderedSymbol_eq_latticeRoutedSumT B i z j hz (Nat.succ_pos (m + 1)) A
    heven (α ∘ π) (u ∘ π) d hd K mask S hκ hρ hK hExact (hp.permute π)
    (fun k => huA (π k))
  exact congrArg (fun x : ℂ => (Equiv.Perm.sign π : ℂ) * x) h

end Datum

section Labels

variable {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
  {b₀ : ℝ} (B : VacuumPacketOneMember W support s b₀)
  (i : W.weights × DressedSourceParameter s.val b₀) (z : ℕ → ℂ) (j : ℕ)
  {I : Type*} [Countable I] (deg : I → ℕ) (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool)
  (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
  (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- The symbol of the masked contraction of one selection datum, with every input kernel satisfying
the plane leaf invariant, is the sum over the tuples of labels of the alternation over the output
of the Wick sign times the degree factors times the slot-permutation sums of the lattice routed
sums of the signed plane leaf symbols. -/
theorem oneStepMaskedContraction_symbol_hasSum_labels (hz : ‖z j‖ < 1)
    {r q t m : ℕ} [Nonempty (Fin r)] (hm : m + 2 = t)
    (A : GaussianOccurrenceFamily (Fin r) (q + q + t)) (ht2 : 2 ≤ t)
    (heven : ∀ v, Even (A.words v).length)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel (packet7C3SelectedChart B i).shell.p)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) κ s' c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hK : ∀ v, (K v).FiniteAt κ ρ s')
    (hExact : ∀ v, (K v).ExactMomentumSupport
      (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    (c : ℕ → ℂ) (hInv : ∀ v, PlaneLeafSymbolInv (packet7C3SelectedChart B i) deg col dirs U j c (K v))
    (hsize : PlaneLabelSizeData (packet7C3SelectedChart B i) deg dirs U
      (2 * infraredScale (packet7C3SelectedChart B i).shell j))
    (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j)
    (hcons : ∑ k, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u k = 0) :
    let D := packet7C3SelectedChart B i
    let g := sourceRGShellPairing D (criticalComplexShells D z true j)
    let M (v : Fin r) (c : Fin (A.words v).length → JetLeg) :=
      mask v (fun k => (c (Fin.cast (hd v).symm k)).1)
    HasSum (fun ℓ : Fin r → I => (t.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin t),
        (Equiv.Perm.sign π : ℂ) * (A.wickSign *
          ∑ πi : (∀ v : Fin r, Equiv.Perm (Fin (d v + 2))), (∏ v, c (d v + 2)) *
            latticeRoutedSumT D z j (by omega) A
              (fun k => α (finCongr hm.symm (π k))) (fun k => u (finCongr hm.symm (π k))) d hd
              (fun v β' p' => planePermLeaf D deg col dirs U (d v + 2) (ℓ v) (πi v) β' p') mask))
      ((JetKernel.oneStepMaskedContraction g A ht2 heven M K).symbol (m + 1) α u) := by
  intro D g M
  rw [oneStepMaskedContraction_symbol_eq_latticeRoutedSumT B i z j hz hm A ht2 heven d hd K mask S
    hκ hρ hK hExact α u huA hcons]
  refine HasSum.mul_left _ ?_
  refine hasSum_sum fun π _ => ?_
  refine HasSum.mul_left _ ?_
  refine HasSum.mul_left _ ?_
  exact latticeRoutedSumT_hasSum_labelPerms D z j deg col dirs U hz (by omega) A _ _ d hd mask c K
    hInv hsize (fun k => huA _) (packet7C3Selected_shellMultiplier_support B i j z)

end Labels

end TiltedIsing.Impl.Reference.Packet7R1
