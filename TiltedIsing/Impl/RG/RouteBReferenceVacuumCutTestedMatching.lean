-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceVacuumCutSum
public import TiltedIsing.Impl.RG.RouteBReferenceVacuumMatchedInput
public import TiltedIsing.Impl.RG.RouteBReferenceRootedMatchingFlavours

/-! # Tested allocation contractions on the relabelled vacuum cut -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Classical Packet3

/-- With absolute mass for each connected matching, the tested
contraction is the finite sum of those matching placements at the
common vacuum cut. The covariance enforces the original colour mask. -/
theorem vacuumContraction_tested_eq_connectedMatchings_of_summable
    (D : AdaptedInfraredCutoffData) (C : Fin 2 → ℝ × ℝ → ℂ)
    {m : ℕ} (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) :
    let V := packet9RouteBVacuumDatum s
    ∃ b w : Equiv.Perm (Fin s.q),
      ∀ {W : Type*}
        (test : W → ℂ) (K : W → Fin (s.r+1) → Raw),
      let G := sourceRGShellPairing D C
      let A := relabelledFamily (selectedPlaneOccurrenceFamily s) b w (Equiv.refl _)
      let X := W × (Fin (s.q+s.q) → JetLeg × Pt)
      let connected (σ : Equiv.Perm (Fin s.q)) :=
        (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
      let row (σ : Equiv.Perm (Fin s.q)) (x : X) :=
        test x.1 * (jetKernelOneStepInputProduct A (fun i => K x.1 i (A.words i).length) x.2 *
          gaussianMomentCoefficient (jetKernelOneStepCovariance G.value x.2) σ)
      (∀ σ, connected σ → Summable (fun x => ‖row σ x‖)) →
      (∑' e, test e * sourceRGVacuumContraction G (s.r+1) V (K e)) =
        (jetKernelOneStepDatumNormalization V.family * A.wickSign) *
          ∑ σ, if connected σ then ∑' x, row σ x else 0 := by
  classical
  intro V
  obtain ⟨b,w,hCut⟩ := vacuumContraction_eq_relabelledCutSum (p := D.shell.p) s
  refine ⟨b,w,?_⟩
  intro W test K G A X connected row hMass
  let N := jetKernelOneStepDatumNormalization V.family * A.wickSign
  let term (σ : Equiv.Perm (Fin s.q)) (u : X) := if connected σ then row σ u else 0
  have hSummable (σ : Equiv.Perm (Fin s.q)) : Summable (term σ) := by
    by_cases h : connected σ
    · simpa only [term, if_pos h] using (hMass σ h).of_norm
    · simp only [term, if_neg h, summable_zero]
  have hOcc (z : Fin (s.q+s.q) → JetLeg × Pt) :
      jetKernelOneStepOccurrences z (Fin.elim0 : Fin 0 → JetLeg) (Fin.elim0 : Fin 0 → Pt) = z := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun l => l.elim0) i
    rw [jetKernelOneStepOccurrences, Fin.append_left]
    rfl
  have hPoint (e : W) :
      test e * sourceRGVacuumContraction G (s.r+1) V (K e) =
        N * ∑' z : Fin (s.q+s.q) → JetLeg × Pt, ∑ σ, term σ (e,z) := by
    rw [hCut G (K e), ← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro z
    rw [hOcc]
    simp only [mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases h : connected σ
    · have hGraph : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ := h
      dsimp only [A] at hGraph
      simp only [hGraph, ite_true, term, ite_eq_left h]
      let cov := gaussianMomentCoefficient (jetKernelOneStepCovariance G.value z) σ
      by_cases hCov : cov = 0
      · simp only [show gaussianMomentCoefficient (jetKernelOneStepCovariance G.value z) σ = 0 from
          hCov, row, mul_zero]
      · let ω (i : Fin s.q) := infraredLabelFlavor (z (Fin.natAdd s.q i)).1.1
        have hLabel := vacuumShellMatching_labels_of_ne_zero D C σ z hCov
        rw [vacuumLabelledInput_eq_unmasked s b w σ ω z (K e) hLabel]
        dsimp only [row, N, A, V]
        ring
    · have hGraph : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid ≠ ⊤ := h
      dsimp only [A] at hGraph
      simp only [term, ite_eq_right h, ite_eq_right hGraph, mul_zero]
  calc
    _ = N * ∑' e : W, ∑' z : Fin (s.q+s.q) → JetLeg × Pt, ∑ σ, term σ (e,z) := by
      simp_rw [hPoint, tsum_mul_left]
    _ = N * ∑' u : X, ∑ σ, term σ u := by
      rw [(summable_sum fun σ _ => hSummable σ).tsum_prod]
    _ = _ := by
      rw [Summable.tsum_finsetSum (fun σ _ => hSummable σ)]
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      by_cases h : connected σ <;> simp only [term, h, if_true, if_false, tsum_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
