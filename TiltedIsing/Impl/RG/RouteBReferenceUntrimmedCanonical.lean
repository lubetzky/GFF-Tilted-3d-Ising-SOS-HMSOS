-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceUntrimmedColour
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots
import all TiltedIsing.Impl.RG.DensityInitialContractions
import Mathlib.Tactic

/-! # Canonical contraction of the untrimmed zero-transfer marginal -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference.Packet7R1

private theorem shiftedColour_hasSum_canonical
    {p : Fin 2 → ℝ × ℝ} {r n : ℕ} (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum (r+1)) {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    (U : SourceWord → Raw) (hU : PhysicalT2SourceCovariant p U) (J V : JetKernel p)
    (hOrd : U [] = V.value) (hV : V.FiniteAt κ ρ s) (root : Fin (r+1)) (e : Fin 3)
    (hDisc : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U [(0,e)] i.1 i.2.1 i.2.2‖)
    (hJ : ∀ n α x, HasSum (fun t : Pt => U [(selectedPatchFourierCoord t,e)] n α x) (J.value n α x))
    (α : Fin n → JetLeg) (x : Fin n → Pt) (pin : Fin n) (hPin : x pin = 0) :
    HasSum (fun t : Pt => sourceRGRawColorContraction g (r+1) d
      (Function.update (fun _ => U []) root (U [(selectedPatchFourierCoord t,e)])) n α x)
      ((JetKernel.oneStepColorContraction g (r+1) d (Function.update (fun _ => V) root J)).value
        n α x) := by
  by_cases hn : n = d.external
  · subst n
    exact routeB_translatedColour_hasSum_canonical_of_discMass g d G hs hρ U hU J V
      hOrd hV root e hDisc hJ α x pin hPin
  · change ¬ n = firstTreeRoleCount (jetKernelOneStepInputRole d.selection
      (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external at hn
    simp only [sourceRGRawColorContraction, sourceRGRawSector, JetKernel.oneStepColorContraction,
      JetKernel.oneStepMaskedContraction, JetKernel.oneStepSector, dite_eq_right hn]
    exact hasSum_zero

private theorem update_finOne {N : Type} [DecidableEq (Fin 1)] (f : Fin 1 → N) (v : N) :
    Function.update f 0 v = fun _ => v := by
  classical
  funext l
  rw [Fin.eq_zero l, Function.update_self]

/-- The normalized untrimmed successor agrees coefficientwise at the
field anchor with the canonical carry and marked series, once the
translated lattice roots and canonical roots are absolutely summable. -/
theorem Item5PrimitivePrefix.zeroTransfer_untrimmed_value_eq_canonical_of_rootMass
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : Fin 3)
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl (X.paired j) κ s c₁ cΓ)
    (hs : s ≤ 1) (hρ : 0 < ρ) (J V K : JetKernel D.p)
    (hCov : PhysicalT2SourceCovariant D.p (X.sourcePrepared j))
    (hOrd : X.sourcePrepared j [] = V.value) (hV : V.FiniteAt κ ρ s)
    (hDisc : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖X.sourcePrepared j [(0,e)] i.1 i.2.1 i.2.2‖)
    (hJ : ∀ n α x, HasSum (fun t : Pt => X.sourcePrepared j [(selectedPatchFourierCoord t,e)]
      n α x) (J.value n α x))
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) (pin : Fin n) (hPin : x pin = 0) :
    let ζ := 1 + (X.history (j+1)).2
    let A := jetKernelCanonicalIntegration X.paired
    let R (t : Pt × OrderedFieldRoot) := orderedFieldRoot (X.paired j) (X.sourcePrepared j)
      [(selectedPatchFourierCoord t.1,e)] t.2 n α x
    let T (r : MarkIx A j) := (markedTerm A j V J r).value n α x
    Summable (fun t => ‖R t‖) → Summable T →
    HasSum (fun t : Pt => sourceRGRawNormalize ζ
      (orderedField (X.paired j) (X.sourcePrepared j) [(selectedPatchFourierCoord t,e)]) n α x)
      (K.value n α x) →
    K.value n α x = ((J.add (JetKernel.tsum (markedTerm A j V J))).normalize ζ).value n α x := by
  classical
  intro ζ A R T hMass hT hK
  let U := X.sourcePrepared j
  let C (d : OrderedFieldRoot) := ∑' t : Pt, R (t,d)
  have hC : Summable C := hMass.of_norm.prod_symm.prod
  have hCarry : C (.inl ()) = J.value n α x := (hJ n α x).tsum_eq
  have hUnary (d : JetKernelOneStepCanonicalSelfIndex) : C (.inr (.inl d)) = T (.inl d) := by
    have h := shiftedColour_hasSum_canonical (X.paired j) d.datum G hs hρ U hCov J V hOrd
      hV (0 : Fin 1) e hDisc hJ α x pin hPin
    let F (W : Fin 1 → Raw) :=
      sourceRGRawColorContraction (X.paired j) 1 d.datum W n α x
    let N (W : Fin 1 → JetKernel D.p) :=
      (JetKernel.oneStepColorContraction (X.paired j) 1 d.datum W).value n α x
    change (∑' t : Pt, F (fun _ => U [(selectedPatchFourierCoord t,e)])) = N (fun _ => J)
    calc
      _ = ∑' t : Pt, F (Function.update (fun _ => U []) 0 (U [(selectedPatchFourierCoord t,e)])) :=
        tsum_congr (fun t => congrArg F (update_finOne _ _).symm)
      _ = N (Function.update (fun _ => V) 0 J) := h.tsum_eq
      _ = _ := congrArg N (update_finOne _ _)
  have hBranch (r : ℕ) (d : JetKernelOneStepColorDatum (r+2)) :
      C (.inr (.inr ⟨r,d⟩)) = ∑ i : Fin (r+2), T (.inr ⟨r,d,i⟩) := by
    by_cases hn : n = d.external
    · subst n
      exact (routeB_translatedBranchRoot_hasSum_markedTerm_of_discMass X.paired j r d G hs hρ
        U hCov J V hOrd hV e hDisc hJ α x pin hPin).tsum_eq
    · change ¬ n = firstTreeRoleCount (jetKernelOneStepInputRole d.selection
        (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external at hn
      simp only [C, R, orderedFieldRoot, allocate_singleton_eq_sum_update, T, A, markedTerm,
        jetKernelCanonicalIntegration, JetKernel.smul, sourceRGRawColorContraction, sourceRGRawSector,
        JetKernel.oneStepColorContraction, JetKernel.oneStepMaskedContraction, JetKernel.oneStepSector,
        dite_eq_right hn, tsum_zero, Finset.sum_const_zero, mul_zero]
  have hSelf : Summable (fun d : JetKernelOneStepCanonicalSelfIndex => T (.inl d)) :=
    hT.comp_injective Sum.inl_injective
  let S := Σ r : ℕ, JetKernelOneStepColorDatum (r+2) × Fin (r+2)
  let B (a : S) := T (.inr a)
  have hBr : Summable B := hT.comp_injective Sum.inr_injective
  have hSeries : (∑' a, T a) = (∑' d : JetKernelOneStepCanonicalSelfIndex, T (.inl d)) +
      ∑' r : ℕ, ∑' d : JetKernelOneStepColorDatum (r+2), ∑ i : Fin (r+2), T (.inr ⟨r,d,i⟩) := calc
    _ = (∑' d : JetKernelOneStepCanonicalSelfIndex, T (.inl d)) + ∑' a, B a :=
      Summable.tsum_sum hSelf hBr
    _ = _ := by
      rw [hBr.tsum_sigma]
      congr 1
      apply tsum_congr
      intro r
      rw [(hBr.sigma_factor r).tsum_prod]
      simp only [tsum_fintype, B]
      rfl
  have hRoots := X.zeroTransfer_untrimmed_value_eq_rootSum_of_rootMass j e n α x K hMass hK
  change K.value n α x = ζ⁻¹^(n/2) * (∑' d, C d) at hRoots
  rw [orderedFieldRoot_tsum_split C hC, hCarry] at hRoots
  simp only [hUnary, hBranch, add_assoc] at hRoots
  rw [← hSeries] at hRoots
  exact hRoots

end TiltedIsing.Impl.RG.Packet3
