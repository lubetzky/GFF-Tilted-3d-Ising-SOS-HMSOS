-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceVacuumFastCutSigma
public import TiltedIsing.Impl.RG.RouteBReferenceVacuumMatching

/-! # Transport of the complete signed vacuum matching expression -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Classical Packet3

/-- Transport the entire signed contraction to its relabelled plane cut.
The colour mask is recorded in original child-word order, and the sum
binds the placement, matching and connectivity inside the Sigma transport. -/
theorem vacuumContraction_eq_relabelledCutSum
    {p : Fin 2 → ℝ × ℝ} {m : ℕ}
    (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) :
    let V := packet9RouteBVacuumDatum s
    let colours i := List.ofFn (fun k : Fin (s.fields i) => (s.legs i k).1.2)
    ∃ b w : Equiv.Perm (Fin s.q),
      ∀ (g : JetKernelOneStepPairingData p) (K : Fin (s.r+1) → Raw),
      let A := relabelledFamily (selectedPlaneOccurrenceFamily s) b w (Equiv.refl _)
      let mask (i : Fin (s.r+1)) (a : Fin (A.words i).length → JetLeg) :=
        (List.ofFn fun k => decide ((a k).1.val % 2 = 0)) = colours i
      sourceRGVacuumContraction g (s.r+1) V K =
        jetKernelOneStepDatumNormalization V.family *
          ∑' z : Fin (s.q+s.q) → JetLeg × Pt,
            jetKernelOneStepInputProduct A (sourceRGRawMaskedInput A mask K)
              (jetKernelOneStepOccurrences z Fin.elim0 Fin.elim0) *
              (A.wickSign * ∑ σ : Equiv.Perm (Fin s.q),
                if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
                then gaussianMomentCoefficient (jetKernelOneStepCovariance g.value z) σ else 0) := by
  classical
  intro V colours
  obtain ⟨b,w,hCut⟩ := vacuumFastCutSigma s
  refine ⟨b,w,?_⟩
  intro g K
  let Ψ (a : Σ q t : ℕ, GaussianOccurrenceFamily (Fin (s.r+1)) (q+q+t)) : ℂ :=
    let ⟨q,t,A⟩ := a
    let mask (i : Fin (s.r+1)) (a : Fin (A.words i).length → JetLeg) :=
      (List.ofFn fun k => decide ((a k).1.val % 2 = 0)) = colours i
    if ht : t = 0 then
      ∑' z : Fin (q+q) → JetLeg × Pt,
        jetKernelOneStepInputProduct A (sourceRGRawMaskedInput A mask K)
          (jetKernelOneStepOccurrences z (fun k => (Fin.cast ht k).elim0) (fun k => (Fin.cast ht k).elim0)) *
          (A.wickSign * ∑ σ : Equiv.Perm (Fin q),
            if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
            then gaussianMomentCoefficient (jetKernelOneStepCovariance g.value z) σ else 0)
    else 0
  let t := firstTreeRoleCount (jetKernelOneStepInputRole V.selection
    (fun i k => jetKernelOneStepColorRepresentative (V.color i k))) .external
  let L : Σ q t : ℕ, GaussianOccurrenceFamily (Fin (s.r+1)) (q+q+t) :=
    ⟨s.q, 0, relabelledFamily (selectedPlaneOccurrenceFamily s) b w (Equiv.refl _)⟩
  let R : Σ q t : ℕ, GaussianOccurrenceFamily (Fin (s.r+1)) (q+q+t) :=
    ⟨vacuumPairs V, t, V.family⟩
  have hEq : Ψ L = Ψ R := congrArg Ψ hCut
  have hColour (i : Fin (s.r+1)) : colours i = List.ofFn (V.color i) := by
    rw [List.ofFn_congr (packet9RouteBVacuumDatum_degree s i) (V.color i), List.ofFn_inj]
    funext k
    simpa only [Fin.cast_cast, Fin.cast_eq_self] using (packet9RouteBVacuumDatum_color s i
      (Fin.cast (packet9RouteBVacuumDatum_degree s i).symm k)).symm
  have hMask (i : Fin (s.r+1)) (a : Fin (V.family.words i).length → JetLeg) :
      ((List.ofFn fun k => decide ((a k).1.val % 2 = 0)) = colours i) = V.mask i a := by
    rw [hColour, List.ofFn_congr (V.length i).symm (V.color i), List.ofFn_inj, funext_iff]
    apply propext
    unfold SourceRGVacuumColorDatum.mask
    exact forall_congr' (fun k => by rw [Bool.eq_iff_iff, decide_eq_true_eq])
  have hR : sourceRGVacuumContraction g (s.r+1) V K =
      jetKernelOneStepDatumNormalization V.family * Ψ R := by
    rw [sourceRGVacuumContraction_eq_forest]
    unfold Ψ R
    have ht : t = 0 := V.vacuum
    simp only [dite_eq_left ht, hMask, sourceRGVacuumForestRow_eq_connectedMatchings]
    rfl
  rw [hR, ← hEq]
  simp only [Ψ, L, dite_eq_left rfl, Fin.cast_eq_self]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
