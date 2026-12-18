-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedOutputOrientation
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOrder
import Mathlib.Tactic

/-! # The scalar coefficient of a measured choice in canonical Wick order -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped BigOperators

/-- The signed scalar of one balanced choice before multiplying by
its retained wedge, in the exact units of the finite-grid log order. -/
@[expose] noncomputable def hmsosSampledShell_choiceCoefficient
    {r N m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (b w : Fin N → Fin m) : ℂ :=
  let σ := firstTreeBalancedRoleEnum role h
  let f := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  let b' := fun i : Fin q => b (σ (Fin.castAdd f (Fin.castAdd q i)))
  let w' := fun i : Fin q => w (σ (Fin.castAdd f (Fin.natAdd q i)))
  gaussianMarkedTreeCoefficient (firstTreeOccurrenceRelabel a σ) id id
    (renormalizedExternalVectors f) (C.submatrix b' w') (renormalizedExternalMonomial f)

private theorem sampledMixed_ιMulti_finEquiv {f g : ℕ} (p : Fin f ≃ Fin g) (h : g = f)
    (v : Fin g → GeneratorSpace g) :
    ExteriorAlgebra.ιMulti ℂ f (v ∘ p) =
      ExteriorAlgebra.ιMulti ℂ g (v ∘ ((finCongr h).trans p)) := by
  subst g
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The measured and canonical factors differ by exactly the sign of
the retained-slot permutation. The comparison uses probes on distinct
original occurrences even when physical labels repeat. Summing the
canonical factors in the measured output order consequently gives the
same alternating planar coefficient (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_completeSelection_coefficient_eq
    {X : Type*} {r m : ℕ} {f e : Fin (r + 1) → ℕ}
    (y : (i : Fin (r + 1)) → Fin (f i) → X) (black : X → Bool)
    (S : JetKernelOneStepSelections f e) (hEven : ∀ i, Even (f i))
    (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetKernelOneStepInputSlots f → Fin m) :
    let words := fun i => List.ofFn (y i)
    let measured := hmsosSampledShell_completeInputSlotEquiv f y
    let canonical := jetKernelOneStepInputEnum f
    let fast := hmsosSampledShell_completeFastSelection f y (fun i => (S i).val)
    let M := firstTreeChoiceRole (black ∘ firstTreeInputSlotLabel words) fast
    let P := jetKernelOneStepInputRole S
      (fun i j => jetKernelOneStepColorRepresentative (black (y i j)))
    let fM := firstTreeRoleCount M .external
    let fP := firstTreeRoleCount P .external
    ∀ (hM : firstTreeRoleCount M .fastWhite = firstTreeRoleCount M .fastBlack)
      (hP : firstTreeRoleCount P .fastWhite = firstTreeRoleCount P .fastBlack),
    let mCoef := hmsosSampledShell_choiceCoefficient C (firstTreeInputWordFamily words) M hM
      (b ∘ measured.symm) (w ∘ measured.symm)
    let pCoef := hmsosSampledShell_choiceCoefficient C (jetKernelOneStepInputFamily f) P hP
      (b ∘ canonical.symm) (w ∘ canonical.symm)
    ∃ (hf : fM = fP) (π : Equiv.Perm (Fin fM)),
      (∀ i : Fin fM, canonical.symm (firstTreeRoleExternalSlot P hP (finCongr hf i)) =
        measured.symm (firstTreeRoleExternalSlot M hM (π i))) ∧
      mCoef = (π.sign : ℂ) * pCoef := by
  classical
  intro words measured canonical fast M P fM fP hM hP mCoef pCoef
  obtain ⟨out, hout⟩ := hmsosSampledShell_completeSelection_externalEquiv y black S hM hP
  change Fin fP ≃ Fin fM at out
  have hf : fM = fP := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr out).symm
  let π : Equiv.Perm (Fin fM) := (finCongr hf).trans out
  let E₀ (i : Fin fM) := measured.symm (firstTreeRoleExternalSlot M hM i)
  have hE : Function.Injective E₀ :=
    measured.symm.injective.comp ((firstTreeBalancedRoleEnum M hM).injective.comp (Fin.natAdd_injective _ _))
  let probes (u : JetKernelOneStepInputSlots f) : GeneratorSpace fM :=
    if h : ∃ i, E₀ i = u then renormalizedExternalVectors fM (Classical.choose h) else 0
  have hprobe (i : Fin fM) : probes (E₀ i) = renormalizedExternalVectors fM i := by
    let h : ∃ j, E₀ j = E₀ i := ⟨i, rfl⟩
    have he : Classical.choose h = i := hE (Classical.choose_spec h)
    dsimp only [probes]
    rw [dite_eq_left h, he]
  have hSlots (i : Fin fP) :
      canonical.symm (firstTreeRoleExternalSlot P hP i) = E₀ (out i) := by
    have he := congrArg canonical.symm (hout i).symm
    change canonical.symm (firstTreeRoleExternalSlot P hP i) = canonical.symm (canonical (E₀ (out i))) at he
    rw [Equiv.symm_apply_apply] at he
    exact he
  refine ⟨hf, π, fun i => hSlots (finCongr hf i), ?_⟩
  have he := hmsosSampledShell_completeSelection_polynomial_eq y black S hEven C b w probes hM hP
  change finiteVolumeBBFChoicePolynomial C (firstTreeInputWordFamily words) M hM
      (b ∘ measured.symm) (w ∘ measured.symm) (probes ∘ measured.symm) =
    finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily f) P hP
      (b ∘ canonical.symm) (w ∘ canonical.symm) (probes ∘ canonical.symm) at he
  change mCoef • ExteriorAlgebra.ιMulti ℂ fM
        (fun i => probes (E₀ i)) =
      pCoef • ExteriorAlgebra.ιMulti ℂ fP
        (fun i => probes (canonical.symm (firstTreeRoleExternalSlot P hP i))) at he
  simp_rw [hSlots, hprobe] at he
  have hW :
      ExteriorAlgebra.ιMulti ℂ fP (fun i => renormalizedExternalVectors fM (out i)) =
        ExteriorAlgebra.ιMulti ℂ fM (renormalizedExternalVectors fM ∘ π) :=
    sampledMixed_ιMulti_finEquiv out hf (renormalizedExternalVectors fM)
  rw [hW] at he
  exact hmsosSampledShell_retainedCoefficient_eq_of_polynomial π mCoef pCoef he

end TiltedIsing.Impl.Transfer

end
