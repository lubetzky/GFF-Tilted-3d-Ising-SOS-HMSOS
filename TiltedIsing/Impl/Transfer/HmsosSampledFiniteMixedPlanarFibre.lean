-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarReserve
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellAbsoluteHistory
import Mathlib.Tactic

/-! # Complete-degree fibres of the periodized mixed endpoint -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- A lift of an ordered quotient word is precisely a lift of each
position. The labels, derivatives and complete degree are fixed
through the fibre. -/
@[expose] noncomputable def hmsosSampledFiniteMixed_planarFibreEquiv
    (Γ : AddSubgroup (ℤ × ℤ))
    (q : Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × Q[Γ]) :
    {x : Fin q.1.val → ℤ × ℤ // ∀ i, (x i : Q[Γ]) = (q.2 i).2} ≃
      (hmsosSampledShell_projectRunningWord Γ ⁻¹' {q}) := by
  let lift (x : {x : Fin q.1.val → ℤ × ℤ // ∀ i, (x i : Q[Γ]) = (q.2 i).2}) :
      hmsosSampledShell_projectRunningWord Γ ⁻¹' {q} :=
    ⟨⟨q.1, fun i => ((q.2 i).1, x.val i)⟩,
      congrArg (Sigma.mk q.1) (funext fun i => Prod.ext rfl (x.property i))⟩
  refine Equiv.ofBijective lift ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    have hxy := (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2
    exact funext (fun i => congrArg Prod.snd (congrFun (eq_of_heq hxy) i))
  · rcases q with ⟨f, α⟩
    rintro ⟨⟨g, z⟩, hz⟩
    have h : hmsosSampledShell_projectRunningWord Γ ⟨g, z⟩ = ⟨f, α⟩ := hz
    have hfg : g = f := congrArg Sigma.fst h
    subst g
    have hword : (fun i => ((z i).1, ((z i).2 : Q[Γ]))) = α :=
      eq_of_heq (Sigma.mk.inj_iff.mp h).2
    refine ⟨⟨fun i => (z i).2, fun i => congrArg Prod.snd (congrFun hword i)⟩, ?_⟩
    apply Subtype.ext
    apply congrArg (Sigma.mk f)
    exact funext fun i => Prod.ext (congrArg Prod.fst (congrFun hword i)).symm rfl

set_option backward.isDefEq.respectTransparency false in
/-- The all-degree planar comparator uses the same absolute lift of
each child as the measured colour-selected Wick endpoint. All
normalization factors are outside the signed phase sum
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledFiniteMixed_planarWord_eq_positionLifts
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E)
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (f : {n : ℕ // 2 ≤ n}) (α : Fin f.val → JetLeg) (x : Fin f.val → Q[Γ]) :
    let q : Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × Q[Γ] := ⟨f, fun i => (α i, x i)⟩
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    hmsosSampledFiniteMixed_planarWord D shells H V₀ kernel j A Γ
      (hmsosSampledFiniteMixed_liftPhase τ) q =
      (f.val.factorial : ℂ)⁻¹ *
        hmsosSampledShell_absolutePeriodization Γ
          (fun z => sourceRGSourceFieldDifference D shells H V₀
              (coefficientRgFirstStepSourceField kernel D.shell.p) j A f.val α z *
            ∏ i, χ (α i) (z i)) x := by
  intro q χ
  let e := hmsosSampledFiniteMixed_planarFibreEquiv Γ q
  unfold hmsosSampledFiniteMixed_planarWord hmsosSampledShell_absolutePeriodization
  rw [← e.tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro z
  change (∏ i, χ (α i) (z.val i)) *
      ((f.val.factorial : ℂ)⁻¹ *
        sourceRGSourceFieldDifference D shells H V₀
          (coefficientRgFirstStepSourceField kernel D.shell.p) j A f.val α z.val) =
    (f.val.factorial : ℂ)⁻¹ *
      (sourceRGSourceFieldDifference D shells H V₀
        (coefficientRgFirstStepSourceField kernel D.shell.p) j A f.val α z.val *
        ∏ i, χ (α i) (z.val i))
  ring

end TiltedIsing.Impl.Transfer

end
