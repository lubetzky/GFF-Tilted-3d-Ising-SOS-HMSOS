-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPairlessRawColour
import TiltedIsing.Impl.Transfer.WitnessGridChartPairlessColors

/-! # Summing all pairless retained colours gives the exterior carry -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

/-- The pairless retained colours contribute the exterior average of
one complete raw input. Each ordered complete word fits precisely
one of their masks, without any further colour multiplicity
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_pairlessRawColorSum_eq_alternating
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : SourceRGRawKernel) (d k : ℕ) (hk : Even (k + 2)) (hCut : k + 2 ≤ 2 * d)
    (α : Fin (k + 2) → JetLeg) (x : Fin (k + 2) → ℤ × ℤ) :
    let e := hmsosSampledShell_retainedColorDatumEquiv (Nat.succ_pos 0) d (k + 2)
    let I := {i : HmsosSampledShellRetainedColorIndex d 1 (k + 2) // ¬ 0 < (e i).val.pairs}
    (∑ i : I, sourceRGRawColorContraction g 1 (e i.val).val (fun _ => V) (k + 2) α x) =
      jetKernelOneStepAlternating (V (k + 2)) α x := by
  intro e I
  let F := {t : JetKernelOneStepColorDatum 1 //
    (∀ i, t.degree i + 2 ≤ 2 * d) ∧ t.external = k + 2}
  let Z := {t : F // ¬ 0 < t.val.pairs}
  let equiv : I ≃ Z := e.subtypeEquiv (fun _ => Iff.rfl)
  let t (b : Fin (k + 2) → Bool) := witnessGridPairlessColor k hk b
  let read (b : Fin (k + 2) → Bool) : Z :=
    ⟨⟨t b, (fun _ => hCut), witnessGridPairlessColor_external k hk b⟩,
      Nat.not_lt_of_ge (witnessGridPairlessColor_pairs k hk b).le⟩
  have hInject : Function.Injective read := by
    intro b c h
    have ht : t b = t c := congrArg (fun z : Z => z.val.val) h
    have hc := congrArg (fun a : JetKernelOneStepColorDatum 1 =>
      (⟨a.degree, a.color⟩ : Σ ds : Fin 1 → ℕ, (i : Fin 1) → Fin (ds i + 2) → Bool)) ht
    exact congrFun (eq_of_heq (Sigma.mk.inj_iff.mp hc).2) 0
  have hSurj : Function.Surjective read := by
    intro z
    obtain ⟨b, hb⟩ := witnessGridPairlessColor_exists z.val.val (Nat.eq_zero_of_not_pos z.property)
      z.val.property.2 hk
    exact ⟨b, Subtype.ext (Subtype.ext hb)⟩
  let E : (Fin (k + 2) → Bool) ≃ Z := Equiv.ofBijective read ⟨hInject, hSurj⟩
  let _ : Fintype Z := Fintype.ofEquiv (Fin (k + 2) → Bool) E
  let row (z : Z) := sourceRGRawColorContraction g 1 z.val.val (fun _ => V) (k + 2) α x
  let kernel (b : Fin (k + 2) → Bool) (a : Fin (k + 2) → JetLeg) (y : Fin (k + 2) → ℤ × ℤ) :=
    if jetKernelOneStepWordColorMask b a then V (k + 2) a y else 0
  have hColour (b : Fin (k + 2) → Bool) :
      row (E b) = jetKernelOneStepAlternating (kernel b) α x := by
    change sourceRGRawColorContraction g 1 (t b) (fun _ => V) (k + 2) α x = _
    exact hmsosSampledShell_rawPairlessColor_eq_masked g (t b)
      (witnessGridPairlessColor_pairs k hk b) (k + 2) (witnessGridPairlessColor_external k hk b)
      rfl V α x
  have hPartition (a : Fin (k + 2) → JetLeg) (y : Fin (k + 2) → ℤ × ℤ) :
      (∑ b, kernel b a y) = V (k + 2) a y := by
    simp [kernel, jetKernelOneStepWordColorMask_iff]
  calc
    _ = ∑ z : Z, row z := equiv.sum_comp row
    _ = ∑ b, row (E b) := (E.sum_comp row).symm
    _ = ∑ b, jetKernelOneStepAlternating (kernel b) α x := Finset.sum_congr rfl (fun b _ => hColour b)
    _ = _ := by
      unfold jetKernelOneStepAlternating
      rw [← Finset.mul_sum, Finset.sum_comm]
      apply congrArg (((k + 2).factorial : ℂ)⁻¹ * ·)
      apply Finset.sum_congr rfl
      intro σ _
      rw [← Finset.mul_sum, hPartition]

end TiltedIsing.Impl.Transfer

end
