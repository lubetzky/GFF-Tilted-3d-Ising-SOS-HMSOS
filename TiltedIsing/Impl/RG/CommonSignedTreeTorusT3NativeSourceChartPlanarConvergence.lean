-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarDatumBound
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarSelected

/-! # Absolute convergence of the selected contraction on a retained fibre -/

public section

namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Absolute complete-word fibre bounds justify summing the internal sites
first, with the retained positions restricted to the prescribed quotient word. -/
theorem sourcedNormalizedContraction_lift_summable_of_fibres
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Q[Γ])
    (hF : ∀ z : Fin (q + q) → JetLeg × Q[Γ],
      Summable (fun v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))) =>
        ‖finiteVolumeBBFLiftedWordBulk a K G v.val‖)) :
    Summable (fun y : Transfer.HmsosSampledShellPositionLifts Γ x =>
      ‖jetKernelOneStepNormalizedContraction (q := q) (n := n) a G K α y.val‖) := by
  let Y := Transfer.HmsosSampledShellPositionLifts Γ x
  let U := Fin (q + q) → JetLeg × (ℤ × ℤ)
  let Q := Fin (q + q) → JetLeg × Q[Γ]
  let pr (u : U) : Q := (fun v : JetLeg × (ℤ × ℤ) => (v.1, (v.2 : Q[Γ]))) ∘ u
  let F (u : U) (y : Y) :=
    finiteVolumeBBFLiftedWordBulk a K G (Fin.append u (fun i => (α i, y.val i)))
  let X (z : Q) := (pr ⁻¹' {z} : Set U) × Y
  let E (z : Q) : X z ≃ SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))) :=
    sourcedOccurrenceLiftEquiv Γ z α x
  have hX (z : Q) : Summable (fun v : X z => ‖F v.1.val v.2‖) :=
    (E z).summable_iff.mpr (hF z)
  let e : (Σ z, X z) ≃ U × Y :=
    (Equiv.sigmaProdDistrib (fun z => ↑(pr ⁻¹' {z} : Set U)) Y).symm.trans
      ((Equiv.sigmaFiberEquiv pr).prodCongr (Equiv.refl Y))
  have hSum : Summable (fun p : U × Y => ‖F p.1 p.2‖) :=
    e.summable_iff.mp ((summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨hX, Summable.of_finite⟩)
  have hProd := hSum.prod_symm
  have hMarginal : Summable (fun y : Y => ‖∑' u, F u y‖) :=
    hProd.prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun y =>
      norm_tsum_le_tsum_norm (hProd.prod_factor y)
  simpa only [norm_mul, jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction,
    jetKernelOneStepOccurrences, F, finiteVolumeBBFLiftedWordBulk, Fin.append_left] using
    hMarginal.mul_left ‖jetKernelOneStepDatumNormalization a‖

end TiltedIsing.Impl.RG
