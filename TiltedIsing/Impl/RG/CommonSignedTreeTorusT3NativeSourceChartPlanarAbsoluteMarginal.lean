-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarDatumBound
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarSelected

/-! # Absolute mass of the selected contraction on a retained fibre -/

public section

namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Absolute complete-word fibre bounds justify summing the internal sites
first, with the retained positions restricted to the prescribed quotient word. -/
theorem sourcedNormalizedContraction_absolute_lift_le_of_fibres
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Q[Γ])
    (hF : ∀ z : Fin (q + q) → JetLeg × Q[Γ],
      Summable (fun v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))) =>
        ‖finiteVolumeBBFLiftedWordBulk a K G v.val‖)) :
    (∑' y : Transfer.HmsosSampledShellPositionLifts Γ x,
      ‖jetKernelOneStepNormalizedContraction (q := q) (n := n) a G K α y.val‖) ≤
    ‖jetKernelOneStepDatumNormalization a‖ *
      ∑ z : Fin (q + q) → JetLeg × Q[Γ],
        ∑' v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))),
          ‖finiteVolumeBBFLiftedWordBulk a K G v.val‖ := by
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
  have hTot : (∑' y : Y, ∑' u : U, ‖F u y‖) =
      ∑ z : Q, ∑' v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))),
        ‖finiteVolumeBBFLiftedWordBulk a K G v.val‖ := calc
    _ = ∑' p : Y × U, ‖F p.2 p.1‖ := hProd.tsum_prod.symm
    _ = ∑' p : U × Y, ‖F p.1 p.2‖ :=
      (Equiv.prodComm Y U).tsum_eq (fun p : U × Y => ‖F p.1 p.2‖)
    _ = ∑' p : Σ z, X z, ‖F (e p).1 (e p).2‖ :=
      (e.tsum_eq (fun p : U × Y => ‖F p.1 p.2‖)).symm
    _ = _ := by
      have hE : Summable (fun p : Σ z, X z => ‖F (e p).1 (e p).2‖) :=
        e.summable_iff.mpr hSum
      rw [hE.tsum_sigma, tsum_fintype]
      apply Finset.sum_congr rfl
      intro z _
      exact (E z).tsum_eq
        (fun v => ‖finiteVolumeBBFLiftedWordBulk a K G v.val‖)
  have hLe : (∑' y : Y, ‖∑' u : U, F u y‖) ≤ ∑' y : Y, ∑' u : U, ‖F u y‖ :=
    hMarginal.tsum_le_tsum
    (fun y => norm_tsum_le_tsum_norm (hProd.prod_factor y)) hProd.prod
  rw [hTot] at hLe
  have hMul := mul_le_mul_of_nonneg_left hLe (norm_nonneg (jetKernelOneStepDatumNormalization a))
  simpa only [norm_mul, jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction,
    jetKernelOneStepOccurrences, F, finiteVolumeBBFLiftedWordBulk, Fin.append_left, tsum_mul_left]
    using hMul

end TiltedIsing.Impl.RG
