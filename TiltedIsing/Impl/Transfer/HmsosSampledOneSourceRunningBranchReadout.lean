-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDatumZeroJet
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalContactAction
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalReindex
import Mathlib.Tactic

/-! # The running signed local branching readout on adapted tests -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- The entire positive branching readout is invariant under
adapted replacement of the marked field. Absolute canonical color
and position sums are required for both marked fields.
The signed normalization and factorial are kept throughout the exchange
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceLocalBranching_eq_of_adaptedPairing
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (hρ : 0 < ρ) (hs : infraredScale D.shell j ≤ 1)
    (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    (V : JetKernel D.shell.p) (hV : V.FiniteAt κ ρ (infraredScale D.shell j))
    (ζ : ℂ) (U W : SourceRGRawKernel)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 i * ‖U i.1 i.2.1 i.2.2‖)
    (hW : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 i * ‖W i.1 i.2.1 i.2.2‖)
    (hPair : ∀ n, 2 ≤ n → Even n → ∀ φ : JetLowFamily Real.pi n,
      (∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
      (∑ α, ∑' x, U n α x * ∏ l, φ.jetValue l (α l) (x l)) =
        ∑ α, ∑' x, W n α x * ∏ l, φ.jetValue l (α l) (x l))
    (w w' : Fin 2) :
    let g := sourceRGPairing D shells j
    let T (Y : SourceRGRawKernel) := sourceRGRawLocalSeriesTerm g ζ V.value Y w w'
    Summable (fun z => ‖T U z‖) → Summable (fun z => ‖T W z‖) →
    (∑' z, T U z) = ∑' z, T W z := by
  intro g T hTU hTW
  let I := Σ r : ℕ, Σ _ : JetKernelOneStepColorDatum (r + 2), Fin (r + 2)
  let X := Fin 2 → ℤ × ℤ
  let F (Y : SourceRGRawKernel) := sourceRGRawCanonicalLocalTerm g ζ V.value Y w w'
  let B (Y : SourceRGRawKernel) : SourceRGRawKernel := fun n α x =>
    ∑' r : ℕ, ∑' d : JetKernelOneStepColorDatum (r + 2),
      ((r + 2).factorial : ℂ)⁻¹ * ∑ i : Fin (r + 2),
        sourceRGRawColorContraction g (r + 2) d (Function.update (fun _ => V.value) i Y) n α x
  have hU' : Summable (fun z => ‖F U z‖) :=
    (sourceRGRawCanonicalLocalTerm_summable_of_countedMass g ζ V.value U w w' hTU).1
  have hW' : Summable (fun z => ‖F W z‖) :=
    (sourceRGRawCanonicalLocalTerm_summable_of_countedMass g ζ V.value W w w' hTW).1
  have he (Y : SourceRGRawKernel) (hTY : Summable (fun z => ‖T Y z‖))
      (hFY : Summable (fun z => ‖F Y z‖)) :
      (∑' z, T Y z) = ∑' i : I, ∑' x : X, F Y (i, x) := by
    calc
      _ = ζ⁻¹ * sourceRGRawBilinearReadout (B Y) w w' :=
        (sourceRGRawBilinearReadout_branching_eq_countedSum_of_mass g ζ V.value Y w w' hTY).symm
      _ = ∑' z, F Y z :=
        sourceRGRawBilinearReadout_branching_eq_tsum_of_canonicalMass g ζ V.value Y w w' hFY
      _ = _ := hFY.of_norm.tsum_prod
  rw [he U hTU hU', he W hTW hW']
  apply tsum_congr
  rintro ⟨r, d, root⟩
  let C (Y : SourceRGRawKernel) :=
    sourceRGRawColorContraction g (r + 2) d (Function.update (fun _ => V.value) root Y)
  have h := hmsosSampledOneSourceColorContraction_bilinearReadout_eq_of_discMass D shells j hρ hs H
    (r := r + 1) d root V hV U W hU hW (hPair _ (by omega) (d.even root)) w w'
  simp only [F, sourceRGRawCanonicalLocalTerm, tsum_mul_left]
  change ((r + 2).factorial : ℂ)⁻¹ * (ζ⁻¹ * sourceRGRawBilinearReadout (C U) w w') =
    ((r + 2).factorial : ℂ)⁻¹ * (ζ⁻¹ * sourceRGRawBilinearReadout (C W) w w')
  rw [h]

end TiltedIsing.Impl.RG
