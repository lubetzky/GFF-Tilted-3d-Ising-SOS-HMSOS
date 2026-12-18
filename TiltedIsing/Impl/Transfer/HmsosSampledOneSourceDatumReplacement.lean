-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceAdaptedWick
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDatumMajorant
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceProjectionTransport
import Mathlib.Tactic

/-! # Replacement of the running marked field in each signed datum -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- A fixed retained color datum preserves full low-test equality
when its two candidate marked inputs have finite anchored disc mass.
The ordinary input may be recentered with the physical marked site,
and the output uses the next adapted region
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceColorContraction_tested_eq_of_discMass
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (hρ : 0 < ρ) (hs : infraredScale D.shell j ≤ 1)
    (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (V : JetKernel D.shell.p) (hV : V.FiniteAt κ ρ (infraredScale D.shell j))
    (U W : SourceRGRawKernel)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 i * ‖U i.1 i.2.1 i.2.2‖)
    (hW : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 i * ‖W i.1 i.2.1 i.2.2‖)
    (hPair : ∀ φ : JetLowFamily Real.pi (d.degree root + 2),
      (∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
      (∑ α, ∑' x, U (d.degree root + 2) α x * ∏ l, φ.jetValue l (α l) (x l)) =
        ∑ α, ∑' x, W (d.degree root + 2) α x * ∏ l, φ.jetValue l (α l) (x l))
    {R : ℝ} (hR : R ≤ Real.pi) (φ : JetLowFamily R d.external)
    (hφ : ∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion D (j + 1)) :
    let g := sourceRGPairing D shells j
    let inputs (Y : SourceRGRawKernel) := Function.update (fun _ => V.value) root Y
    (∑ α : Fin d.external → JetLeg, ∑' x,
      sourceRGRawColorContraction g (r + 1) d (inputs U) d.external α x *
        ∏ l, φ.jetValue l (α l) (x l)) =
      ∑ α : Fin d.external → JetLeg, ∑' x,
        sourceRGRawColorContraction g (r + 1) d (inputs W) d.external α x *
          ∏ l, φ.jetValue l (α l) (x l) := by
  intro g inputs
  apply sourceRGRawColorContraction_tested_eq_of_adaptedFullPairings D shells j H d root
    (fun _ => V) U W hPair hR φ hφ
  intro Y hY T hT
  obtain ⟨⟨_, ⟨G⟩⟩, _⟩ := H
  have hY' : Y = U ∨ Y = W := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hY
  have hmass : Summable (fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 i * ‖Y i.1 i.2.1 i.2.2‖) := by
    rcases hY' with rfl | rfl
    · exact hU
    · exact hW
  exact sourceRGRawCompleteMajorant_of_ordinaryFiniteAt_and_markedDiscMass
    (g := g) G hs hρ d root V hV Y hmass T hT

end TiltedIsing.Impl.RG
