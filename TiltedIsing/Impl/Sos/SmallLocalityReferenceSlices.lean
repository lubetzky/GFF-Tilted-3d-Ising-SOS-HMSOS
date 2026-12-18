-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveExpansionLocalityBridge
public import TiltedIsing.Impl.Sos.SosWitnessBridges

/-! # Actual incidence faces under reference transport

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The common inner faces used by the stack-cover rows are
preserved by the proved history transport. This keeps the reference-face
condition in the row definition, in addition to the inner footprint itself.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
  (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) (P : Set OrientedReferenceFace)
  (hfoot : sosSingleComponentFootprint X = P) (hψP : P ⊆ orientedReferenceFaces ψ.1)

/-- The normal-and-slot inner rows use the common part of the actual inner footprint.
Both factors, including the original reference test, are invariant under transport. -/
theorem sosSmallLocality_innerCommonFootprint_eq (g : HistoryInnerDefect X.history) :
    historyInnerFootprint X.history g ∩ orientedReferenceFaces φ.1 =
      historyInnerFootprint
        (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ) X P hfoot hψP)
        (sosPositiveLocality_innerHistoryDefectEquiv
          (hφ := hφ) (hψ := hψ) X P hfoot hψP g) ∩ orientedReferenceFaces ψ.1 := by
  let Y := sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let e := sosPositiveLocality_innerHistoryDefectEquiv
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  have hinner : historyInnerFootprint X.history g = historyInnerFootprint Y.history (e g) := by
    simpa only [Y, sosPositiveLocality_componentHistoryTransport, e,
      sosPositiveLocality_innerHistoryDefectEquiv_apply] using
      sosPositiveLocality_innerFootprint_eq (hφ := hφ) (hψ := hψ) X P hfoot hψP g
  have hcarry : historyCarriedFootprint X.history g = historyCarriedFootprint Y.history (e g) := by
    simpa only [Y, sosPositiveLocality_componentHistoryTransport, e,
      sosPositiveLocality_innerHistoryDefectEquiv_apply] using
      sosPositiveLocality_innerCarriedFootprint_eq (hφ := hφ) (hψ := hψ)
        X P hfoot hψP g (X.allDefectsInComponent (Sum.inr g))
  have hsubset : historyCarriedFootprint X.history g ⊆ P := by
    intro q hq
    rw [← hfoot, sosExpansion_single_footprint]
    exact Set.mem_iUnion.mpr ⟨Sum.inr g, hq⟩
  have hPφ : P ⊆ orientedReferenceFaces φ.1 := by
    rw [← hfoot]
    exact historyFootprint_subset X.history X.component
  change _ = historyInnerFootprint Y.history (e g) ∩ orientedReferenceFaces ψ.1
  ext q
  constructor
  · rintro ⟨hq, hqφ⟩
    have hcar : q ∈ historyCarriedFootprint X.history g :=
      Set.mem_iUnion₂.mpr ⟨q, hq, Or.inl ⟨rfl, hq.1, hqφ⟩⟩
    exact ⟨hinner ▸ hq, hψP (hsubset hcar)⟩
  · rintro ⟨hq, hqψ⟩
    have hcar : q ∈ historyCarriedFootprint Y.history (e g) :=
      Set.mem_iUnion₂.mpr ⟨q, hq, Or.inl ⟨rfl, hq.1, hqψ⟩⟩
    exact ⟨hinner.symm ▸ hq, hPφ (hsubset (hcarry.symm ▸ hcar))⟩

/-- Slot lists depend on the exact support, retaining directional incidences even on small
tori. Replacing the reference or state does not change this list. -/
theorem sosSmallLocality_stackSlots_eq {i : Fin 3} {τ ρ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i τ) (e : AxisTorusDefect n Θ₁ Θ₂ i ρ)
    (he : d.support = e.support) : axisDefectStackCoverSlots d = axisDefectStackCoverSlots e := by
  simp only [axisDefectStackCoverSlots, he]

end
end TiltedIsing.Impl.Sos
end
