-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4SuccessorRetainedAdapter
public import TiltedIsing.Impl.Reference.W4FirstShellRetainedMatching
public import TiltedIsing.Impl.Reference.PositionTorusTrack
import Mathlib.Tactic

/-! # Retained coordinates of the marked rows

Coordinates of the sector-one rows of a word family at the retained antiperiodic modes, through the
adapter `nativeSuccessorPairedJetWord_eq_ordinary_map` and `firstShellRow_retained_label`: the
source slot is forgotten, and the row is the plane label term of the pushforward to the fermion
slots. This is the marked counterpart of the row identity used in `FirstShellSignedSums`. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.Grassmann TwoBlock

/-- **Retained coordinate of a marked row.**  For words of finite variation in the sector-one
rows, the coordinate of the row of the label `l` at a retained support of cardinality `n + 2` is
the colour sign, the inverse power `(L²)^(n+1)`, and, on conserved signed mode momentum, the
physical degree factor times the plane label term of the pushforward of the sector-one family to
the fermion slots, at the routed retained momenta. -/
theorem firstShellMarkedRow_retained_label
    (B : Σ I : Fin 2 → Type, NativePositionWordLabels I) (G : AdaptedInfraredCutoffData)
    (L : ℝ) (hT : 0 < packet7InitialRadius G / 2 * L)
    (V : NativePositionWords (nativePositionTrackLabels B 1).2)
    (hfin : ∀ l, IsFiniteMeasure (V 1 l).variation) (l : (nativePositionTrackLabels B 1).1 1)
    {n : ℕ} (u : Finset (Fin (4 * irDim (packet7InitialRadius G) L))) (hn : u.card = n + 2)
    (i : Fin (n + 2) → Fin (irDim (packet7InitialRadius G) L)) (p : Fin (n + 2) → Bool)
    (hu : ∀ k, u.orderEmbOfFin hn k = phiIdx (i k) (p k)) :
    let c := packet7InitialRadius G
    let T := c / 2 * L
    let m k := (irEquiv c L).symm (i k)
    let α k := packet7C3SeedJetLabel G (m k).2 (p k)
    let q k := packet7C3NativeModeMomentum G L (α k, (m k).1)
    (basis (irDim c L)).coord u (nativePositionTorusTrackRow B G 1 L hT 1 V l) =
      (∏ k, if p k then (1 : ℂ) else -1) * (((L : ℂ)^2)^(n+1))⁻¹ *
        (if (∑ k, packet7C3RetainedPhaseSign (!(p k)) •
            referenceDensityShellMomentum T (m k).1.val) = 0
          then (packet7C3SeedPhysicalFactor G (n+2) : ℂ) *
            planeLabelTerm G (fun l => (nativePositionTrackLabels B 1).2.degree 1 l)
              (fun l => (nativePositionTrackLabels B 1).2.colors 1 l)
              (fun l => (nativePositionTrackLabels B 1).2.directions 1 l)
              (fun l => (V 1 l).map (fermionRestrict ((nativePositionTrackLabels B 1).2.degree 1 l) 1))
              (n+2) l α q
          else 0) := by
  intro c T m α q
  have : Fact (0 < T) := ⟨hT⟩
  have hfin' (l : (nativePositionTrackLabels B 1).1 1) : IsFiniteMeasure
      ((V 1 l).map (fermionRestrict ((nativePositionTrackLabels B 1).2.degree 1 l) 1)).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have := hfin
  unfold nativePositionTorusTrackRow
  rw [nativeSuccessorPairedJetWord_eq_ordinary_map]
  exact firstShellRow_retained_label G L hT (fun l => (nativePositionTrackLabels B 1).2.degree 1 l)
    (fun l => (nativePositionTrackLabels B 1).2.colors 1 l)
    (fun l => (nativePositionTrackLabels B 1).2.directions 1 l)
    (fun l => (V 1 l).map (fermionRestrict ((nativePositionTrackLabels B 1).2.degree 1 l) 1))
    (fun l => (nativePositionTrackLabels B 1).2.even 1 l) l u hn i p hu

end TiltedIsing.Impl.Reference.Packet7R1
