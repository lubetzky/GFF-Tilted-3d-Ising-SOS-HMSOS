-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceRows
import all TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedCutoffLimit

/-! # UV removal in the fixed-period scalar occurrences -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 TwoBlock

/-- At a fixed positive period, the scalar occurrence converges in total
variation on its original Wick history and pinned source. The ratio and each
allocated incoming word are taken to their fixed-period limits together. -/
theorem packet9MarkedPeriodOccurrence_cutoff_tendsto_of_words
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (g : ℝ) (j : ℕ)
    (U : ℕ → SelectedPlaneWords) (V : SelectedPlaneWords) {m : ℕ}
    (anchor : Fin m) (o : Packet9MarkedOccurrence m) (z : ℂ) (hz : ‖z‖ < 1 / 2) :
    let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
    let word (Y : SelectedPlaneWords) := selectedPlaneVertexInput o.2.2.1 Y o.2.1
    Tendsto (fun N => zAt (w N) g j) atTop (𝓝 z) →
    (∀ᶠ N in atTop, ∀ k, IsFiniteMeasure (word (U N) k).variation) →
    (∀ k, IsFiniteMeasure (word V k).variation) →
    (∀ k, Tendsto (fun N => VectorMeasure.etvDist (word (U N) k) (word V k)) atTop (𝓝 0)) →
    Tendsto (fun N => VectorMeasure.etvDist
      (packet9MarkedPeriodOccurrence D anchor j (fun _ => zAt (w N) g j) L (U N) o)
      (packet9MarkedPeriodOccurrence D anchor j (fun _ => z) L V o)) atTop (𝓝 0) := by
  classical
  intro w word hRatio hFinite hV hWords
  let finite (N : ℕ) := ∀ k, IsFiniteMeasure (word (U N) k).variation
  let u (N : ℕ) := if finite N then U N else V
  have hu : u =ᶠ[atTop] U := hFinite.mono fun N hN => if_pos hN
  letI (N : ℕ) (k : Fin (o.2.2.1.r+1)) : IsFiniteMeasure (word (u N) k).variation := by
    by_cases hN : finite N
    · simpa only [u, if_pos hN] using hN k
    · simpa only [u, if_neg hN] using hV k
  letI (k : Fin (o.2.2.1.r+1)) : IsFiniteMeasure (word V k).variation := hV k
  have hWord (k : Fin (o.2.2.1.r+1)) :
      Tendsto (fun N => VectorMeasure.etvDist (word (u N) k) (word V k)) atTop (𝓝 0) :=
    (hWords k).congr' (hu.mono fun N hN => by simp only [hN])
  let d := o.2.2.1
  have h := cutPlacedHistory_tendsto_of_ratio D hL j (fun N => zAt (w N) g j) z hz hRatio
    (selectedPlaneOccurrenceFamily d) d.pick o.2.2.2 0
    (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
    (fun i k => selectedPlaneDirections (d.legs i k)) d.sourceSlots (.inr anchor)
    (selectedPlaneOccurrenceFactor d) (fun N => word (u N)) (word V) hWord
  refine h.congr' (hu.mono fun N hN => ?_)
  simp only [packet9MarkedPeriodOccurrence, dite_eq_left hL, hN]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
