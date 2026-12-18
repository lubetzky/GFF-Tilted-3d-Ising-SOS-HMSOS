-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCap
public import TiltedIsing.Impl.RG.SelectedFiniteWindowCommonKineticRead

/-! # Uniqueness of the ordinary receiving word limits -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- A limit in the weighted word variation is unique on each positive
ordinary receiving word, including when two spatial prices were used. -/
theorem preparedOrdinaryWordLimit_eq_of_weightedVariation
    {ι : Type*} {l : Filter ι} [l.NeBot] (κ κ' R : ℝ) (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ')
    (U : ι → SelectedPlaneWords) (V V' : SelectedPlaneWords) (q : SelectedScalarInputWord) :
    let word (Y : SelectedPlaneWords) := Y q.1.val 0 q.2 Fin.elim0
    Tendsto (fun t => ∫⁻ y, referencePlanar_steinerWeight κ (R • y)
      ∂(word (U t) - word V).variation) l (𝓝 0) →
    Tendsto (fun t => ∫⁻ y, referencePlanar_steinerWeight κ' (R • y)
      ∂(word (U t) - word V').variation) l (𝓝 0) →
    word V = word V' := by
  intro word hV hV'
  let : Nonempty (Slots q.1.val 0) := ⟨.inl ⟨0,q.1.property.2⟩⟩
  have hLower (J : SelectedPlaneWords) (k : ℝ) (hk : 0 ≤ k) (t : ι) :
      VectorMeasure.etvDist (word (U t)) (word J) ≤
        ∫⁻ y, referencePlanar_steinerWeight k (R • y) ∂(word (U t)-word J).variation := by
    rw [VectorMeasure.etvDist, ← lintegral_one]
    exact lintegral_mono fun y => referencePlanar_steinerWeight_one_le k hk (R • y)
  have h₁ := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hV
    (fun _ => zero_le) (hLower V κ hκ)
  have h₂ := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hV'
    (fun _ => zero_le) (hLower V' κ' hκ')
  have hs := h₁.add h₂
  rw [zero_add] at hs
  apply (VectorMeasure.etvDist_eq_zero_iff _ _).mp
  refine le_antisymm (ge_of_tendsto hs (.of_forall fun t => ?_)) zero_le
  simpa only [VectorMeasure.etvDist_comm (word (U t)) (word V)] using
    VectorMeasure.etvDist_triangle (word V) (word (U t)) (word V')

/-- The ordinary retained cuts use the positive zero-source words of their
input. Equality of these words preserves the signed measures. -/
theorem finiteWindowGroupedOrdinaryCutAt_congr_words
    (G : NativePositionShellGeometry) (U V : SelectedPlaneWords)
    (h : ∀ q : SelectedScalarInputWord, U q.1.val 0 q.2 Fin.elim0 = V q.1.val 0 q.2 Fin.elim0)
    {r : ℕ} (p : FiniteWindowGroupedCutIndex r) :
    finiteWindowGroupedOrdinaryCutAt G U p = finiteWindowGroupedOrdinaryCutAt G V p := by
  unfold finiteWindowGroupedOrdinaryCutAt
  rw [show (fun i => U (p.1 i).1.val 0 (p.1 i).2 Fin.elim0) =
    (fun i => V (p.1 i).1.val 0 (p.1 i).2 Fin.elim0) from funext fun i => h (p.1 i)]

/-- Equality of the incoming positive ordinary words preserves the
undivided signed kinetic read. -/
theorem finiteWindowGroupedKineticPlaneRead_congr_words
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (U V : SelectedPlaneWords)
    (h : ∀ q : SelectedScalarInputWord, U q.1.val 0 q.2 Fin.elim0 = V q.1.val 0 q.2 Fin.elim0) :
    finiteWindowGroupedKineticPlaneRead D z j U = finiteWindowGroupedKineticPlaneRead D z j V := by
  funext p
  unfold finiteWindowGroupedKineticPlaneRead
  rw [finiteWindowGroupedOrdinaryCutAt_congr_words _ U V h]

/-- The signed grouped step descends to the positive ordinary input
words. Its restored contacts descend to the same word projection. -/
theorem StagedOrdinaryGroupedPlaneStep.congr_words
    (D : AdaptedInfraredCutoffData) (z Z : ℂ) (j : ℕ) (U V : SelectedPlaneWords)
    (h : ∀ q : SelectedScalarInputWord, U q.1.val 0 q.2 Fin.elim0 = V q.1.val 0 q.2 Fin.elim0)
    (v : ∀ q : SectorWord 0, VM q.1 0) :
    let atom (Y : SelectedPlaneWords) (l : NativePositionLocalLabel 0) :=
      (∑' p, finiteWindowGroupedPlaneOrdinaryContact D z (1+Z) j Y l p) -
        finiteWindowKineticContacts Z 0 l
    StagedOrdinaryGroupedPlaneStep D z (1+Z) j U (atom U) v →
      StagedOrdinaryGroupedPlaneStep D z (1+Z) j V (atom V) v := by
  intro atom hStep
  have ha : atom U = atom V := by
    funext l
    unfold atom
    apply congrArg (fun c : ℂ => c - finiteWindowKineticContacts Z 0 l)
    apply tsum_congr
    intro p
    unfold finiteWindowGroupedPlaneOrdinaryContact
    rw [finiteWindowGroupedOrdinaryCutAt_congr_words _ U V h]
  rw [← ha]
  unfold StagedOrdinaryGroupedPlaneStep at hStep ⊢
  dsimp only at hStep ⊢
  simp only [← finiteWindowGroupedOrdinaryCutAt_congr_words _ U V h]
  exact hStep

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
