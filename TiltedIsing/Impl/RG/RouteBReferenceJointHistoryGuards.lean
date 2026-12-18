-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedPreparedSuccessor
public import TiltedIsing.Impl.RG.RouteBReferenceHistoryIntegrability

/-! # Local history guards from the common-price degree sums -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- A positive even word through the source bound has finite spatial
mass when the degree activity sum at its source length is finite. -/
theorem packet9RouteB_jointDegreeSum_spatial_lt_top
    (B : SelectedPlaneWords) (κ ρ : ℝ) (hρ : 0 < ρ) (j M f n : ℕ)
    (hf : 0 < f) (he : Even f) (hn : n ≤ M)
    (h : (∑' f, ∑' v : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
      boundedSourceInputActivity M κ ρ 1 j B ⟨f,n,v⟩) < ⊤)
    (β : ReceiverLegs f) (col : Fin n → Fin 3) :
    (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y) ∂(B f n β col).variation) < ⊤ := by
  let R := ((2 : ℝ)^j)⁻¹
  let K := ∑ i, (selectedPlaneDirections (β i)).length
  let weight := ENNReal.ofReal ((ρ * Real.sqrt R)^f * R^(K+n) / R^2 * (1 : ℝ)^n / n.factorial)
  have hx : boundedSourceInputActivity M κ ρ 1 j B ⟨f,n,β,col⟩ < ⊤ :=
    ((ENNReal.le_tsum (f := fun v => boundedSourceInputActivity M κ ρ 1 j B ⟨f,n,v⟩)
      (β,col)).trans (ENNReal.le_tsum
        (f := fun k => ∑' v : (Fin k → SelectedPlaneLeg) × (Fin n → Fin 3),
          boundedSourceInputActivity M κ ρ 1 j B ⟨k,n,v⟩) f)).trans_lt h
  have hR : 0 < R := by dsimp [R]; positivity
  have hw : weight ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hBound : weight *
      (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(B f n β col).variation) < ⊤ := by
    simpa only [boundedSourceInputActivity, weight, K, R, hf, he, hn, and_self, ite_true] using hx
  exact ENNReal.lt_top_of_mul_ne_top_right hBound.ne hw

/-- Each zero-source occurrence only reads the ordinary input words
at its parent vertices. -/
theorem packet9RouteB_ordinaryOccurrenceRow_eq_of_words
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (B U : SelectedPlaneWords)
    (h : ∀ f, 2 ≤ f → Even f → ∀ β col, B f 0 β col = U f 0 β col)
    {f : ℕ} {β : ReceiverLegs f} (d : SelectedPlaneShape (m := 0) β)
    (col : Fin 0 → Fin 3) (p : Slots f 0) :
    selectedPlaneOccurrenceRow d D g j B col p = selectedPlaneOccurrenceRow d D g j U col p := by
  have ho : ∑ i, d.sources i = 0 := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using (Fintype.card_congr d.sourceSlots).symm
  have hs (i : Fin (d.r+1)) : d.sources i = 0 := by
    exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := d.sources)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq ho)
  have hi (i : Fin (d.r+1)) :
      selectedPlaneVertexInput d B col i = selectedPlaneVertexInput d U col i := by
    have hFields : 2 ≤ d.fields i := by
      obtain ⟨k,hk⟩ := d.fields_even i
      have := d.fields_positive i
      omega
    have hn (n : ℕ) (hzero : n = 0) (c : Fin n → Fin 3) :
        B (d.fields i) n (d.legs i) c = U (d.fields i) n (d.legs i) c := by
      subst n
      exact h (d.fields i) hFields (d.fields_even i) (d.legs i) c
    exact hn (d.sources i) (hs i) _
  have hi' : selectedPlaneVertexInput d B col = selectedPlaneVertexInput d U col := funext hi
  unfold selectedPlaneOccurrenceRow
  rw [hi']

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
