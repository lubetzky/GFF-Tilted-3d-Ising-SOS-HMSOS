-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceRows
public import TiltedIsing.Impl.Reference.PlaneFourierReadout
import TiltedIsing.Impl.Reference.PlaneLeafBound

/-! # Ordered chirality weights in a fixed scalar Wick matching -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- After expanding the transported profiles in edge colours, move each chirality factor
to the leaf that owns its ordered source slot. This fixes the pick, matching, jet labels
and spectator momenta. The common exterior coefficient is kept outside the loop integral. -/
theorem routeB_scalarMatching_chiralitySum_eq_orderedLeaves
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {m : ℕ} (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (Y : SelectedPlaneWords) (col : Fin m → Fin 3) (coupling : Fin 3 → Bool → ℂ)
    (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin d.q))
    (weight : ℂ)
    (hc : (diracWickContractionGraph (selectedPlaneOccurrenceFamily d).blackVertex
      (selectedPlaneOccurrenceFamily d).whiteVertex σ).reachableSetoid = ⊤)
    (hm : ∀ e, selectedPlaneBlackColour d (σ e) = selectedPlaneWhiteColour d e) :
    let A := selectedPlaneOccurrenceFamily d
    let dirs v := selectedPlaneDirections ∘ d.legs v
    let G := diracWickConnectedIncidence 0 A.blackVertex A.whiteVertex σ hc
    let p := G.routeMomenta (retainedCharge (retainedVertex d.pick d.sourceSlots) κ)
    let μ k v := planeLegMomentum d.pick d.sourceSlots σ (p k) κ v
    let spec e := planeWickSpectrum D g j (selectedPlaneBlackColour d (σ e))
      (planeBlackDirs d.pick dirs (σ e)) (planeWhiteDirs d.pick dirs e)
    let leaf k (v : Fin (d.r + 1)) (ω : Fin (d.sources v) → Bool) :=
      (∏ i, coupling (col (d.sourceSlots.symm ⟨v,i⟩)) (ω i)) *
        planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D)
          (Y (d.fields v) (d.sources v) (d.legs v) (packet9MarkedChiralityColour ∘ ω)) (μ k v)
    (∑ ω : Fin m → Bool, (∏ i, coupling (col i) (ω i)) *
      (weight * planeRoutedReadoutTerm D g j A d.pick 0 (selectedPlaneBlackColour d)
        (selectedPlaneWhiteColour d) dirs d.sourceSlots
        (selectedPlaneVertexInput d Y (packet9MarkedChiralityColour ∘ ω)) κ σ)) =
      weight * (((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ Fintype.card {v : Fin (d.r + 1) // v ≠ (0 : Fin (d.r + 1))} *
          ∫ k, (∏ e, spec e (p k e)) * ∏ v, ∑ ω, leaf k v ω
            ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)))) := by
  classical
  intro A dirs G p μ spec leaf
  let K := {e : Fin d.q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane
  let ν : Measure K := Measure.pi fun _ => volume
  let V (ω : Fin m → Bool) := selectedPlaneVertexInput d Y (packet9MarkedChiralityColour ∘ ω)
  let L (k : K) := ∏ e, spec e (p k e)
  let B (k : K) (ω : Fin m → Bool) :=
    ∏ v, planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (V ω v) (μ k v)
  let c (ω : Fin m → Bool) := ∏ i, coupling (col i) (ω i)
  let a : ℂ := (((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^
    Fintype.card {v : Fin (d.r + 1) // v ≠ (0 : Fin (d.r + 1))}
  let s : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hLine : Integrable L ν := integrable_routed_prod G _ spec
    (fun _ => continuous_planeWickSpectrum D g j hz _ _ _)
    (fun _ => bounded_planeWickSpectrum D g j hz _ _ _)
    (fun _ => integrable_planeWickSpectrum D g j hz _ _ _)
  have hμ (v : Fin (d.r + 1)) : Continuous (fun k : K => μ k v) := by
    apply continuous_pi
    intro l
    rcases l with l | l
    · dsimp only [μ, planeLegMomentum]
      rcases h : d.pick.symm ⟨v,l⟩ with b | (w | t)
      · simp only [Sum.elim_inl]
        exact continuous_routeMomenta G _ (σ.symm b)
      · simp only [Sum.elim_inr, Sum.elim_inl]
        exact (continuous_routeMomenta G _ w).neg
      · exact Fin.elim0 t
    · exact continuous_const
  have hInt (ω : Fin m → Bool) : Integrable (fun k => c ω * (L k * B k ω)) ν := by
    letI (v : Fin (d.r + 1)) : IsFiniteMeasure (V ω v).variation :=
      complexMeasure_isFiniteMeasure_variation _
    have hB : Continuous (fun k : K => B k ω) :=
      continuous_finsetProd _ fun v _ => (continuous_planeLeafReadout _ _ (V ω v)).comp (hμ v)
    apply Integrable.const_mul
    apply hLine.mul_bdd hB.aestronglyMeasurable (c := ∏ v, (V ω v).variation.real Set.univ)
    exact Filter.Eventually.of_forall fun k => by
      dsimp only [B]
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ =>
        norm_planeLeafReadout_le _ _ (V ω v) (μ k v)
  have hPoint (k : K) : (∑ ω, c ω * (L k * B k ω)) = L k * ∏ v, ∑ ω, leaf k v ω := by
    let e := d.sourceSlots.arrowCongr (Equiv.refl Bool)
    have hprod (ω : Fin m → Bool) :
        c ω = ∏ v, ∏ i, coupling (col (d.sourceSlots.symm ⟨v,i⟩)) (ω (d.sourceSlots.symm ⟨v,i⟩)) := by
      let F (l : Σ v, Fin (d.sources v)) :=
        coupling (col (d.sourceSlots.symm l)) (ω (d.sourceSlots.symm l))
      calc
        c ω = ∏ l, F l := by
          simpa [c, F] using (d.sourceSlots.symm.prod_comp
            (fun i : Fin m => coupling (col i) (ω i))).symm
        _ = _ := Fintype.prod_sigma' (fun v i => F ⟨v,i⟩)
    simp only [← mul_left_comm (L k), ← Finset.mul_sum]
    congr 1
    rw [Fintype.prod_sum]
    apply Fintype.sum_equiv (e.trans (Equiv.piCurry (fun v (_ : Fin (d.sources v)) => Bool)))
    intro ω
    rw [hprod, ← Finset.prod_mul_distrib]
    rfl
  change (∑ ω, c ω * (weight * planeRoutedReadoutTerm D g j A d.pick 0
      (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d) dirs d.sourceSlots (V ω) κ σ)) =
    weight * (s * (a * ∫ k, L k * ∏ v, ∑ ω, leaf k v ω ∂ν))
  have hTerm (ω : Fin m → Bool) :
      planeRoutedReadoutTerm D g j A d.pick 0 (selectedPlaneBlackColour d)
        (selectedPlaneWhiteColour d) dirs d.sourceSlots (V ω) κ σ =
      s * (a * ∫ k, L k * B k ω ∂ν) := by
    unfold planeRoutedReadoutTerm
    rw [dite_eq_left hc, dite_eq_left hm]
  simp_rw [hTerm]
  calc
    _ = weight * (s * (a * ∑ ω, ∫ k, c ω * (L k * B k ω) ∂ν)) := by
      simp only [integral_const_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ac_rfl
    _ = _ := by rw [← integral_finsetSum _ (fun ω _ => hInt ω)]; simp_rw [hPoint]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
