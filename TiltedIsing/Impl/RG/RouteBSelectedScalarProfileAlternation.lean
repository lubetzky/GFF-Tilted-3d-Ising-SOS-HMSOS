-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunSelectedPlaneRows
public import TiltedIsing.Impl.Reference.PlaneFourierReadout
import TiltedIsing.Impl.Reference.PlaneLeafBound
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead
import TiltedIsing.Impl.Reference.W4B1OrdinarySector

/-! # Permutation expansion on the scalar cut at ordered source momenta -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem routed_sum_fieldPermutations
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {m : ℕ} (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin s.q))
    (U : ∀ v, Equiv.Perm (Fin (s.fields v)) → VM (s.fields v) (s.sources v))
    [∀ v π, IsFiniteMeasure (U v π).variation]
    (c : ∀ v, Equiv.Perm (Fin (s.fields v)) → ℂ) :
    let A := selectedPlaneOccurrenceFamily s
    let read (V : ∀ v, VM (s.fields v) (s.sources v)) :=
      planeRoutedReadoutTerm D g j A s.pick 0 (selectedPlaneBlackColour s)
        (selectedPlaneWhiteColour s) (fun v => selectedPlaneDirections ∘ s.legs v)
        s.sourceSlots V κ σ
    read (fun v => ∑ π, c v π • U v π) =
      ∑ π : ∀ v, Equiv.Perm (Fin (s.fields v)), (∏ v, c v (π v)) * read (fun v => U v (π v)) := by
  classical
  intro A read
  let pick := s.pick
  let χ := selectedPlaneBlackColour s
  let ψ := selectedPlaneWhiteColour s
  let dirs v := selectedPlaneDirections ∘ s.legs v
  let P := packet7C3Parameters D
  let slot := s.sourceSlots
  change planeRoutedReadoutTerm D g j A pick 0 χ ψ dirs slot
      (fun v => ∑ π, c v π • U v π) κ σ = _
  have hRead :
      read (fun v => ∑ π, c v π • U v π) =
        ∑ π : ∀ v, Equiv.Perm (Fin (s.fields v)), (∏ v, c v (π v)) * read (fun v => U v (π v)) := by
    unfold read planeRoutedReadoutTerm
    split
    next hc =>
      split
      next hm =>
        let G := diracWickConnectedIncidence 0 A.blackVertex A.whiteVertex σ hc
        let charge := retainedCharge (retainedVertex pick slot) κ
        let K := {e : Fin s.q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane
        let ν : Measure K := Measure.pi fun _ => volume
        let p (k : K) := G.routeMomenta charge k
        let μ k v := planeLegMomentum pick slot σ (p k) κ v
        let spec e := planeWickSpectrum D g j (χ (σ e))
          (planeBlackDirs pick dirs (σ e)) (planeWhiteDirs pick dirs e)
        let weight (k : K) := ∏ e, spec e (p k e)
        let leaf v π k := planeLeafReadout P (planeHalf_pos D) (U v π) (μ k v)
        let C : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^
            Fintype.card {v : Fin (s.r+1) // v ≠ 0})
        let term (π : ∀ v, Equiv.Perm (Fin (s.fields v))) (k : K) :=
          weight k * ∏ v, leaf v (π v) k
        have hMom (v : Fin (s.r+1)) : Continuous (fun k : K => μ k v) := by
          apply continuous_pi
          intro l
          rcases l with l | l
          · dsimp only [μ, planeLegMomentum]
            rcases hp : pick.symm ⟨v,l⟩ with b | (w | t)
            · simp only [Sum.elim_inl]
              exact continuous_routeMomenta G _ (σ.symm b)
            · simp only [Sum.elim_inr, Sum.elim_inl]
              exact (continuous_routeMomenta G _ w).neg
            · exact t.elim0
          · exact continuous_const
        have hWeight : Integrable weight ν := integrable_routed_prod G charge spec
          (fun _ => continuous_planeWickSpectrum D g j hz _ _ _)
          (fun _ => bounded_planeWickSpectrum D g j hz _ _ _)
          (fun _ => integrable_planeWickSpectrum D g j hz _ _ _)
        have hTerm (π : ∀ v, Equiv.Perm (Fin (s.fields v))) : Integrable (term π) ν := by
          have hLeaf : Continuous (fun k : K => ∏ v, leaf v (π v) k) :=
            continuous_finsetProd _ fun v _ =>
              (continuous_planeLeafReadout P _ (U v (π v))).comp (hMom v)
          apply hWeight.mul_bdd hLeaf.aestronglyMeasurable
            (c := ∏ v, (U v (π v)).variation.real Set.univ)
          exact Filter.Eventually.of_forall fun k => by
            rw [norm_prod]
            exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ =>
              norm_planeLeafReadout_le P _ (U v (π v)) (μ k v)
        have hLeafSum (k : K) (v : Fin (s.r+1)) :
            planeLeafReadout P (planeHalf_pos D) (∑ π, c v π • U v π) (μ k v) =
              ∑ π, c v π * leaf v π k := by
          let f := planeLeafPhase P (planeHalf_pos D) (μ k v)
          have hF := measurable_planeLeafPhase P (planeHalf_pos D) (μ k v)
          have hBound : ∀ x, ‖f x‖ ≤ 1 := fun x => (norm_planeLeafPhase P _ (μ k v) x).le
          unfold planeLeafReadout
          rw [VectorMeasure.integral_finsetSum_vectorMeasure]
          · exact Finset.sum_congr rfl fun π _ =>
              integral_complex_smul_vectorMeasure (U v π) (c v π) f hF hBound
          · intro π _
            let : IsFiniteMeasure ((c v π • U v π).variation) := by
              rw [VectorMeasure.variation_smul]
              infer_instance
            exact Integrable.of_bound (C := 1) hF.aestronglyMeasurable
              (Filter.Eventually.of_forall hBound)
        simp only [← mul_assoc (↑↑(Equiv.Perm.sign σ) : ℂ)
            ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^
              Fintype.card {v : Fin (s.r+1) // v ≠ 0})]
        change (C * ∫ k, weight k *
          ∏ v, planeLeafReadout P (planeHalf_pos D) (∑ π, c v π • U v π) (μ k v) ∂ν) =
          ∑ π, (∏ v, c v (π v)) * (C * ∫ k, term π k ∂ν)
        calc
          _ = C * ∫ k, ∑ π, (∏ v, c v (π v)) * term π k ∂ν := by
            congr 1
            apply integral_congr_ae
            filter_upwards with k
            simp_rw [hLeafSum k]
            rw [Fintype.prod_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun π _ => by
              rw [Finset.prod_mul_distrib]
              unfold term
              ring
          _ = _ := by
            rw [integral_finsetSum _ (fun π _ => (hTerm π).const_mul _), Finset.mul_sum]
            refine Finset.sum_congr rfl fun π _ => ?_
            rw [integral_const_mul]
            ring
      next _ => simp
    next _ => simp
  exact hRead

/-- The normalized restored matching row expands into local field permutations.
The ordered source slots and the full profile weight are fixed during the expansion. -/
theorem routeB_scalarProfileAlternatedMatching_eq_sum
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {m : ℕ} (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (R : SelectedPlaneWords) (col : Fin m → Fin 3)
    (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin s.q))
    (weight : ℂ) :
    let read (V : ∀ v, VM (s.fields v) (s.sources v)) :=
      weight * planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily s) s.pick 0
        (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s)
        (fun v => selectedPlaneDirections ∘ s.legs v) s.sourceSlots V κ σ
    let permuted (π : ∀ v, Equiv.Perm (Fin (s.fields v))) :=
      (∏ v, (π v).sign : ℂ) * read (fun v =>
        (R (s.fields v) (s.sources v)
          (fun l => (((s.legs v (π v l)).1.1, !(s.legs v (π v l)).1.2), (s.legs v (π v l)).2))
          (fun l => col (s.sourceSlots.symm ⟨v,l⟩))).map (fun x => x ∘ Sum.map (π v).symm id))
    let V v := ∑ π : Equiv.Perm (Fin (s.fields v)), ((π.sign : ℂ) / (s.fields v).factorial) •
      (R (s.fields v) (s.sources v)
        (fun l => (((s.legs v (π l)).1.1, !(s.legs v (π l)).1.2), (s.legs v (π l)).2))
        (fun l => col (s.sourceSlots.symm ⟨v,l⟩))).map (fun x => x ∘ Sum.map π.symm id)
    read V =
      ∑ π : ∀ v, Equiv.Perm (Fin (s.fields v)),
        (∏ v, ((s.fields v).factorial : ℂ)⁻¹) * permuted π := by
  intro read permuted V
  let U (v : Fin (s.r+1)) (π : Equiv.Perm (Fin (s.fields v))) :=
    (R (s.fields v) (s.sources v)
      (fun l => (((s.legs v (π l)).1.1, !(s.legs v (π l)).1.2), (s.legs v (π l)).2))
      (fun l => col (s.sourceSlots.symm ⟨v,l⟩))).map (fun x => x ∘ Sum.map π.symm id)
  let (v) (π) : IsFiniteMeasure (U v π).variation := by
    let := complexMeasure_isFiniteMeasure_variation (R (s.fields v) (s.sources v)
      (fun l => (((s.legs v (π l)).1.1, !(s.legs v (π l)).1.2), (s.legs v (π l)).2))
      (fun l => col (s.sourceSlots.symm ⟨v,l⟩)))
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  change read
    (fun v => ∑ π, ((π.sign : ℂ) / ((s.fields v).factorial : ℂ)) • U v π) = _
  have h := routed_sum_fieldPermutations D g j hz s κ σ U
    (fun v π => (π.sign : ℂ) / ((s.fields v).factorial : ℂ))
  dsimp only at h
  dsimp only [read]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  change weight * ((∏ v, ((π v).sign : ℂ) / ((s.fields v).factorial : ℂ)) *
      planeRoutedReadoutTerm D g j _ s.pick 0 _ _ _ s.sourceSlots (fun v => U v (π v)) κ σ) =
    (∏ v, ((s.fields v).factorial : ℂ)⁻¹) *
      ((∏ v, (π v).sign : ℂ) * read (fun v => U v (π v)))
  rw [Finset.prod_div_distrib, div_eq_mul_inv, Finset.prod_inv_distrib]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
