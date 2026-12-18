-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBShortLagOrdinaryQuadraticJet
public import TiltedIsing.Impl.RG.RouteBShortLagOrdinarySymbolRead
public import TiltedIsing.Impl.RG.RouteBShortLagReceiverQuadraticTaylor
import TiltedIsing.Impl.Reference.PlaneLabelDictionary
import all TiltedIsing.Impl.RG.RouteBReferencePlaneSeedNeutral
import TiltedIsing.Impl.RG.RouteBReferenceSeedProjection
import all TiltedIsing.Impl.RG.SelectedReceiverLocalReadouts
import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits

/-! # The prepared quadratic contact on the neutral incoming sector -/

public section

open Filter MeasureTheory TiltedIsing.Impl.Reference Packet7R1
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- On a neutral colour word, the incoming Fourier identity transfers the
vanishing bulk quadratic Taylor polynomial to the prepared plane receiver. -/
theorem routeB_preparedQuadraticLocal_zero_of_incoming
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ) (band : ℝ)
    (ν : ℂ → OrdinaryEndpoint) (Q : SourceWord → Raw) (B : SelectedPlaneWords)
    (hQ : Q [] = (bulk D ν g j).value)
    (hIn : Packet9RouteBPreparedIncomingOnBand D j band M Q (routeBReceiverAlternated B))
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hFin : (bulk D ν g j).FiniteAt κ ρ (infraredScale D.shell j))
    (α : Fin 2 → Fin 4) (hα : ∑ i, referenceFlavorCharge (α i) = 0)
    (p : Slots 2 0 → Plane) (hp : ∑ i, p i = 0)
    (hm : ∀ (β : ReceiverLegs 2) i j,
      Integrable (fun x => ‖x i - x j‖ ^ 2) (B 2 0 β Fin.elim0).variation) :
    receiverLocalAction D B Fin.elim0 (planeColourOfLabel D ∘ α) p = 0 := by
  let u : Fin 2 → ℝ × ℝ := fun i => jetLabelSign (α i) • referenceWickAngularMomentum (p (.inl i))
  let col := planeColourOfLabel D ∘ α
  let A (q : Slots 2 0 → Plane) := receiverAction D B Fin.elim0 col q
  let F := (packet7C3SeedPhysicalFactor D 2 : ℂ)
  have hSign (i : Fin 2) (v : ℝ × ℝ) :
      jetLabelSign (α i) • (jetLabelSign (α i) • v) = v := by
    simp only [jetLabelSign]
    split <;> simp
  have hRay (t : ℝ) :
      planeRetainedMomenta α (fun i => t • u i) = fun i => t • p i := by
    funext l
    cases l with
    | inl i =>
      change referenceWickCenterMomentum (jetLabelSign (α i) • (t • u i)) = _
      rw [smul_comm, referenceWickCenterMomentum_smul, show jetLabelSign (α i) • u i = _
        from hSign i _, referenceWickCenterMomentum_angular]
    | inr i => exact i.elim0
  have hCons (t : ℝ) : ∑ i, infraredPhysicalMomenta D.shell.p α (fun l => t • u l) i = 0 := by
    have hFermi := referenceWordMomentum_eq_zero_of_flavorNeutral D.shell.p
      (fun i => (α i, JetMultiIndex.zero)) hα
    have hsplit (i : Fin 2) :
        infraredPhysicalMomenta D.shell.p α (fun l => t • u l) i =
        infraredSignedMomentum (α i) (D.shell.p (infraredLabelFlavor (α i))) +
          t • referenceWickAngularMomentum (p (.inl i)) := by
      unfold infraredPhysicalMomenta infraredSignedMomentum u jetLabelSign
      by_cases h : (α i).val % 2 = 0 <;> simp [h, add_comm]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.smul_sum]
    change jetWordMomentum D.shell.p (fun i => (α i, JetMultiIndex.zero)) + _ = _
    rw [hFermi]
    have hP : ∑ i : Fin 2, p (.inl i) = 0 := by
      simpa [Fintype.sum_sum_type] using hp
    have hC := referenceWickCenterMomentum_sum Finset.univ
      (fun i : Fin 2 => referenceWickAngularMomentum (p (.inl i)))
    simp only [referenceWickCenterMomentum_angular, hP] at hC
    have hAngular : (∑ i : Fin 2, referenceWickAngularMomentum (p (.inl i))) = 0 := by
      have h := congrArg referenceWickAngularMomentum hC
      rw [referenceWickAngularMomentum_center] at h
      simpa [referenceWickAngularMomentum] using h
    rw [hAngular, smul_zero, add_zero]
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hBand : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, momentumNorm (D.A (t • u i)) <
      2 * infraredScale D.shell j := by
    refine Filter.eventually_all.mpr fun i => ?_
    have hNorm : Continuous momentumNorm :=
      ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt
    have hCont : Continuous fun t : ℝ => momentumNorm (D.A (t • u i)) :=
      hNorm.comp (D.A.continuous.comp (continuous_id.smul continuous_const))
    have hZero : momentumNorm (D.A ((0 : ℝ) • u i)) < 2 * infraredScale D.shell j := by
      simpa [momentumNorm] using mul_pos (show (0 : ℝ) < 2 by norm_num) hs
    exact hCont.continuousAt.eventually_lt continuousAt_const hZero
  have hRead : (fun t : ℝ => F * A (fun i => t • p i)) =ᶠ[𝓝 0]
      (fun t : ℝ => (bulk D ν g j).symbol 1 α (fun i => t • u i)) := by
    filter_upwards [hBand] with t ht
    have h := routeB_preparedOrdinarySymbol_of_incoming D j M band _ Q B hQ hIn
      hκ.le hρ hs hFin 0 (by decide) α (fun i => t • u i) hα ht (hCons t)
    change F * A (planeRetainedMomenta α (fun i => t • u i)) = _
      at h
    rwa [hRay] at h
  have hBulk := routeB_bulk_quadraticJet_zero_of_finiteAt D ν g j hκ hρ hFin α u
  have hValue : F * A 0 = 0 := by
    have h := hRead.eq_of_nhds
    simp only [zero_smul] at h
    exact h.trans hBulk.1
  have hPlane := (routeB_receiverQuadratic_hasDerivAt D B col p hp hm).const_mul F
  have hDer := (hPlane.congr_of_eventuallyEq hRead.symm).unique hBulk.2
  have hF : F ≠ 0 := by
    rw [show F = (packet7C3SeedPhysicalFactor D 2 : ℂ) from rfl, packet7C3SeedPhysicalFactor_two]
    exact Complex.ofReal_ne_zero.mpr (mul_pos (packet7C3PositionScale_pos D)
      (packet7C3Parameters D).sqrtDisc_pos).ne'
  have hz := (mul_eq_zero.mp hValue).resolve_left hF
  have hd := (mul_eq_zero.mp hDer).resolve_left hF
  simpa [A, col, hz] using hd

/-- The same prepared receiver has zero quadratic Taylor polynomial off
the neutral sector when its alternating table has the L4 charge support. -/
theorem routeB_preparedQuadraticLocal_zero_of_alternated_neutral
    (D : AdaptedInfraredCutoffData) (B : SelectedPlaneWords)
    (α : Fin 2 → Bool × Bool) (hα : ¬ PlaneFlavourNeutral D α)
    (p : Slots 2 0 → Plane) (hp : ∑ i, p i = 0)
    (hm : ∀ (β : ReceiverLegs 2) i j,
      Integrable (fun x => ‖x i - x j‖ ^ 2) (B 2 0 β Fin.elim0).variation)
    (hB : ∀ β : ReceiverLegs 2, ¬ PlaneFlavourNeutral D (Prod.fst ∘ β) →
      routeBReceiverAlternated B 2 0 β Fin.elim0 = 0) :
    receiverLocalAction D B Fin.elim0 α p = 0 := by
  let χ (i : Fin 2) := (α i).1
  let τ (i : Fin 2) := !(α i).2
  have hColour : (fun i => (χ i, !τ i)) = α := by
    funext i
    simp [χ, τ]
  have hFlip : ¬ PlaneFlavourNeutral D (fun i => (χ i, τ i)) := by
    intro h
    apply hα
    change (∑ i, planeColourCharge D ((α i).1, !(α i).2)) = 0 at h
    change (∑ i, planeColourCharge D (α i)) = 0
    simpa only [planeColourCharge_flip, Finset.sum_neg_distrib, neg_eq_zero] using h
  have hA (q : Slots 2 0 → Plane) : receiverAction D B Fin.elim0 α q = 0 := by
    have h := packet9RouteBReference_projectedSeedLeaf_eq_receiverAction D B Fin.elim0 χ τ q
      (fun β => complexMeasure_isFiniteMeasure_variation _)
    rw [hColour] at h
    change (∑ δ : Fin 2 → JetMultiIndex,
      let β : ReceiverLegs 2 := fun l => ((χ l, τ l), δ l)
      receiverLeaf D (routeBReceiverAlternated B 2 0 β Fin.elim0) (selectedPlaneDirections ∘ β) q) =
      _ at h
    have hZero (δ : Fin 2 → JetMultiIndex) :
        routeBReceiverAlternated B 2 0 (fun l => ((χ l, τ l), δ l)) Fin.elim0 = 0 :=
      hB _ hFlip
    simp_rw [hZero, receiverLeaf_zero, Finset.sum_const_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (by norm_num))
  have h := routeB_receiverQuadratic_hasDerivAt D B α p hp hm
  simp only [hA, sub_zero] at h
  exact h.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
