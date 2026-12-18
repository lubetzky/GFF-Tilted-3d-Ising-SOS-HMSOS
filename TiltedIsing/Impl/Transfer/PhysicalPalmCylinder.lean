-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalPalmSection
public import TiltedIsing.Impl.Transfer.PhysicalReconstructionConditioning

/-! # The horizontal-face event is a diagonal cylinder
§6.2.3 [`sec:hmsos-rooting`]. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open Filter MeasureTheory Topology
noncomputable section
open scoped Classical

/-- A horizontal reference face above the origin triangle is equivalent to
`φ(k,k)=k` in any common lift, §6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalPalmEvent_mk_iff {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) :
    physicalPalmEvent (Quotient.mk _ H) ↔
      ∃ k : ℤ, rootingT1Height H.1 (k,k) = k := by
  constructor
  · rintro ⟨K,hK⟩
    obtain ⟨k,hk⟩ := Quotient.exact hK
    refine ⟨k,?_⟩
    rw [hk,physicalPalm_reference_translate K.1]
    change rootingT1Height K.1.1 (k-k,k-k) + k = k
    have hz : rootingT1Height K.1.1 (0,0) = 0 := K.2
    simpa only [sub_self,hz,zero_add]
  · rintro ⟨k,hk⟩
    let K : PhysicalHmsosHeightClass n Θ₁ Θ₂ :=
      ⟨physicalHmsosTranslate (-k,-k,-k) H.1,
        physicalHmsosTranslate_mem n Θ₁ Θ₂ H.1 H.2 (-k,-k,-k)⟩
    have hz : rootingT1Height K.1 0 = 0 := by
      rw [physicalPalm_reference_translate H]
      change rootingT1Height H.1 (0- -k,0- -k) + -k = 0
      simpa [hk]
    refine ⟨⟨K,hz⟩,?_⟩
    exact (Quotient.sound (show (physicalHmsosDiagonalSetoid n Θ₁ Θ₂).r H K from
      ⟨-k,rfl⟩)).symm

/-- The section event is exactly the presence of the normal-`x₃` lozenge
at the fixed origin black triangle in the projected matching,
§6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalPalmEvent_iff_projectedFace {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) :
    physicalPalmEvent (Quotient.mk _ H) ↔
      (blackVertex 0,whiteVertex 0) ∈ surfacePlaquetteImage (rootingT1Config H.1) := by
  rw [physicalPalmEvent_mk_iff]
  constructor
  · rintro ⟨k,hk⟩
    have hc : IsSurfacePlaquette (rootingT1Config H.1) (k,k,k-1) 2 := by
      rw [physicalPalm_reference_graph H]
      simp [IsSurfacePlaquette,occupiedCubeConfiguration,TiltedIsing.unitVec,hk]
    refine ⟨⟨⟨(k,k,k-1),2⟩,hc⟩,?_⟩
    simp [surfacePlaquetteEdge,plaquetteEdge,diagProj,blackVertex,whiteVertex]
  · rintro ⟨⟨⟨c,i⟩,hc⟩,he⟩
    change plaquetteEdge c i = (blackVertex 0,whiteVertex 0) at he
    have ho : edgeOrientation (blackVertex 0) (whiteVertex 0) = 2 := by
      simpa [lozengeNeighbor,honeycombNeighborCoord] using edgeOrientation_blackNeighbor 0 2
    have hi := congrArg (fun e : HexVertex × HexVertex => edgeOrientation e.1 e.2) he
    rw [plaquetteEdge_orientation,ho] at hi
    subst i
    have hfirst := congrArg (fun e : HexVertex × HexVertex => e.1.1) he
    change diagProj c - (1,1) = (0,0) at hfirst
    have hx := congrArg Prod.fst hfirst
    have hy := congrArg Prod.snd hfirst
    simp only [diagProj,Prod.fst_sub,Prod.snd_sub] at hx hy
    have hcx : c.1 = c.2.2+1 := by omega
    have hcy : c.2.1 = c.2.2+1 := by omega
    rw [physicalPalm_reference_graph H] at hc
    have hc' : c.2.2 < rootingT1Height H.1 (c.1,c.2.1) ∧
        ¬ (c.2.2+1 < rootingT1Height H.1 (c.1,c.2.1)) := by
      simpa [IsSurfacePlaquette,occupiedCubeConfiguration,TiltedIsing.unitVec] using hc
    refine ⟨c.2.2+1,?_⟩
    rw [hcx,hcy] at hc'
    omega

/-- Decorated diagonal configurations retain their projected lozenge edge
indicators as local coordinates, §6.2.3 [`sec:hmsos-rooting`]. -/
abbrev PhysicalPalmDiagonalData (Decoration : Type*) :=
  ((HexVertex × HexVertex) → Bool) × Decoration

/-- The fixed normal-`x₃` edge cylinder `A₃(o)` in diagonal coordinates,
§6.2.3 [`sec:hmsos-rooting`]. -/
def physicalPalmCylinder (Decoration : Type*) : Set (PhysicalPalmDiagonalData Decoration) :=
  {ω | ω.1 (blackVertex 0,whiteVertex 0) = true}

/-- The horizontal-face cylinder is clopen for every decoration space,
§6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalPalmCylinder_isClopen {Decoration : Type*} [TopologicalSpace Decoration] :
    IsClopen (physicalPalmCylinder Decoration) := by
  exact (isClopen_discrete ({true} : Set Bool)).preimage
    ((continuous_apply (blackVertex 0,whiteVertex 0)).comp continuous_fst)

/-- Conditioning any locally convergent decorated diagonal law on the actual
horizontal-face cylinder preserves convergence if its limiting probability
is positive, §6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalPalm_conditioning_converges {Decoration : Type*}
    [TopologicalSpace Decoration] [MeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    [OpensMeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    [Nonempty (PhysicalPalmDiagonalData Decoration)]
    {μs : ℕ → ProbabilityMeasure (PhysicalPalmDiagonalData Decoration)}
    {μ : ProbabilityMeasure (PhysicalPalmDiagonalData Decoration)}
    (hμ : Tendsto μs atTop (𝓝 μ))
    (hpos : 0 < μ (physicalPalmCylinder Decoration)) :
    Tendsto (fun n => conditionProbabilityMeasure (μs n) (physicalPalmCylinder Decoration))
      atTop (𝓝 (conditionProbabilityMeasure μ (physicalPalmCylinder Decoration))) :=
  tendsto_conditionProbabilityMeasure_of_tendsto hμ _ physicalPalmCylinder_isClopen hpos

end
end TiltedIsing.Impl.Transfer
