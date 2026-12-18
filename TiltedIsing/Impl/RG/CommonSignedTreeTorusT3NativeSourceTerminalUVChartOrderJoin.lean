-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartFibreReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVRootSupport
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSitePolynomial

/-! # Regrouping signed UV source coefficients on the incident chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

private theorem uvAllocatedAmplitude_eq_zero_of_not_incident
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (w : Fin m → E)
    (L : GeneratorSpace (Fintype.card X[T]) →ₗ[ℂ] GeneratorSpace n)
    (h : PhysicalTorusOuterHistory J[T,E] k n) (owner : Fin m → Fin k)
    (hbad : ¬ VacuumTorusAllocationIncident w owner h.1) :
    physicalT3OuterAllocatedAmplitude F β ξ hT cut y C w L h owner = 0 := by
  have hz := physicalVacuumAllocatedAmplitudes_eq_zero_of_not_incident F β ξ hT cut y w owner h.1 hbad
  dsimp only at hz
  simp only [physicalT3OuterAllocatedAmplitude, outerBBFProduct, hz, mul_zero, zero_mul]

private theorem uvProjected_positive_sum {I A B : Type*} [Fintype I]
    [AddCommMonoid A] [AddCommMonoid B] [Module ℂ A]
    (project : A →+ B) (P : Prop) [Decidable P] (a : I → ℂ) (v : I → A) :
    (if P then project (∑ i, a i • v i) else 0) =
      ∑ i, project (a i • (if P then v i else 0)) := by
  by_cases h : P <;> simp [h]

/-- The finite order of the signed UV chart reads as the projected
positive field part of the original coefficient of that source word. -/
theorem physicalT3_uvSmoothChart_connectedOrder_projected
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    {E : Finset CoefficientRgEdge} {m q : ℕ} (w : Fin (m+1) → E)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (k : ℕ)
    (I : Fin q ↪ Fin G.modes)
    (hSupport : ∀ j, nativeAdaptedInfraredCutoff (movingNativeChart O) 0
      (physicalT3NativeMomentum G (movingNativeChart O) (I j)) ≠ 0) :
    let D := movingNativeChart O
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites 0
    let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (Finset.univ.image I))
    let e := (fun e : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    let ψ (a : JetLeg) (x : HexCoord ⧸ Γ[T]) := physicalT3SiteGenerator G D (a,x)
    let read := sourcedJetChartPolynomial Γ[T] e κ ρ s (2 * G.modes) ψ
    let A := PhysicalTorusOuterHistory J[T,E] (k+1) G.modes
    letI : Fintype A := by unfold A PhysicalTorusOuterHistory; infer_instance
    let U := fun owner : Fin (m+1) → Fin (k+1) =>
      {q : Fin (k+1) → TorusFirstTreesInput T J[T,E] // VacuumTorusAllocationIncident w owner q}
    project (read (∑ owner, ∑ p : U owner, ∑ h : UVNativeTupleHistory p.val,
      physicalT3_uvSmoothChartRow F β ξ hT G S O cut r o w κ ρ s hρ hs ⟨k,owner,p,h⟩)) =
    project (∑ h : A, coefficientRgSourceTaylorReadout (fun X =>
      physicalT3OuterEmissionAmplitude F β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) C L h) w •
      (if 2 ≤ physicalT3OuterEmittedDegree h then physicalT3OuterEmittedWord h else 0)) := by
  intro D C L project e ψ read A
  letI : Fintype A := by unfold A PhysicalTorusOuterHistory; infer_instance
  intro U
  simp only [map_sum, physicalT3OuterEmissionAmplitude_eq_allocatedSum, Finset.sum_smul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro owner _
  let H := fun p : Fin (k+1) → TorusFirstTreesInput T J[T,E] => UVNativeTupleHistory p
  let f (h : A) := project
    (physicalT3OuterAllocatedAmplitude F β ξ hT cut G.twist C w L h owner •
      (if 2 ≤ physicalT3OuterEmittedDegree h then physicalT3OuterEmittedWord h else 0))
  let grouped (p : Fin (k+1) → TorusFirstTreesInput T J[T,E]) :=
    ∑ h : H p, ∑ u : Fin h.degree → Fin (2*G.modes), f (h.assign u)
  let B := Σ p : Fin (k+1) → TorusFirstTreesInput T J[T,E],
    Σ h : H p, Fin h.degree → Fin (2*G.modes)
  let equiv : B ≃ A :=
    ⟨fun x => x.2.1.assign x.2.2, fun x => ⟨x.1, ⟨x.2.1,x.2.2.1,x.2.2.2.1⟩, x.2.2.2.2⟩,
      by rintro ⟨p, ⟨c,S,h⟩, u⟩; rfl, by rintro ⟨p,c,S,h,u⟩; rfl⟩
  have hGroup : (∑ h : A, f h) = ∑ p, grouped p := by
    rw [← equiv.sum_comp f]
    exact (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun _ _ => Fintype.sum_sigma _)
  change _ = ∑ h : A, f h
  rw [hGroup]
  have hz (p : {p : Fin (k+1) → TorusFirstTreesInput T J[T,E] //
      ¬ VacuumTorusAllocationIncident w owner p}) : grouped p.val = 0 := by
    apply Finset.sum_eq_zero
    intro h _
    apply Finset.sum_eq_zero
    intro u _
    rw [show f (h.assign u) = 0 by
      simp only [f, uvAllocatedAmplitude_eq_zero_of_not_incident F β ξ hT cut G.twist C w L
        (h.assign u) owner p.property, zero_smul, map_zero]]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun p => VacuumTorusAllocationIncident w owner p) grouped,
    Finset.sum_eq_zero (fun p _ => hz p), add_zero]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro h _
  have hread := physicalT3_uvSmoothChartRow_projected F β ξ hT G S O cut r o ho
    w κ ρ s hρ hs ⟨k, owner, p, h⟩ I hSupport
  exact hread.trans (uvProjected_positive_sum project.toAddMonoidHom (2 ≤ h.degree)
    (fun u => physicalT3OuterAllocatedAmplitude F β ξ hT cut G.twist C w L (h.assign u) owner)
    (fun u => physicalT3OuterEmittedWord (h.assign u)))

end TiltedIsing.Impl.RG.Packet3
