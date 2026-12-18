-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVPlanarImages
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitSum
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeOrder
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVCutoffSplit
import Mathlib.Tactic

/-! # Signed ultraviolet comparison at the original source positions -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical

/-- After restricting the planar side to the prescribed source positions,
the short counterpart of every short torus row is still present.
Nonzero source images can therefore be discarded on the long planar
branch alone. The omitted planar branch keeps the same restriction. -/
theorem physicalT3_nativeUV_principalCutoffDefect_hasSum_of_bareMass
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (himage : ∀ j : Fin 2, ∀ (p q : HexCoord) (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (p : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (q : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j p q γ‖) ∧
      HasSum (physicalVacuumNativeSiteImage S O j p q)
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j i k))
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (k : ℕ) (j : Fin 2)
    (hshortImage : ∀ (a : VacuumRegularAllocatedHistory D T (k := k+1) e) (u : a.Lifts hT),
      a.treeLength hT u < vacuumTreeSystole T / 4 → u.val.2 = 0) :
    let A := VacuumRegularAllocatedHistory D T (k := k+1) e
    let Q (a : A) := physicalVacuumRegularTorusTreeRow D β ξ hT G cut S O r e j a
    let plane (a : A) (u : a.Lifts hT) :=
      if u.val.2 = 0 then physicalVacuumRegularPlaneTreeRow D β ξ hT G cut S O e j a u else 0
    let short (a : A) := physicalVacuumRegularShortTreeRow D β ξ hT G cut S O r e j a (a.shortestLift hT)
    let R (a : A) :=
      ({unused : Unit // a.treeLength hT (a.shortestLift hT) < vacuumTreeSystole T / 4} × a.Change) ⊕
      ({unused : Unit // ¬ a.treeLength hT (a.shortestLift hT) < vacuumTreeSystole T / 4} ⊕
        {u : a.Lifts hT // ¬ a.treeLength hT u < vacuumTreeSystole T / 4})
    let regular (z : Σ a, R a) :=
      Sum.elim (fun i => short z.1 i.2) (Sum.elim (fun _ => Q z.1) (fun u => -plane z.1 u.val)) z.2
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
    let I := PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) 0
    let H := Σ i : I, Σ _ : {o : Fin (m+1) → Fin (k+1) //
      VacuumTorusAllocationIncident e o i.1 ∧ ¬ VacuumRegularInputs D i.1},
      VacuumFirstExceptionalEndpoint D i.1 × Unit
    let exceptional (z : H) := physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist C e z.1 z.2.1.val
    let K := VacuumPositiveOmittedPlanarCutoffHistory D T (Subtype.val ∘ e) k
    let omitted (z : K) :=
      if z.2.1.val.2 = 0 then
        -physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
          z.1 z.2.1 z.2.2.1 j else 0
    let row := Sum.elim regular (Sum.elim exceptional omitted)
    (∀ l : Fin 2, Summable (fun v : Σ k, VacuumPositivePlanarCutoffHistory T (Subtype.val ∘ e) k =>
      ‖physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
        v.2.1 v.2.2.1 v.2.2.2 l‖)) →
    Summable (fun z => ‖row z‖) ∧ HasSum row
      (coefficientRgSourceTaylorReadout
        (fun X => physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X j (k+1)) e -
        ∑' i : VacuumPositivePlanarCutoffHistory T (Subtype.val ∘ e) k,
          if i.2.1.val.2 = 0 then physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O
            (Subtype.val ∘ e) i.1 i.2.1 i.2.2 j else 0) := by
  intro A Q plane short R regular C I H exceptional K omitted row hBare
  let P₀ (u : VacuumPositiveRegularPlanarCutoffHistory D hT e k) :=
    physicalVacuumPlanarCutoffRow D β ξ hT cut S O e u.1.1 u.1.2.1 u.1.2.2 u.2 j
  let P (u : VacuumPositiveRegularPlanarCutoffHistory D hT e k) :=
    if u.2.val.val.val.2 = 0 then P₀ u else 0
  have hP₀ : Summable (fun z => ‖P₀ z‖) :=
    (((physicalVacuumPositivePlanarCutoff_regularMass_of_summable hT cut e hBare).prod_factor j).sigma_factor k)
  have hP : Summable (fun z => ‖P z‖) := hP₀.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => by
    by_cases hz : z.2.val.val.val.2 = 0 <;> simp [P, hz])
  have hPEq (a : A) (u : a.Lifts hT) :
      plane a u = P ⟨a, a.planarLiftEquiv D hT u⟩ := by
    have him : ((a.planarLiftEquiv D hT u).val.val.val).2 = u.val.2 := by
      let L := vacuumRegularLiftReference D T hT e a.1 a.2.1
      exact congrArg Prod.snd (vacuumRegularPlanarTupleFibreEquiv_apply D T hT e a.1 a.2.1
        L.endpoint L.embedded L.projects L.small L.source L.incident L.aligned u)
    change (if u.val.2 = 0 then _ else _) = (if ((a.planarLiftEquiv D hT u).val.val.val).2 = 0 then _ else _)
    rw [him]
    rfl
  have hα (a : A) : Summable (fun u => ‖plane a u‖) :=
    ((hP.sigma_factor a).comp_injective (a.planarLiftEquiv D hT).injective).congr
      (fun u => congrArg norm (hPEq a u).symm)
  have hFibre (a : A) : Summable (fun z => ‖regular ⟨a,z⟩‖) ∧
      HasSum (fun z => regular ⟨a,z⟩) (Q a - ∑' u, plane a u) := by
    have hs := physicalVacuumRegularShortTree_hasSum_of_periodization
      D β hβ ξ hξ hT G cut hy₀ hy₁ hy₂ S O r j (himage j) e a (a.shortestLift hT)
    apply splitFibre_hasSum _ _ (a.shortestLift hT) (a.shortLift_iff hT)
      (Q a) (plane a) (short a) (hα a) (fun _ => hs.1)
    intro h
    have he := hshortImage a (a.shortestLift hT) h
    simpa only [plane, he, ite_true, physicalVacuumRegularPlaneTreeRow] using hs.2
  have hm := tsum_finite_sigma_of_norm (fun a z => regular ⟨a,z⟩) (fun a => (hFibre a).1)
  have hRegSum : (∑' z, regular z) = (∑' a, Q a) - ∑' z, P z := by
    rw [hm.2, hP.of_norm.tsum_sigma, ← Summable.tsum_sub Summable.of_finite Summable.of_finite]
    apply tsum_congr
    intro a
    rw [(hFibre a).2.tsum_eq]
    congr 1
    exact (tsum_congr (hPEq a)).trans ((a.planarLiftEquiv D hT).tsum_eq (fun u => P ⟨a,u⟩))
  have hOmit₀ := physicalVacuumPositivePlanarCutoff_omittedMass_of_summable hT cut e hBare j k
  have hOmit : Summable (fun i => ‖omitted i‖) :=
    hOmit₀.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => by
      by_cases hz : z.2.1.val.2 = 0 <;> simp [omitted, hz])
  have hExc : Summable (fun i => ‖exceptional i‖) := Summable.of_finite
  let excluded := ∑ i : I, ∑ owner : Fin (m+1) → Fin (k+1),
    if VacuumTorusAllocationIncident e owner i.1 ∧ ¬ VacuumRegularInputs D i.1 then
      ∑' _mark : VacuumFirstExceptionalEndpoint D i.1,
        physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist C e i owner else 0
  have hExcSum : (∑' z, exceptional z) = excluded := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul] using
      exceptionalChanges_tsum_eq
        (M := fun i : I => VacuumFirstExceptionalEndpoint D i.1)
        (fun i owner => VacuumTorusAllocationIncident e owner i.1 ∧ ¬ VacuumRegularInputs D i.1)
        (fun i owner (_ : Unit) => physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist C e i owner)
  have h := hasSum_firstChange_of_parts (Equiv.refl _) regular exceptional omitted row
    (fun _ => rfl) hm.1 hExc hOmit hRegSum hExcSum rfl
  refine ⟨h.1, ?_⟩
  rw [physicalTorusUVSiteLogOrder_readout_eq_regular_and_exceptionalCutoff D β ξ hT G S O cut r G.sites e j k]
  have hBareOrder := physicalT3_nativeUV_planarOrder_filter_images_of_bareMass
    hT cut e hBare (· = 0) j k
  let bare (i : VacuumPositivePlanarCutoffHistory T (Subtype.val ∘ e) k) :=
    if i.2.1.val.2 = 0 then physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O
      (Subtype.val ∘ e) i.1 i.2.1 i.2.2 j else 0
  change HasSum row ((∑' a, Q a) + excluded - ∑' i, bare i)
  let keep (γ : Fin m → rgPeriodLattice T.basis) := γ = 0
  let b' (i : VacuumPositivePlanarCutoffHistory T (Subtype.val ∘ e) k) :=
    @ite ℂ (keep i.2.1.val.2) (Classical.propDecidable _)
      (physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
        i.1 i.2.1 i.2.2 j) 0
  let p' (i : VacuumPositiveRegularPlanarCutoffHistory D hT e k) :=
    @ite ℂ (keep i.2.val.val.val.2) (Classical.propDecidable _) (P₀ i) 0
  let o' (i : K) :=
    @ite ℂ (keep i.2.1.val.2) (Classical.propDecidable _)
      (physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
        i.1 i.2.1 i.2.2.1 j) 0
  have hBareEq : (∑' i, bare i) = (∑' z, P z) - ∑' z, omitted z := by
    calc
      _ = ∑' i, b' i := tsum_congr fun i => by
        by_cases hi : i.2.1.val.2 = 0 <;> simp [bare, b', keep, hi]
      _ = (∑' i, p' i) + ∑' i, o' i := hBareOrder.symm
      _ = _ := by
        have hpEq : (∑' i, p' i) = ∑' i, P i := tsum_congr fun i => by
          by_cases hi : i.2.val.val.val.2 = 0 <;> simp [p', P, keep, hi]
        have hoEq : (∑' i, o' i) = ∑' i, -omitted i := tsum_congr fun i => by
          by_cases hi : i.2.1.val.2 = 0 <;> simp [o', omitted, keep, hi]
        rw [hpEq, hoEq, tsum_neg, sub_eq_add_neg]
  rw [hBareEq]
  convert h.2 using 1 <;> ring

end TiltedIsing.Impl.RG.Packet3
