-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularLiftPositive
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartAlternatingRowSupport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarRow
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularFibreSum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartLiftSumTransport
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartLiftTailTransport

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- For a fixed source word, compare the actual alternating regular
torus series with the original planar series using one lift transport
for the short comparison and the planar long cutoff. -/
theorem physicalT3_uvSmoothAlternating_regular_sub_le_of_originalLiftBounds
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin (m+1) → E)
    {κ ρ s Bshort Btorus Bplane : ℝ} (hρ : 0 < ρ) (hs : 0 < s) :
    let Γ := torusFirstStepModePeriodLattice T
    let src := (fun e : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    let I := {i : PhysicalT3UVChartFibre T w // VacuumRegularInputs D i.2.2.1.val}
    let a (i : I) := physicalT3_uvSmoothChartRegularHistory D w i.val i.property
    let J := Σ i : I, (a i).Lifts hT
    let K := Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1))
      (u : VacuumPlanarTuple T (Subtype.val ∘ w) owner),
        {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
    let R := {k : K // VacuumPlanarTupleRegular D k.2.2.1}
    let positive (j : J) := 2 ≤ j.1.val.2.2.2.degree
    let pick (i : I) := (a i).shortestLift hT
    let isShort (j : J) := (a j.1).treeLength hT j.2 < vacuumTreeSystole T / 4
    let alt := sourcedJetChartAlternating Γ src 2 κ ρ s hρ hs
    let t (i : I) := alt (physicalT3_uvSmoothChartRow D β ξ hT G S O cut r o w κ ρ s hρ hs i.val)
    let p (k : R) := alt (physicalFieldBarePlanarSmoothChart D β ξ cut.cutoff.weights G S O
      (Subtype.val ∘ w) k.val.2.1 k.val.2.2.1 k.val.2.2.2.val
        (Nat.sub_add_cancel k.val.2.2.2.property) src κ ρ s hρ hs)
    ∀ (F : Subtype positive ≃ R) (far : R → Prop),
    (∀ j : Subtype positive, ¬isShort j.val → far (F j)) →
    Summable (fun i => ‖t i‖) → Summable (fun k => ‖p k‖) →
    (∑' i : {i : I // isShort ⟨i,pick i⟩ ∧ 2 ≤ i.val.2.2.2.degree},
      ‖t i.val - p (F ⟨⟨i.val,pick i.val⟩, i.property.2⟩)‖) ≤ Bshort →
    (∑' i : {i : I // ¬isShort ⟨i,pick i⟩}, ‖t i.val‖) ≤ Btorus →
    (∑' k : Subtype far, ‖p k.val‖) ≤ Bplane →
    ‖(∑' i, t i) - ∑' k, p k‖ ≤ Bshort + Btorus + Bplane := by
  classical
  intro Γ src I a J K R positive pick isShort alt t p F far hFar ht hp hShort hTorus hPlane
  let q (j : J) := if hj : positive j then p (F ⟨j,hj⟩) else 0
  have hz j (hj : ¬positive j) : q j = 0 := dite_eq_right hj
  have hq (j : Subtype positive) : q j.val = p (F j) := dite_eq_left j.property
  obtain ⟨hsum, hread⟩ := uvLiftSum_transport_of_support positive F q p hz hq hp
  have hFarSum : Summable (fun k : Subtype far => ‖p k.val‖) :=
    hp.comp_injective Subtype.val_injective
  have hTail := (uvLiftTail_transport_of_support positive (fun j => ¬isShort j) far F
    q p hz hq hFar hFarSum).trans hPlane
  let M := {i : I // isShort ⟨i,pick i⟩}
  let P : Set M := {i | 2 ≤ i.val.val.2.2.2.degree}
  let f (i : M) := ‖t i.val - q ⟨i.val,pick i.val⟩‖
  have hSupp : Function.support f ⊆ P := by
    intro i hi
    by_contra hn
    have hdeg : ¬2 ≤ i.val.val.2.2.2.degree := hn
    have htz : t i.val = 0 :=
      physicalT3_uvSmoothAlternatingChartRow_eq_zero_of_degree_lt_two D β ξ hT G S O
        cut r o w src hρ hs i.val.val (lt_of_not_ge hdeg)
    exact hi (by simp only [f, htz, hz ⟨i.val,pick i.val⟩ hdeg, sub_zero, norm_zero])
  let e : P ≃ {i : I // isShort ⟨i,pick i⟩ ∧ 2 ≤ i.val.2.2.2.degree} :=
    { toFun := fun i => ⟨i.val.val, i.val.property, i.property⟩
      invFun := fun i => ⟨⟨i.val,i.property.1⟩,i.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hShort' : (∑' i : M, f i) ≤ Bshort := by
    let b (i : {i : I // isShort ⟨i,pick i⟩ ∧ 2 ≤ i.val.2.2.2.degree}) :=
      ‖t i.val - p (F ⟨⟨i.val,pick i.val⟩, i.property.2⟩)‖
    calc
      (∑' i : M, f i) = ∑' i : P, f i.val :=
        (tsum_subtype_eq_of_support_subset hSupp).symm
      _ = ∑' i : P, b (e i) := tsum_congr fun i =>
        congrArg (fun x => ‖t i.val.val - x‖) (hq ⟨⟨i.val.val,pick i.val.val⟩, i.property⟩)
      _ = ∑' i, b i := e.tsum_eq b
      _ ≤ Bshort := hShort
  rw [← hread]
  exact norm_sub_tsum_lifts_le (fun i => isShort ⟨i,pick i⟩) (fun i u => isShort ⟨i,u⟩)
    pick (fun i u => (a i).shortLift_iff hT u) t q ht hsum hShort' hTorus hTail

end TiltedIsing.Impl.RG.Packet3
