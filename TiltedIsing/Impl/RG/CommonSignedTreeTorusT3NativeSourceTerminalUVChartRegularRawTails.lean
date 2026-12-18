-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularCutSum

import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartAlternatingSeed

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

private theorem tsum_norm_le_of_injective_domination
    {X Y A : Type*} [NormedAddCommGroup A] (f : X → A) (g : Y → A)
    (emb : X → Y) (hEmb : Function.Injective emb)
    (hg : Summable (fun y => ‖g y‖)) (hle : ∀ x, ‖f x‖ ≤ ‖g (emb x)‖) :
    (∑' x, ‖f x‖) ≤ (∑' y, ‖g y‖) := by
  have h := hg.comp_injective hEmb
  have hf := h.of_nonneg_of_le (fun x => norm_nonneg (f x)) hle
  exact (hf.tsum_le_tsum hle h).trans (tsum_comp_le_tsum_of_inj hg (fun _ => norm_nonneg _) hEmb)

private theorem regularChart_alternating_norm_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {l : ℕ}
    (src : Fin l → (ℤ × ℤ) ⧸ Γ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (v : SourcedJetChart Γ) : ‖sourcedJetChartAlternating Γ src 2 κ ρ s hρ hs v‖ ≤ ‖v‖ := by
  let L := sourcedJetChartAlternatingCLM Γ src κ ρ s hρ hs
  have h := sourcedJetChartAlternating_sub_norm_le Γ src 2 κ ρ s hρ hs v 0
  change ‖L v - L 0‖ ≤ ‖v - 0‖ at h
  rw [map_zero, sub_zero, sub_zero] at h
  exact h

/-- Restrict the absolute chart sums to the two long subfamilies and
apply the signed regular comparison on the original lift. -/
theorem physicalT3_uvSmoothAlternating_regular_sub_le_of_unprojectedTails
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin (m+1) → E)
    {κ ρ s H Bshort Btorus Bplane : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (hH : D.shapeConstant ≤ H) :
    let Γ := torusFirstStepModePeriodLattice T
    let src := (fun e : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    let I := {i : PhysicalT3UVChartFibre T w // VacuumRegularInputs D i.2.2.1.val}
    let a (i : I) := physicalT3_uvSmoothChartRegularHistory D w i.val i.property
    let K := Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1))
      (u : VacuumPlanarTuple T (Subtype.val ∘ w) owner),
        {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
    let R := {k : K // VacuumPlanarTupleRegular D k.2.2.1}
    let pick (i : I) := (a i).shortestLift hT
    let isShort (j : I) := (a j).treeLength hT (pick j) < vacuumTreeSystole T / 4
    let alt : SourcedJetChart Γ → SourcedJetChart Γ := sourcedJetChartAlternating Γ src 2 κ ρ s hρ hs
    let t (i : I) : SourcedJetChart Γ := physicalT3_uvSmoothChartRow D β ξ hT G S O cut r o w κ ρ s hρ hs i.val
    let p (k : K) : SourcedJetChart Γ := physicalFieldBarePlanarSmoothChart D β ξ cut.cutoff.weights G S O
      (Subtype.val ∘ w) k.2.1 k.2.2.1 k.2.2.2.val
        (Nat.sub_add_cancel k.2.2.2.property) src κ ρ s hρ hs
    let long (j : I) := vacuumTreeSystole T / 4 ≤ (a j).treeLength hT (pick j)
    let far (j : K) := (T.scale : ℝ) / (24*H) ≤
      2 * (∑ v, ((j.2.2.1.val.1 v).edges.card : ℝ)) + j.2.2.2.val.selectedLength
    Summable (fun i => ‖t i‖) → Summable (fun k => ‖p k‖) →
    physicalT3_uvSmoothOriginalShortNormBound D β ξ hT G S O cut r o w κ ρ s hρ hs Bshort →
    (∑' i : Subtype long, ‖t i.val‖) ≤ Btorus →
    (∑' k : Subtype far, ‖p k.val‖) ≤ Bplane →
    ‖(∑' i, alt (t i)) - ∑' k : R, alt (p k.val)‖ ≤ Bshort + Btorus + Bplane := by
  intro Γ src I a K R pick isShort alt t p long far ht hp hShort hTor hPlane
  have hAlt := regularChart_alternating_norm_le Γ src κ ρ s hρ hs
  let embP : {j : R // far j.val} → Subtype far := fun j => ⟨j.val.val,j.property⟩
  have hEmbP : Function.Injective embP := fun _ _ h =>
    Subtype.val_injective (Subtype.val_injective (congrArg (fun j : Subtype far => j.val) h))
  let embT : {j : I // ¬isShort j} → Subtype long :=
    fun j => ⟨j.val,le_of_not_gt j.property⟩
  have hEmbT : Function.Injective embT := fun _ _ h => Subtype.val_injective (congrArg (fun j : Subtype long => j.val) h)
  have htLong : Summable (fun j : Subtype long => ‖t j.val‖) :=
    ht.comp_injective Subtype.val_injective
  have hpFar : Summable (fun j : Subtype far => ‖p j.val‖) :=
    hp.comp_injective Subtype.val_injective
  let TL := {j : I // ¬isShort j}
  let PL := {j : R // far j.val}
  have htTail : (∑' j : TL, ‖alt (t j.val)‖) ≤ Btorus := by
    with_reducible
      exact (tsum_norm_le_of_injective_domination (A := SourcedJetChart Γ)
        (fun j : TL => alt (t j.val)) (fun j : Subtype long => t j.val)
        embT hEmbT htLong (fun j => hAlt (t j.val))).trans hTor
  have hpTail : (∑' j : PL, ‖alt (p j.val.val)‖) ≤ Bplane := by
    with_reducible
      exact (tsum_norm_le_of_injective_domination (A := SourcedJetChart Γ)
        (fun j : PL => alt (p j.val.val)) (fun j : Subtype far => p j.val)
        embP hEmbP hpFar (fun j => hAlt (p j.val.val))).trans hPlane
  have htAlt : Summable (fun i : I => ‖alt (t i)‖) :=
    ht.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => hAlt (t j)
  have hpR : Summable (fun j : R => ‖p j.val‖) :=
    hp.comp_injective Subtype.val_injective
  have hpAlt : Summable (fun j : R => ‖alt (p j.val)‖) :=
    hpR.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => hAlt (p j.val)
  with_reducible
    exact physicalT3_uvSmoothAlternating_regular_sub_le_of_shortAndLongBounds
      D β ξ hT G S O cut r o w (H := H) (Bshort := Bshort) (Btorus := Btorus) (Bplane := Bplane)
      hρ hs hH htAlt hpAlt hShort htTail hpTail

end TiltedIsing.Impl.RG.Packet3
