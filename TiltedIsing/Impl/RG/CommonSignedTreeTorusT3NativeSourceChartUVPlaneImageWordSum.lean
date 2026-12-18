-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneImageSliceCoordinates
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneGroupedWords

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- The production readout nests histories inside the connected order.
Move the prescribed image condition to the tuple, then use the signed
outgoing assignment sum on that same image. -/
theorem physicalFieldBarePlanar_cutoffZero_bareImage_eq_wordCoordinates_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (I : Finset (Fin (2*G.modes)))
    (hI : 2 ≤ I.card) (γ : Fin m → rgPeriodLattice T.basis) :
    let Q (k : ℕ) := Σ owner : Fin (m+1) → Fin (k+1), VacuumPlanarTuple T e owner
    let P := Σ k, Q k
    let H (p : P) := PhysicalFieldBarePlanarHistory p.2.2.val.1 G.modes
    let F (p : P) := UVPlaneFastTupleHistory p.2.2.val.1
    let row (i : Σ p, H p) :=
      physicalFieldBarePlanarCutoffRow D β ξ w G S O e i.1.2.1 i.1.2.2 i.2 0 I
    let word (p : P) (h : F p) :=
      physicalFieldBarePlanarBBFFactor D β ξ w G S O e p.2.1 p.2.2 h *
        (monomialBasis G.modes).coord I (ExteriorAlgebra.ιMulti ℂ h.degree (fun j =>
          physicalFieldBarePlanarRetainedWave G S O 0 (h.emitter j).2))
    let B k := {x : Σ p : Q k, H ⟨k,p⟩ // x.1.2.val.2 = γ}
    let chosen : Set P := {p | p.2.2.val.2 = γ}
    Summable (fun i => ‖row i‖) →
    (∑' k, ∑' x : B k, row ⟨⟨k,x.val.1⟩,x.val.2⟩) =
      ∑' p : chosen, ∑' h : {h : F p.val // 2 ≤ h.degree}, word p.val h.val := by
  intro Q P H F row word B chosen hAbs
  let toChosen : (Σ k, B k) ≃ (Σ p : chosen, H p.val) :=
    { toFun := fun ⟨k,⟨⟨p,x⟩,hx⟩⟩ => ⟨⟨⟨k,p⟩,hx⟩,x⟩
      invFun := fun ⟨⟨⟨k,p⟩,hx⟩,x⟩ => ⟨k,⟨⟨p,x⟩,hx⟩⟩
      left_inv := by rintro ⟨k,⟨⟨p,x⟩,hx⟩⟩; rfl
      right_inv := by rintro ⟨⟨⟨k,p⟩,hx⟩,x⟩; rfl }
  let incl : (Σ p : chosen, H p.val) → Σ p, H p := fun x => ⟨x.1.val,x.2⟩
  have hIncl : Function.Injective incl := by
    rintro ⟨⟨p,hp⟩,x⟩ ⟨⟨q,hq⟩,y⟩ h
    change (⟨p,x⟩ : Σ p, H p) = ⟨q,y⟩ at h
    cases h
    rfl
  let f (x : Σ k, B k) := row (incl (toChosen x))
  have hf : Summable f := hAbs.of_norm.comp_injective (hIncl.comp toChosen.injective)
  calc
    _ = ∑' x, f x := hf.tsum_sigma.symm
    _ = ∑' x, row (incl x) := toChosen.tsum_eq (fun x => row (incl x))
    _ = _ := physicalFieldBarePlanar_cutoffZero_imageSlice_eq_wordCoordinates_of_summable
      D β ξ w G S O e I hI (· = γ) hAbs

end TiltedIsing.Impl.RG.Packet3
