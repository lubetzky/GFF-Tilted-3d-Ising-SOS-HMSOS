-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineCoefficient
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineFibreTrim
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickTrimTransport

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickFibrePushforward
import Mathlib.Tactic

/-! # The fixed trim on the signed coefficient of a distinguished mark -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The marked coefficient prior to exterior averaging at one complete
label and fixed retained sites. -/
@[expose] noncomputable def wickSineMarkedCompleteCoefficient
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g dg : JetKernelOneStepPairingData p) (s : ℝ)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (α : Fin (q + q + (n + 1)) → JetLeg)
    (x : RGAnchoredPositionTuple n) : ℂ :=
  ∑' u : Fin (q + q) → JetLeg × Pt,
    let z := jetKernelOneStepOccurrences u (α ∘ Fin.natAdd (q + q)) x.val
    if (fun i => (z i).1) = α then wickSineMarkedCompleteRow d h g dg s o mask K z else 0

/-- The fixed trim of the signed coefficient is paid by the actual
spatial fibres for the same mark. The retained case projects to the
original outgoing sites, and the sampled case uses their fixed image. -/
theorem wickSineMarkedCompleteCoefficient_trimMass_le_of_summable [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (D : InfraredShellData) (k : ℕ) (κ s : ℝ)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g dg : JetKernelOneStepPairingData p)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (α : Fin (q + q + (n + 1)) → JetLeg)
    (hK : ∀ i leaf, L i = some leaf →
      K i = (sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient)
    (hα : ∀ i leaf, L i = some leaf →
      (fun k : Fin 2 => α ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))) =
        jetQuadraticWord leaf.flavor JetMultiIndex.zero) :
    let P := wickSinePivot L pivot
    let A := wickSineMarkedCompleteRow d h g dg s o mask K
    let C := wickSineMarkedCompleteCoefficient d h g dg s o mask K α
    let t := infraredScale D k
    Summable (fun z : {z : Fin (q + q + (n + 1)) → JetLeg × Pt //
        (z ((d.words root).get (P root))).2 = 0} => A z.val) →
    let I := WickSineLabelledFibre d L root pivot α
    let e := (WickSineLabelledFibre.centered : I ↪ WickCenteredCoordinates d root P)
    let pos (u : I) := wickCenteredExternal d root P
      (wickSinePivot_get_of_retained d L pivot root 0 hpin) (e u)
    let F (u : I) := wickSineJetMarkedFibre s d h g dg mask K L root pivot u.val.1 u.val.2 o
    wickSineCompleteRetainedMass κ t C ≤
      (∑' u : I, ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites t (pos u).val))) *
        ‖F u‖ₑ) ∧
    ∀ (j : Fin (n + 1)) (m : JetMultiIndex),
      wickSineCompleteSampleMass D k κ C j m ≤
        ∑' u : I, ∑' y : Pt, ENNReal.ofReal (t ^ m.order * Real.exp (κ *
            wickSpatialLength (wickSpatialSites t (jetTaylorOutput (pos u) j y)))) *
          ‖F u * (jetTaylorMonomial ((pos u).val j) m * (m.order.factorial : ℂ) *
              jetTaylorSampling D k m.order ((pos u).val j) y)‖ₑ := by
  intro P A C t hA I embed pos F
  let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root P
  let Y := (i : Fin (r + 1)) →
    {y : {y : Fin (d.words i).length → JetLeg × Pt // (y (P i)).2 = 0} //
      wickSineRelativeCenter (L i) y.val}
  let X := {y : Fin (r + 1) → Pt // y root = 0}
  let v (u : Y × X) := ((fun i => (u.1 i).val), u.2)
  let label (u : Y × X) := fun i => ((e.symm (v u)).val i).1
  let hpin' := wickSinePivot_get_of_retained d L pivot root 0 hpin
  let out (u : Y × X) := wickCenteredExternal d root P hpin' (v u)
  let G (u : Y × X) := wickSineJetMarkedFibre s d h g dg mask K L root pivot u.1 u.2 o
  have hC (x : RGAnchoredPositionTuple n) :
      C x = ∑' u : {u : I // pos u = x}, F u.val := by
    let S : Set (Y × X) := {u | label u = α ∧ out u = x}
    let E : {u : I // pos u = x} ≃ S :=
      { toFun := fun u => ⟨u.val.val, u.val.property, u.property⟩
        invFun := fun u => ⟨⟨u.val, u.property.1⟩, u.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hc := wickSineMarkedCompleteRow_eq_grouped_of_summable d h g dg s o mask K L root pivot
      hpin α x hK hα hA
    change C x = ∑' u : Y × X, if label u = α ∧ out u = x then G u else 0 at hc
    calc
      _ = ∑' u : Y × X, S.indicator G u := by
        rw [hc]
        apply tsum_congr
        intro u
        simp only [Set.indicator, S, Set.mem_ofPred_eq]
        split_ifs <;> rfl
      _ = ∑' u : S, G u.val := (tsum_subtype _ _).symm
      _ = _ := (E.tsum_eq (fun u => G u.val)).symm
  refine ⟨wickFibreRetainedMass_le_of_coefficients pos F C hC _, ?_⟩
  intro j m
  unfold wickSineCompleteSampleMass
  let W (v : Fin (n + 1) → Pt) := ENNReal.ofReal
    (t ^ m.order * Real.exp (κ * wickSpatialLength (wickSpatialSites t v)))
  let sample (x : RGAnchoredPositionTuple n) (y : Pt) :=
    jetTaylorMonomial (x.val j) m * (m.order.factorial : ℂ) *
      jetTaylorSampling D k m.order (x.val j) y
  refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
    (fun v => W v * ‖∑' x, ∑' y, if jetTaylorOutput x j y = v then C x * sample x y else 0‖ₑ)).trans ?_
  exact wickFibreSampleMass_le_of_coefficients pos F C hC (fun x y => jetTaylorOutput x j y) sample W

end TiltedIsing.Impl.RG.Packet3
