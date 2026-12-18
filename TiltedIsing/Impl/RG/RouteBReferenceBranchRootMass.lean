-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRootMass
public import TiltedIsing.Impl.RG.DensityMarkedOrdinaryCentered
import all TiltedIsing.Impl.RG.RouteBReferenceUntrimmedColour
import all TiltedIsing.Impl.RG.DensityInitialContractions
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalProjection

/-! # Joint branch mass at translated retained coefficients -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private abbrev MarkedBranchDatum :=
  Σ r : ℕ, Σ _ : JetKernelOneStepColorDatum (r+2), Fin (r+2)

private noncomputable def branchSlot {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (V U : Raw) (d : MarkedBranchDatum) : Raw :=
  fun n α x => ((d.1+2).factorial : ℂ)⁻¹ *
    sourceRGRawColorContraction g (d.1+2) d.2.1 (Function.update (fun _ => V) d.2.2 U) n α x

private theorem branchSlot_inactive {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (V U : Raw) (d : MarkedBranchDatum)
    (n : ℕ) (α : Fin (2*n+2) → JetLeg) (x : Fin (2*n+2) → Pt)
    (hd : ¬(Even d.2.1.external ∧ 2 ≤ d.2.1.external ∧ d.1 + 1 ≤ d.2.1.pairs)) :
    branchSlot g V U d (2*n+2) α x = 0 := by
  unfold branchSlot
  by_cases he : 2*n+2 = d.2.1.external
  · have hp : d.2.1.pairs < d.1 + 1 := by
      by_contra! hp
      exact hd ⟨he ▸ ⟨n+1, by omega⟩, he ▸ (by omega), hp⟩
    rw [sourceRGRawColorContraction_eq_zero_of_pairs_lt g _ hp]
    exact mul_zero _
  · rw [show sourceRGRawColorContraction g (d.1+2) d.2.1
          (Function.update (fun _ => V) d.2.2 U) (2*n+2) α x = 0 from dite_eq_right he,
      mul_zero]

private theorem branchSlot_translate_norm {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (hCov : PhysicalT2SourceCovariant p U) (e : Fin 3) (d : MarkedBranchDatum)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) :
    ‖branchSlot g (U []) (U [(selectedPatchFourierCoord t,e)]) d n α x‖ =
      ‖branchSlot g (U []) (U [(0,e)]) d n α (fun l => x l-t)‖ := by
  rcases d with ⟨r, d, root⟩
  simp only [branchSlot, norm_mul]
  exact congrArg (fun u => ‖(((r+2).factorial : ℂ)⁻¹)‖ * u)
    (routeB_translatedColour_norm g d U hCov root e n α x t)

private theorem branchSlot_translated_summable_of_active {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (hCov : PhysicalT2SourceCovariant p U) (e : Fin 3)
    (n : ℕ) (α : Fin (2*n+2) → JetLeg) (x : Fin (2*n+2) → Pt)
    (h : Summable fun z : Pt × SourceRGRawActiveOutgoingDatum =>
      ‖branchSlot g (U []) (U [(0,e)]) z.2.val (2*n+2) α (fun l => x l-z.1)‖) :
    Summable fun z : Pt × MarkedBranchDatum =>
      ‖branchSlot g (U []) (U [(selectedPatchFourierCoord z.1,e)]) z.2 (2*n+2) α x‖ := by
  let emb (z : Pt × SourceRGRawActiveOutgoingDatum) : Pt × MarkedBranchDatum := (z.1,z.2.val)
  have he : Function.Injective emb := fun u v eq =>
    Prod.ext (congrArg (fun z : Pt × MarkedBranchDatum => z.1) eq)
      (Subtype.ext (congrArg (fun z : Pt × MarkedBranchDatum => z.2) eq))
  let F (z : Pt × MarkedBranchDatum) :=
    ‖branchSlot g (U []) (U [(selectedPatchFourierCoord z.1,e)]) z.2 (2*n+2) α x‖
  have hF : Summable (F ∘ emb) := h.congr fun z =>
    (branchSlot_translate_norm g U hCov e z.2.val _ α x z.1).symm
  have hExt : Function.extend emb (F ∘ emb) 0 = F := by
    funext z
    by_cases hz : Even z.2.2.1.external ∧ 2 ≤ z.2.2.1.external ∧ z.2.1+1 ≤ z.2.2.1.pairs
    · exact he.extend_apply _ _ (z.1, ⟨z.2,hz⟩)
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨⟨t,d⟩,rfl⟩; exact hz d.property)]
      exact (show F z = 0 by
        dsimp only [F]
        rw [branchSlot_inactive g _ _ _ n α x hz, norm_zero]).symm
  have hSum := hF.hasSum
  rw [← hasSum_extend_zero he, hExt] at hSum
  exact hSum.summable

private theorem summable_norm_fintype_sum {B : Type*} (m : B → ℕ)
    (F : ∀ b, Fin (m b) → ℂ) (h : Summable fun z : Σ b, Fin (m b) => ‖F z.1 z.2‖) :
    Summable fun b => ‖∑ l, F b l‖ := by
  have hMass := ((summable_sigma_of_nonneg (fun z : Σ b, Fin (m b) =>
    norm_nonneg (F z.1 z.2))).mp h).2
  simp only [tsum_fintype] at hMass
  exact hMass.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => norm_sum_le _ _)

private theorem branchRoot_eq_sum_slots {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) (e : CoefficientRgEdge)
    (r : ℕ) (d : JetKernelOneStepColorDatum (r+2))
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    orderedFieldRoot g U [e] (.inr (.inr ⟨r,d⟩)) n a x =
      ∑ l : Fin (r+2), branchSlot g (U []) (U [e]) ⟨r,d,l⟩ n a x := by
  simp only [orderedFieldRoot, allocate_singleton_eq_sum_update, Finset.mul_sum, branchSlot]

private theorem branchDatum_summable_fintype_sum
    (H : Pt × MarkedBranchDatum → ℂ) (h : Summable (fun z => ‖H z‖)) :
    Summable fun z : Pt × (Σ r : ℕ, JetKernelOneStepColorDatum (r+2)) =>
      ‖∑ l : Fin (z.2.1+2), H (z.1, ⟨z.2.1,z.2.2,l⟩)‖ := by
  let B := Pt × (Σ r : ℕ, JetKernelOneStepColorDatum (r+2))
  let m (b : B) := b.2.1+2
  let E (z : Σ b : B, Fin (m b)) : Pt × MarkedBranchDatum :=
    (z.1.1, ⟨z.1.2.1, z.1.2.2, z.2⟩)
  let Q (z : Pt × MarkedBranchDatum) : Σ b : B, Fin (m b) :=
    ⟨(z.1, ⟨z.2.1,z.2.2.1⟩), z.2.2.2⟩
  have hE : Function.Injective E := (show Function.LeftInverse Q E from fun _ => rfl).injective
  exact summable_norm_fintype_sum m (fun b l => H (E ⟨b,l⟩)) (h.comp_injective hE)

/-- A fixed positive even coefficient with nonconstant jet order
has a joint untrimmed branch mass from the counted outgoing estimate. -/
theorem routeB_translatedBranchRoots_summable_of_discMass_of_order
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hReserve : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (U : SourceWord → Raw) (hCov : PhysicalT2SourceCovariant p U) (e : Fin 3)
    (V : JetKernel p) (hOrd : U [] = V.value) (hV : V.FiniteAt κ ρ s)
    (hSmall : c₁ / cΓ * (V.normAt κ ρ s).toReal ≤ 1 / 2)
    (hDisc : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U [(0,e)] i.1 i.2.1 i.2.2‖)
    (n : ℕ) (α : Fin (2*n+2) → JetLeg) (x : Fin (2*n+2) → Pt)
    (ha : n + jetWordOrder α ≠ 0) :
    Summable fun z : Pt × (Σ r : ℕ, JetKernelOneStepColorDatum (r+2)) =>
      ‖orderedFieldRoot g U [(selectedPatchFourierCoord z.1,e)] (.inr (.inr z.2))
        (2*n+2) α x‖ := by
  have hMass := sourceRGRawActiveOutgoingBranchMass_of_ordinaryReserve G hκ hρ 1
    (by simpa only [inv_one, norm_one] using hReserve) V hV hSmall (U [(0,e)]) hDisc
  let T (i : SourceRGRawSourceIndex) (d : SourceRGRawActiveOutgoingDatum) :=
    branchSlot g (U []) (U [(0,e)]) d.val (2*i.1+2) i.2.1 i.2.2
  have hT : Summable fun v : SourceRGRawSourceIndex × SourceRGRawActiveOutgoingDatum =>
      sourceRGRawAnchoredRemainderWeight 0 κ ρ (s/2) v.1 * ‖T v.1 v.2‖ := by
    simpa only [T, sourceRGRawActiveOutgoingBranchKernel, sourceRGRawNormalize,
      branchSlot, hOrd, inv_one, one_pow, one_mul] using hMass
  have hActive := routeB_translatedRoots_summable_of_centeredMass_of_order
    hκ.le hρ G.scale_pos T hT n α x ha
  have hAll := branchSlot_translated_summable_of_active g U hCov e n α x hActive
  let H (z : Pt × MarkedBranchDatum) :=
    branchSlot g (U []) (U [(selectedPatchFourierCoord z.1,e)]) z.2 (2*n+2) α x
  have hSum := branchDatum_summable_fintype_sum H hAll
  refine hSum.congr ?_
  rintro ⟨t, r, d⟩
  exact congrArg (fun w : ℂ => ‖w‖)
    (branchRoot_eq_sum_slots g U (selectedPatchFourierCoord t,e) r d (2*n+2) α x).symm

end TiltedIsing.Impl.RG.Packet3
