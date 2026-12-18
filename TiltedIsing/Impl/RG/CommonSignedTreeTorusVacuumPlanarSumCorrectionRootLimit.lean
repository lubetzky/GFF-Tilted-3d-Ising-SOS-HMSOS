-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionDatumMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionOrderedSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Assemble the positive correction envelopes on the literal ordered field roots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge
open scoped Topology

/-- The absolute envelope associated with one colour datum at its
outgoing sector. In the matching degree it keeps all compatible
histories of the input after applying the original colour mask. -/
@[expose] noncomputable def vacuumPlanarCorrectionColorEnvelope
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (E : Fin (r+1) → Raw) : Raw :=
  sourceRGRawSector (fun α x => (vacuumPlanarCorrectionDatumEnvelope d.family g.value
    (sourceRGRawMaskedInput d.family d.mask E) α x : ℂ))

/-- A fixed colour datum of a window correction converges and is
bounded by its full ungrouped history mass. This keeps both the mask
and the cast along the actual retained degree. -/
theorem vacuumPlanarCorrectionColor_limit_of_histories
    {I : Type*} {l : Filter I} {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (K : I → Fin (r+1) → Raw) (V E : Fin (r+1) → Raw)
    (hlim : ∀ i n α x, Tendsto (fun t => K t i n α x) l (𝓝 (V i n α x)))
    (hK : ∀ t i n α x, ‖K t i n α x‖ ≤ ‖E i n α x‖)
    (hV : ∀ i n α x, ‖V i n α x‖ ≤ ‖E i n α x‖)
    (α : Fin d.external → JetLeg) (x : Fin d.external → Pt)
    (hE : ∀ σ : Equiv.Perm (Fin d.external), Summable (fun i =>
      ‖correctionRetainedHistoryRow d.family g.value (sourceRGRawMaskedInput d.family d.mask E)
        (α ∘ σ) (x ∘ σ) i‖)) :
    (∀ t, ‖sourceRGRawColorContraction g (r+1) d (K t) d.external α x‖ ≤
      ‖vacuumPlanarCorrectionColorEnvelope g d E d.external α x‖) ∧
    Tendsto (fun t => sourceRGRawColorContraction g (r+1) d (K t) d.external α x) l
      (𝓝 (sourceRGRawColorContraction g (r+1) d V d.external α x)) := by
  let mask := sourceRGRawMaskedInput d.family d.mask
  have hlim' : ∀ i α x, Tendsto (fun t => mask (K t) i α x) l (𝓝 (mask V i α x)) := by
    intro i a z
    unfold mask sourceRGRawMaskedInput
    split_ifs
    · exact hlim _ _ _ _
    · exact tendsto_const_nhds
  have hK' : ∀ t i α x, ‖mask (K t) i α x‖ ≤ ‖mask E i α x‖ := by
    intro t i a z
    unfold mask sourceRGRawMaskedInput
    split_ifs
    · exact hK _ _ _ _ _
    · exact le_rfl
  have hV' : ∀ i α x, ‖mask V i α x‖ ≤ ‖mask E i α x‖ := by
    intro i a z
    unfold mask sourceRGRawMaskedInput
    split_ifs
    · exact hV _ _ _ _
    · exact le_rfl
  have h := correctionAlternatingContraction_windowLimit_of_childEnvelope d.family
    (fun i => (d.length i).symm ▸ d.even i) g.value (fun t => mask (K t))
    (mask V) (mask E) hlim' hK' hV' α x hE
  have hself (F : (Fin d.external → JetLeg) → (Fin d.external → Pt) → ℂ) :
      sourceRGRawSector F d.external α x = F α x := by
    unfold sourceRGRawSector
    rw [dite_eq_left (rfl : d.external = d.external)]
  have hEval (A : Fin (r+1) → Raw) : sourceRGRawColorContraction g (r+1) d A d.external α x =
      jetKernelOneStepAlternatingContraction d.family g.value (mask A) α x :=
    hself (jetKernelOneStepAlternatingContraction d.family g.value (mask A))
  have hnorm : ‖vacuumPlanarCorrectionColorEnvelope g d E d.external α x‖ =
      vacuumPlanarCorrectionDatumEnvelope d.family g.value (mask E) α x := by
    change ‖sourceRGRawSector (n := d.external) (fun u z =>
      (vacuumPlanarCorrectionDatumEnvelope d.family g.value (mask E) u z : ℂ)) d.external α x‖ = _
    rw [hself, Complex.norm_real, Real.norm_of_nonneg]
    exact tsum_nonneg (fun _ => norm_nonneg _)
  rw [hnorm]
  simpa only [hEval, vacuumPlanarCorrectionDatumEnvelope] using h

/-- For a complete correction root the common bound is placed on the
original degree and source word. Summing over the carry, unary and
branching roots uses the same regrouping as `orderedField`. -/
theorem vacuumPlanar_orderedField_limit_of_rootEnvelope
    {I : Type*} {l : Filter I} {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (K : I → SourceWord → Raw) (V : SourceWord → Raw)
    (e : SourceWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt)
    (B : OrderedFieldRoot → ℝ) (hB : Summable B)
    (hK : ∀ t i, ‖orderedFieldRoot g (K t) e i n α x‖ ≤ B i)
    (hV : ∀ i, ‖orderedFieldRoot g V e i n α x‖ ≤ B i)
    (hlim : ∀ i, Tendsto (fun t => orderedFieldRoot g (K t) e i n α x) l
      (𝓝 (orderedFieldRoot g V e i n α x))) :
    (∀ t, ‖orderedField g (K t) e n α x‖ ≤ ∑' i, B i) ∧
    Tendsto (fun t => orderedField g (K t) e n α x) l (𝓝 (orderedField g V e n α x)) := by
  have hSK (t : I) := hB.of_nonneg_of_le (fun i => norm_nonneg (orderedFieldRoot g (K t) e i n α x))
    (hK t)
  have hSV := hB.of_nonneg_of_le (fun i => norm_nonneg (orderedFieldRoot g V e i n α x)) hV
  have he (t : I) := orderedField_eq_tsum_roots_of_summable g (K t) e n α x (hSK t)
  constructor
  · intro t
    rw [he t]
    exact (norm_tsum_le_tsum_norm (hSK t)).trans ((hSK t).tsum_le_tsum (hK t) hB)
  · simp_rw [he, orderedField_eq_tsum_roots_of_summable g V e n α x hSV]
    exact tendsto_tsum_of_dominated_convergence hB hlim (Eventually.of_forall hK)

end TiltedIsing.Impl.RG.Packet3

