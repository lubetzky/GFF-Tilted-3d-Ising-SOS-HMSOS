-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOutgoingReindex
import Mathlib.Tactic

/-! # Weighted mass of the exact outgoing marked summands -/

public section

namespace TiltedIsing.Impl.RG

/-- The signed active branching datum in the normalized successor
kernel, including its connected factorial (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] noncomputable def sourceRGRawActiveOutgoingBranchKernel
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V U : SourceRGRawKernel) (a : SourceRGRawActiveOutgoingDatum) : SourceRGRawKernel :=
  sourceRGRawNormalize ζ fun n α x =>
    ((a.val.1 + 2).factorial : ℂ)⁻¹ *
      sourceRGRawColorContraction g (a.val.1 + 2) a.val.2.1
        (Function.update (fun _ => V) a.val.2.2 U) n α x

set_option backward.isDefEq.respectTransparency false in
/-- Reindex the complete-degree mass back to the actual signed
branching data. The resulting mass is joint in the active canonical
datum and the weighted successor coefficient, so it applies to the
centered low-test exchange at every positive even output degree. -/
theorem hmsosSampledOneSourceActiveOutgoingMass_of_countedMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (κ ρ s : ℝ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (V U : SourceRGRawKernel)
    (h : Summable (fun z => ‖hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V U z‖)) :
    let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
    let C := sourceRGRawActiveOutgoingBranchKernel g ζ V U
    Summable (fun z : SourceRGRawSourceIndex × SourceRGRawActiveOutgoingDatum =>
      w z.1 * ‖C z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖) := by
  intro w C
  let I := SourceRGRawSourceIndex
  let A := SourceRGRawActiveOutgoingDatum
  let Q := SourceRGRawValidOutgoingDatum
  let B := Σ t : HmsosSampledSourceBranchIndex, HmsosSampledSourceOutgoingFiber t
  let e : I × A ≃ I × Q := Equiv.prodCongr (Equiv.refl I) sourceRGRawActiveOutgoingDatum_equiv
  let pack (z : I × Q) : B := ⟨z.2.1.val, z.2.2, z.1⟩
  have hpack : Function.Injective pack := by
    rintro ⟨i, ⟨t, q⟩⟩ ⟨i', ⟨t', q'⟩⟩ hEq
    have ht : t = t' := Subtype.ext (congrArg Sigma.fst hEq)
    subst t'
    have hq : (q, i) = (q', i') := (Sigma.mk.inj hEq).2.eq
    cases hq
    rfl
  have hw (i : I) : 0 ≤ w i := by
    unfold w sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
      sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity
  have hQ : Summable (fun z : I × Q =>
      w z.1 * ‖C (sourceRGRawValidOutgoingDatum_canonical z.2)
        (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖) := by
    refine (h.comp_injective hpack).congr ?_
    rintro ⟨i, ⟨t, q⟩⟩
    have hv := t.property
    have hc : (sourceRGRawValidOutgoingDatum_canonical ⟨t, q⟩).val =
        ⟨t.val.1, q.datum, t.val.2.1⟩ := rfl
    have he : hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V U (pack (i, ⟨t, q⟩)) =
        (w i : ℂ) * C (sourceRGRawValidOutgoingDatum_canonical ⟨t, q⟩)
          (2 * i.1 + 2) i.2.1 i.2.2 := by
      simp only [pack, hmsosSampledSourceUncenteredBranchSeriesTerm, ite_eq_left hv,
        hmsosSampledSourceUncenteredBranchTerm, sourceRGRawActiveOutgoingBranchKernel, C,
        hc, sourceRGRawNormalize, w]
      ring_nf
      rfl
    change ‖hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V U (pack (i, ⟨t, q⟩))‖ = _
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i)]
  refine (hQ.comp_injective e.injective).congr ?_
  rintro ⟨i, a⟩
  change w i * ‖C (sourceRGRawValidOutgoingDatum_canonical (sourceRGRawActiveOutgoingDatum_counted a))
    (2 * i.1 + 2) i.2.1 i.2.2‖ = _
  rw [sourceRGRawActiveOutgoingDatum_leftInverse a]

end TiltedIsing.Impl.RG
