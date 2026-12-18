-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOutgoingColumnPairing
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOutgoingColumnMass
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceProjectionSum
import Mathlib.Tactic

/-! # Summing the outgoing marked columns on the adapted tests -/

public section

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The absolute mass of a family of counted outgoing terms controls
the signed normalized branch of every marked input in the family.
The count is joint in the marked identifier and output coordinate
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceOutgoingBranching_columns_mass
    {I : Type*} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (ζ : ℂ) (κ ρ s : ℝ) (V : SourceRGRawKernel) (Y : I → SourceRGRawKernel)
    (hMass : Summable (fun z : I × (Σ t : HmsosSampledSourceBranchIndex, HmsosSampledSourceOutgoingFiber t) =>
      ‖hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V (Y z.1) z.2‖)) :
    let A := SourceRGRawActiveOutgoingDatum
    let X := SourceRGRawSourceIndex
    let C (i : I) := sourceRGRawActiveOutgoingBranchKernel g ζ V (Y i)
    let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
    Summable (fun z : I × (X × A) =>
      ‖(w z.2.1 : ℂ) * C z.1 z.2.2 (2 * z.2.1.1 + 2) z.2.1.2.1 z.2.1.2.2‖) := by
  intro A X C w
  let J := HmsosSampledSourceBranchIndex
  let B := Σ t : J, HmsosSampledSourceOutgoingFiber t
  let packValid (z : X × SourceRGRawValidOutgoingDatum) : B := ⟨z.2.1.val, z.2.2, z.1⟩
  have hpack : Function.Injective packValid := by
    rintro ⟨i, ⟨t, q⟩⟩ ⟨i', ⟨t', q'⟩⟩ hEq
    have ht : t = t' := Subtype.ext (congrArg Sigma.fst hEq)
    subst t'
    have hq : (q, i) = (q', i') := (Sigma.mk.inj hEq).2.eq
    cases hq
    rfl
  let pack (z : X × A) : B := packValid (z.1, sourceRGRawActiveOutgoingDatum_counted z.2)
  have hinj : Function.Injective pack :=
    hpack.comp (Function.Injective.prodMap Function.injective_id
      sourceRGRawActiveOutgoingDatum_equiv.injective)
  refine (hMass.comp_injective (Function.Injective.prodMap Function.injective_id hinj)).congr ?_
  rintro ⟨l, i, a⟩
  have he (b : SourceRGRawValidOutgoingDatum) :
      hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V (Y l) (packValid (i, b)) =
        (w i : ℂ) * C l (sourceRGRawValidOutgoingDatum_canonical b)
          (2 * i.1 + 2) i.2.1 i.2.2 := by
    rcases b with ⟨t, q⟩
    have hc : (sourceRGRawValidOutgoingDatum_canonical ⟨t, q⟩).val =
      ⟨t.val.1, q.datum, t.val.2.1⟩ := rfl
    simp only [packValid, hmsosSampledSourceUncenteredBranchSeriesTerm, ite_eq_left t.property,
      hmsosSampledSourceUncenteredBranchTerm, C, sourceRGRawActiveOutgoingBranchKernel,
      hc, sourceRGRawNormalize, w]
    ring_nf
    rfl
  change ‖hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V (Y l) (pack (i, a))‖ = _
  change ‖hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V (Y l)
    (packValid (i, sourceRGRawActiveOutgoingDatum_counted a))‖ = _
  rw [he, sourceRGRawActiveOutgoingDatum_leftInverse a]

private theorem sourceRG_outgoing_sum_of_absoluteMass
    {I X A : Type*} (T : I → X → A → ℂ) (U : X → A → ℂ)
    (hMass : Summable (fun z : I × (X × A) => ‖T z.1 z.2.1 z.2.2‖))
    (hU : ∀ k a, U k a = ∑' i, T i k a) :
    (Summable (fun z : X × I => ‖∑' a, T z.2 z.1 a‖)) ∧
    (∀ k i, Summable (T i k)) ∧
    (∀ k, Summable (U k) ∧ (∑' a, U k a) = ∑' i, ∑' a, T i k a) := by
  let e : (X × I) × A ≃ I × (X × A) :=
    ((Equiv.prodComm X I).prodCongr (Equiv.refl A)).trans (Equiv.prodAssoc I X A)
  have hT : Summable (fun z : (X × I) × A => ‖T z.1.2 z.1.1 z.2‖) := hMass.comp_injective e.injective
  refine ⟨hT.prod.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_),
    fun k i => hT.of_norm.prod_factor (k, i), fun k => ?_⟩
  · exact norm_tsum_le_tsum_norm (hT.prod_factor z)
  · have hk : Summable (fun z : I × A => ‖T z.1 k z.2‖) :=
      hT.comp_injective (show Function.Injective (fun z : I × A => ((k, z.1), z.2)) from
        fun _ _ h => Prod.ext (congrArg (fun y : (X × I) × A => y.1.2) h)
          (congrArg (fun y : (X × I) × A => y.2) h))
    refine ⟨hk.of_norm.prod_symm.prod.congr (fun a => (hU k a).symm), ?_⟩
    calc
      _ = ∑' a, ∑' i, T i k a := tsum_congr (hU k)
      _ = ∑' z : A × I, T z.2 k z.1 := hk.of_norm.prod_symm.tsum_prod.symm
      _ = ∑' z : I × A, T z.1 k z.2 :=
        (Equiv.prodComm A I).tsum_eq (fun z : I × A => T z.1 k z.2)
      _ = _ := hk.of_norm.tsum_prod

/-- The signed marked columns can be summed before or after the
normalized branching operation. The equality holds at every weighted
coefficient, including the vanishing contact. The same joint mass
controls the sum of absolute weighted coefficients of the columns. -/
theorem hmsosSampledOneSourceOutgoingBranching_coordinate_sum_of_activeMass
    {I : Type*} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (ζ : ℂ) (κ ρ s : ℝ) (V U : SourceRGRawKernel) (Y : I → SourceRGRawKernel) :
    let A := SourceRGRawActiveOutgoingDatum
    let X := SourceRGRawSourceIndex
    let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
    let C (W : SourceRGRawKernel) (k : X) (a : A) :=
      (w k : ℂ) * sourceRGRawActiveOutgoingBranchKernel g ζ V W a (2 * k.1 + 2) k.2.1 k.2.2
    let B (W : SourceRGRawKernel) (k : X) :=
      (w k : ℂ) * sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V W)
        (2 * k.1 + 2) k.2.1 k.2.2
    Summable (fun z : I × (X × A) => ‖C (Y z.1) z.2.1 z.2.2‖) →
    (∀ k a, C U k a = ∑' i, C (Y i) k a) →
    Summable (fun z : X × I => ‖B (Y z.2) z.1‖) ∧
      ∀ k, B U k = ∑' i, B (Y i) k := by
  intro A X w C B hmass hcoeff
  obtain ⟨hm, hcol, hu⟩ := sourceRG_outgoing_sum_of_absoluteMass (fun i => C (Y i)) (C U) hmass hcoeff
  have hB (k : X) (i : I) : B (Y i) k = ∑' a, C (Y i) k a :=
    hmsosSampledOneSourceOutgoingBranching_coordinate_eq_of_activeMass
      g ζ κ ρ s V (Y i) k (hcol k i)
  refine ⟨hm.congr (fun z => congrArg norm (hB z.1 z.2).symm), fun k => ?_⟩
  calc
    _ = ∑' a, C U k a := hmsosSampledOneSourceOutgoingBranching_coordinate_eq_of_activeMass
      g ζ κ ρ s V U k (hu k).1
    _ = ∑' i, ∑' a, C (Y i) k a := (hu k).2
    _ = _ := tsum_congr (fun i => (hB k i).symm)

end TiltedIsing.Impl.RG
