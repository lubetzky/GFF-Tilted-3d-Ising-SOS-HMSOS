-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceContact
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceExactRows
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLocalizedReadout
import TiltedIsing.Impl.RG.JetKernelLowEquivalence
import Mathlib.Tactic

/-! # Full low-field pairing after the marked contact is restored -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

private theorem markedContact_sum
    {n : ℕ} (v : Fin n → ℤ × ℤ) (f g : (Fin n → ℤ × ℤ) → ℂ)
    (hg : Summable g) :
    let c := (∑' x, f x) - ∑' x, g x
    let h (x : Fin n → ℤ × ℤ) := g (x - v) + if x = v then c else 0
    Summable h ∧ (∑' x, h x) = ∑' x, f x := by
  classical
  intro c h
  let e := Equiv.subRight v
  let q (x : Fin n → ℤ × ℤ) := if x = v then c else 0
  have hq : Summable q :=
    summable_of_ne_finset_zero (s := {v}) (fun x hx => ite_eq_right (by simpa using hx))
  refine ⟨(e.summable_iff.mpr hg).add hq, ?_⟩
  change (∑' x, ((g ∘ e) x + q x)) = _
  rw [(e.summable_iff.mpr hg).tsum_add hq]
  change (∑' x, g (e x)) + (∑' x, q x) = _
  rw [e.tsum_eq g, show (∑' x, q x) = c from tsum_ite_eq _ _]
  dsimp only [c]
  ring

/-- With the physical row sums restored at the mark, equality on outgoing
subtracted tests gives equality on full products of low fields. This is
the pairing needed when a running representative is installed in a
contracted slot of the next shell (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawFullLowTest_pairing_of_markedContact
    {R : ℝ} (u : ℤ × ℤ) (U W : SourceRGRawKernel) (k : ℕ)
    (φ : JetLowFamily R (2 * k + 2))
    (hU : ∀ α, Summable (U (2 * k + 2) α))
    (hW : ∀ α, Summable (W (2 * k + 2) α)) :
    let V := sourceRGRawRestoreMarkedRepresentative u U W
    let ψc := sourceRGRawOutgoingLowTest (sourceRGMarkedLowFamily φ u)
    let Uc (α : Fin (2 * k + 2) → JetLeg) (x : Fin (2 * k + 2) → ℤ × ℤ) :=
      U (2 * k + 2) α (fun i => x i + u)
    (∀ α, Summable (fun x => Uc α x * ψc α x) ∧
      Summable (fun x => W (2 * k + 2) α x * ψc α x)) →
    (∑ α, ∑' x, Uc α x * ψc α x) = (∑ α, ∑' x, W (2 * k + 2) α x * ψc α x) →
    let P (α : Fin (2 * k + 2) → JetLeg) (x : Fin (2 * k + 2) → ℤ × ℤ) :=
      ∏ i, φ.jetValue i (α i) (x i)
    (∀ α, Summable (fun x => U (2 * k + 2) α x * P α x) ∧
      Summable (fun x => V (2 * k + 2) α x * P α x)) ∧
    (∑ α, ∑' x, U (2 * k + 2) α x * P α x) =
      ∑ α, ∑' x, V (2 * k + 2) α x * P α x := by
  classical
  intro V ψc Uc hrows heq P
  obtain ⟨hsub, hsubeq⟩ := sourceRGRawOutgoingLowTest_pairing_of_markedContact u U W k φ hU hW hrows heq
  let X := Fin (2 * k + 2) → ℤ × ℤ
  let v : X := fun _ => u
  let c (α : Fin (2 * k + 2) → JetLeg) :=
    if k + jetWordOrder α = 0 then P α 0 else 0
  have hV (α : Fin (2 * k + 2) → JetLeg) : Summable (V (2 * k + 2) α) ∧
      (k + jetWordOrder α = 0 → (∑' x, V (2 * k + 2) α x) = ∑' x, U (2 * k + 2) α x) := by
    by_cases h : k + jetWordOrder α = 0
    · have hn : 2 * k + 2 = 2 := by omega
      have hα : jetWordOrder α = 0 := by omega
      have hval (x : X) : V (2 * k + 2) α x = W (2 * k + 2) α (x - v) +
          if x = v then (∑' y, U (2 * k + 2) α y) - ∑' y, W (2 * k + 2) α y else 0 := by
        simp only [V, sourceRGRawRestoreMarkedRepresentative, hn, hα, true_and, v]
        rfl
      rw [show V (2 * k + 2) α = _ from funext hval]
      obtain ⟨hs, he⟩ := markedContact_sum v (U (2 * k + 2) α) (W (2 * k + 2) α) (hW α)
      exact ⟨hs, fun _ => he⟩
    · have hn : ¬ (2 * k + 2 = 2 ∧ jetWordOrder α = 0) := by omega
      let e := Equiv.subRight v
      have hval (x : X) : V (2 * k + 2) α x = W (2 * k + 2) α (e x) := by
        have hc : ¬ (2 * k + 2 = 2 ∧ jetWordOrder α = 0 ∧ x = (fun _ => u)) :=
          fun h => hn ⟨h.1, h.2.1⟩
        simp only [V, sourceRGRawRestoreMarkedRepresentative, ite_eq_right hc, add_zero]
        rfl
      exact ⟨(e.summable_iff.mpr (hW α)).congr (fun x => (hval x).symm), fun hh => (h hh).elim⟩
  have hplus (K : SourceRGRawKernel) (α : Fin (2 * k + 2) → JetLeg) (x : X) :
      K (2 * k + 2) α x * sourceRGRawOutgoingLowTest φ α x + K (2 * k + 2) α x * c α =
        K (2 * k + 2) α x * P α x := by
    simp only [sourceRGRawOutgoingLowTest]
    change K (2 * k + 2) α x * (P α x - c α) + _ = _
    ring
  have hrowsU α := (hsub α).1.add ((hU α).mul_right (c α))
  have hrowsV α := (hsub α).2.add (((hV α).1).mul_right (c α))
  refine ⟨fun α => ⟨(hrowsU α).congr (hplus U α), (hrowsV α).congr (hplus V α)⟩, ?_⟩
  have hconstant (α : Fin (2 * k + 2) → JetLeg) :
      (∑' x, U (2 * k + 2) α x * c α) = (∑' x, V (2 * k + 2) α x * c α) := by
    rw [tsum_mul_right, tsum_mul_right]
    by_cases h : k + jetWordOrder α = 0
    · rw [(hV α).2 h]
    · rw [show c α = 0 from ite_eq_right h, mul_zero, mul_zero]
  have hdecompose (K : SourceRGRawKernel) (α : Fin (2 * k + 2) → JetLeg)
      (hs : Summable (fun x => K (2 * k + 2) α x * sourceRGRawOutgoingLowTest φ α x))
      (hK : Summable (K (2 * k + 2) α)) :
      (∑' x, K (2 * k + 2) α x * P α x) =
        (∑' x, K (2 * k + 2) α x * sourceRGRawOutgoingLowTest φ α x) +
          (∑' x, K (2 * k + 2) α x * c α) :=
    (tsum_congr fun x => (hplus K α x).symm).trans (hs.tsum_add (hK.mul_right (c α)))
  rw [Finset.sum_congr rfl (fun α _ => hdecompose U α (hsub α).1 (hU α)),
    Finset.sum_congr rfl (fun α _ => hdecompose V α (hsub α).2 (hV α).1),
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hsubeq, Finset.sum_congr rfl (fun α _ => hconstant α)]

/-- The weighted representative and its physical contact have the same
full adapted tests as the raw source derivative at every positive even
degree. The shift is fixed before the test and its degree
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawRestoreMarkedRepresentative_fullLowPairing_of_centeredPairing
    (D : AdaptedInfraredCutoffData) (j : ℕ) (origin : ℤ × ℤ)
    (U W : SourceRGRawKernel) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (v : SourceRGRawSourceSpace)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell j) i : ℂ) *
      W (2 * i.1 + 2) i.2.1 i.2.2)
    (hU : ∀ k α, Summable (U (2 * k + 2) α)) :
    let Uc : SourceRGRawKernel := fun n α x => U n α (fun i => x i + origin)
    (∀ k {R : ℝ} (φ : JetLowFamily R (2 * k + 2)), R ≤ Real.pi →
      (∀ i b, ∀ᵐ q ∂(φ i b).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
      let ψ := sourceRGRawOutgoingLowTest φ
      (∀ α, Summable (fun x => Uc (2 * k + 2) α x * ψ α x) ∧
        Summable (fun x => W (2 * k + 2) α x * ψ α x)) ∧
      (∑ α, ∑' x, Uc (2 * k + 2) α x * ψ α x) =
        ∑ α, ∑' x, W (2 * k + 2) α x * ψ α x) →
    let V := sourceRGRawRestoreMarkedRepresentative origin U W
    ∀ n, 2 ≤ n → Even n → ∀ {R : ℝ} (φ : JetLowFamily R n), R ≤ Real.pi →
      (∀ i b, ∀ᵐ q ∂(φ i b).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
      (∑ α, ∑' x, U n α x * ∏ l, φ.jetValue l (α l) (x l)) =
        ∑ α, ∑' x, V n α x * ∏ l, φ.jetValue l (α l) (x l) := by
  intro Uc hpair V n hn hEven
  obtain ⟨l, hl⟩ := hEven
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 2 := ⟨l - 1, by omega⟩
  clear hl
  subst n
  intro R φ hR hφ
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hW (α : Fin (2 * k + 2) → JetLeg) : Summable (W (2 * k + 2) α) :=
    (sourceRGRawRow_norm_summable_of_weightedCoordinates hκ hρ hs W v hv k α).of_norm
  have h := hpair k (sourceRGMarkedLowFamily φ origin) hR hφ
  exact (sourceRGRawFullLowTest_pairing_of_markedContact origin U W k φ (hU k) hW h.1 h.2).2

/-- Full adapted low-pairing equality determines the actual local
bilinear readout. The zero-frequency probe can be used in the same
spectral ball as the contracted shell (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawBilinearReadout_eq_of_fullLowPairing
    (U V : SourceRGRawKernel) {R : ℝ} (hR : 0 ≤ R) {S : Set ℂ} (h₀ : 0 ∈ S)
    (h : ∀ φ : JetLowFamily R 2,
      (∀ i b, ∀ᵐ q ∂(φ i b).spectralMeasure, q ∈ S) →
      (∑ α, ∑' x, U 2 α x * ∏ l, φ.jetValue l (α l) (x l)) =
        ∑ α, ∑' x, V 2 α x * ∏ l, φ.jetValue l (α l) (x l)) :
    sourceRGRawBilinearReadout U = sourceRGRawBilinearReadout V := by
  classical
  funext w w'
  let b : Fin 2 → Fin 4 := ![jetBlackLabel w, jetWhiteLabel w']
  let α₀ : Fin 2 → JetLeg := ![(jetBlackLabel w, JetMultiIndex.zero),
    (jetWhiteLabel w', JetMultiIndex.zero)]
  let φ : JetLowFamily R 2 := fun i a => (sourceRGZeroMomentumTest b i a).weaken hR
  have hφ (i : Fin 2) (a : Fin 4) : ∀ᵐ q ∂(φ i a).spectralMeasure, q ∈ S := by
    change ∀ᵐ q ∂(sourceRGZeroMomentumTest b i a).spectralMeasure, q ∈ S
    filter_upwards [(sourceRGZeroMomentumTest b i a).support] with q hq
    exact (norm_le_zero_iff.mp hq).symm ▸ h₀
  have hjet (i : Fin 2) (a : JetLeg) (x : ℤ × ℤ) :
      φ.jetValue i a x = (sourceRGZeroMomentumTest b).jetValue i a x :=
    (sourceRGZeroMomentumTest b i a.1).weaken_jet_value hR a.2 _
  have he : (fun i => (b i, JetMultiIndex.zero)) = α₀ := by
    funext i
    fin_cases i <;> rfl
  have hsum (K : SourceRGRawKernel) :
      (∑ α : Fin 2 → JetLeg, ∑' x, K 2 α x * ∏ l, φ.jetValue l (α l) (x l)) =
        ∑' x, K 2 α₀ x := by
    simp_rw [hjet, sourceRGZeroMomentumTest_prod, he]
    rw [Finset.sum_eq_single α₀]
    · simp
    · intro α _ hne
      simp [hne]
    · simp
  have h' := h φ hφ
  rw [hsum U, hsum V] at h'
  exact h'

end TiltedIsing.Impl.RG
