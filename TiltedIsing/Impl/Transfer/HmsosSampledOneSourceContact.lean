-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceBare
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingPairing
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceExactRows
import TiltedIsing.Impl.RG.JetKernelLowTranslation
import Mathlib.Tactic

/-! # Marked-site contact in the physical one-source pairing -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- Translate the low fields by the marked site. Their spectral measures
are unchanged, including those in the adapted low-region test. -/
@[expose] noncomputable def sourceRGMarkedLowFamily {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R n) (u : ℤ × ℤ) : JetLowFamily R n :=
  fun i b => (φ i b).translate (jetShellSite u)

private theorem sourceRGMarkedLowFamily_jet {R : ℝ} {a : Fin 4}
    (φ : JetLowFunction R a) (u : ℂ) (l : List ℂ) :
    (φ.translate u).iteratedDirectional l = (φ.iteratedDirectional l).translate u := by
  induction l generalizing φ with
  | nil => rfl
  | cons d l ih =>
    simp only [JetLowFunction.iteratedDirectional]
    rw [JetLowFunction.translate_directional, ih]

/-- The translated jet values agree at the corresponding absolute
physical sites for every field and derivative label. -/
theorem sourceRGMarkedLowFamily_jetValue {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R n) (u : ℤ × ℤ) (i : Fin n) (a : JetLeg) (x : ℤ × ℤ) :
    (sourceRGMarkedLowFamily φ u).jetValue i a x = φ.jetValue i a (x + u) := by
  unfold sourceRGMarkedLowFamily JetLowFamily.jetValue JetLowFunction.jet
  rw [sourceRGMarkedLowFamily_jet, JetLowFunction.translate_value]
  congr 1
  apply Complex.ext <;> simp [jetShellSite, add_comm]

/-- The contact term adjusts the zero-momentum coefficient of the
centered representative before transporting it back to the physical
sites. The adjustment is supported at the marked site and only in the
zero-jet bilinear sector (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
@[expose] noncomputable def sourceRGRawRestoreMarkedRepresentative
    (u : ℤ × ℤ) (U W : SourceRGRawKernel) : SourceRGRawKernel :=
  fun n α x => W n α (fun i => x i - u) +
    if n = 2 ∧ jetWordOrder α = 0 ∧ x = fun _ => u then
      (∑' y, U n α y) - ∑' y, W n α y else 0

/-- Adjusting the contact costs zero in the centered remainder space.
This is an equality of coordinates before taking an absolute norm. -/
theorem sourceRGRawRestoreMarkedRepresentative_weightedCoordinate
    (u : ℤ × ℤ) (U W : SourceRGRawKernel) (κ ρ s : ℝ) (i : SourceRGRawSourceIndex) :
    let c := (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ)
    c * sourceRGRawRestoreMarkedRepresentative u U W (2 * i.1 + 2) i.2.1
      (fun l => i.2.2 l + u) = c * W (2 * i.1 + 2) i.2.1 i.2.2 := by
  intro c
  have hx : (fun l => i.2.2 l + u - u) = i.2.2 :=
    funext fun _ => add_sub_cancel_right _ _
  simp only [sourceRGRawRestoreMarkedRepresentative, hx]
  split_ifs with h
  · obtain ⟨hk, ha, hx₀⟩ := h
    have h₀ : i.1 = 0 := by omega
    have hy : i.2.2 = 0 := by
      funext l
      have hl := congrFun hx₀ l
      change i.2.2 l = 0
      exact add_right_cancel (hl.trans (zero_add u).symm)
    have hc : c = 0 := by
      simp [c, sourceRGRawAnchoredRemainderWeight, sourceRGRawRemainderWeight, h₀, ha, hy,
        rgIntegerDisplacement]
    simp [hc]
  · simp

private theorem sourceRGMarked_contact_row
    {n : ℕ} (U W ψ : (Fin n → ℤ × ℤ) → ℂ) (v : Fin n → ℤ × ℤ)
    (hU : Summable U) (hW : Summable W)
    (hUc : Summable (fun x => U (x + v) * (ψ (x + v) - ψ v)))
    (hWc : Summable (fun x => W x * (ψ (x + v) - ψ v))) :
    let c := (∑' x, U x) - ∑' x, W x
    let T x := W (x - v) + if x = v then c else 0
    (Summable (fun x => U x * (ψ x - ψ 0)) ∧ Summable (fun x => T x * (ψ x - ψ 0))) ∧
      (∑' x, U x * (ψ x - ψ 0)) - (∑' x, T x * (ψ x - ψ 0)) =
        (∑' x, U (x + v) * (ψ (x + v) - ψ v)) -
          (∑' x, W x * (ψ (x + v) - ψ v)) := by
  classical
  intro c T
  let e := Equiv.addRight v
  have hv (x : Fin n → ℤ × ℤ) : x + v = v ↔ x = 0 := by
    exact ⟨fun hx => add_right_cancel (hx.trans (zero_add v).symm), fun hx => hx ▸ zero_add v⟩
  have hTc (x : Fin n → ℤ × ℤ) :
      T (x + v) * (ψ (x + v) - ψ v) = W x * (ψ (x + v) - ψ v) := by
    by_cases hx : x + v = v
    · simp [T, hx]
    · simp [T, hx]
  have hshift : Summable (fun x => T (x + v)) := by
    have hc : Summable (fun x : Fin n → ℤ × ℤ => if x = 0 then c else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun _ h => ite_eq_right (by simpa using h)
    refine (hW.add hc).congr ?_
    intro x
    simp only [T, add_sub_cancel_right, hv]
  have htotal : (∑' x, T x) = ∑' x, U x := by
    rw [← e.tsum_eq T]
    change (∑' x, T (x + v)) = _
    have he (x : Fin n → ℤ × ℤ) : T (x + v) = W x + if x = 0 then c else 0 := by
      simp only [T, add_sub_cancel_right, hv]
    simp_rw [he]
    have hc : Summable (fun x : Fin n → ℤ × ℤ => if x = 0 then c else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun _ h => ite_eq_right (by simpa using h)
    rw [hW.tsum_add hc, tsum_ite_eq]
    dsimp only [c]
    ring
  have hSum (K : (Fin n → ℤ × ℤ) → ℂ) (hK : Summable (fun x => K (x + v)))
      (hKc : Summable (fun x => K (x + v) * (ψ (x + v) - ψ v))) :
      Summable (fun x => K x * (ψ x - ψ 0)) := by
    apply e.summable_iff.mp
    refine (hKc.add (hK.mul_right (ψ v - ψ 0))).congr fun x => ?_
    change _ = K (x + v) * (ψ (x + v) - ψ 0)
    ring
  have hU' := e.summable_iff.mpr hU
  have hT' := hWc.congr fun x => (hTc x).symm
  refine ⟨⟨hSum U hU' hUc, hSum T hshift hT'⟩, ?_⟩
  rw [sourceRGRawLocalizedPairing_recenter U ψ v hU' hUc,
    sourceRGRawLocalizedPairing_recenter T ψ v hshift hT', htotal, tsum_congr hTc]
  ring

/-- A centered low-test equality transports to the original physical
positions once the zero-momentum contact is restored. The hypothesis
is at the translated low fields and the conclusion uses the original
test and the physical subtraction point. The contact adjustment uses
the full zero-jet coefficient row (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawOutgoingLowTest_pairing_of_markedContact
    {R : ℝ} (u : ℤ × ℤ) (U W : SourceRGRawKernel) (k : ℕ)
    (φ : JetLowFamily R (2 * k + 2))
    (hU : ∀ α, Summable (U (2 * k + 2) α))
    (hW : ∀ α, Summable (W (2 * k + 2) α)) :
    let V := sourceRGRawRestoreMarkedRepresentative u U W
    let ψ := sourceRGRawOutgoingLowTest φ
    let ψc := sourceRGRawOutgoingLowTest (sourceRGMarkedLowFamily φ u)
    let Uc (α : Fin (2 * k + 2) → JetLeg) (x : Fin (2 * k + 2) → ℤ × ℤ) :=
      U (2 * k + 2) α (fun i => x i + u)
    (∀ α, Summable (fun x => Uc α x * ψc α x) ∧
      Summable (fun x => W (2 * k + 2) α x * ψc α x)) →
    (∑ α, ∑' x, Uc α x * ψc α x) = (∑ α, ∑' x, W (2 * k + 2) α x * ψc α x) →
    (∀ α, Summable (fun x => U (2 * k + 2) α x * ψ α x) ∧
      Summable (fun x => V (2 * k + 2) α x * ψ α x)) ∧
    (∑ α, ∑' x, U (2 * k + 2) α x * ψ α x) = (∑ α, ∑' x, V (2 * k + 2) α x * ψ α x) := by
  classical
  intro V ψ ψc Uc hcenter heq
  let X := Fin (2 * k + 2) → ℤ × ℤ
  let v : X := fun _ => u
  let e := Equiv.addRight v
  have hrow (α : Fin (2 * k + 2) → JetLeg) :
      (Summable (fun x => U (2 * k + 2) α x * ψ α x) ∧
       Summable (fun x => V (2 * k + 2) α x * ψ α x)) ∧
      ((∑' x, U (2 * k + 2) α x * ψ α x) - ∑' x, V (2 * k + 2) α x * ψ α x) =
      ((∑' x, Uc α x * ψc α x) - ∑' x, W (2 * k + 2) α x * ψc α x) := by
    let P (x : X) := ∏ i, φ.jetValue i (α i) (x i)
    have hprod (x : X) : (∏ i, (sourceRGMarkedLowFamily φ u).jetValue i (α i) (x i)) =
        P (x + v) := by
      apply Finset.prod_congr rfl
      intro i _
      exact sourceRGMarkedLowFamily_jetValue φ u i (α i) (x i)
    have hUc (x : X) : Uc α x = U (2 * k + 2) α (x + v) := rfl
    by_cases h : k + jetWordOrder α = 0
    · have hdeg : 2 * k + 2 = 2 := by omega
      have hjet : jetWordOrder α = 0 := by omega
      have hψ : ψ α = fun x => P x - P 0 := by
        funext x
        simp only [ψ, sourceRGRawOutgoingLowTest, P, h, ite_true, Pi.zero_apply]
        rfl
      have hψc : ψc α = fun x => P (x + v) - P v := by
        funext x
        simp only [ψc, sourceRGRawOutgoingLowTest, h, ite_true]
        change ((∏ i, (sourceRGMarkedLowFamily φ u).jetValue i (α i) (x i)) -
          (∏ i, (sourceRGMarkedLowFamily φ u).jetValue i (α i) ((0 : X) i))) = _
        rw [hprod x, hprod 0, zero_add]
      have hV (x : X) : V (2 * k + 2) α x = W (2 * k + 2) α (x - v) +
          if x = v then (∑' y, U (2 * k + 2) α y) - ∑' y, W (2 * k + 2) α y else 0 := by
        simp only [V, sourceRGRawRestoreMarkedRepresentative, hdeg, hjet, true_and, v]
        rfl
      have hU' : Summable (fun x : X => U (2 * k + 2) α (x + v) * (P (x + v) - P v)) := by
        simpa only [hψc, hUc] using (hcenter α).1
      have hW' : Summable (fun x : X => W (2 * k + 2) α x * (P (x + v) - P v)) := by
        simpa only [hψc] using (hcenter α).2
      simpa only [hV, hψ, hψc, hUc] using
        sourceRGMarked_contact_row (U (2 * k + 2) α) (W (2 * k + 2) α) P v
          (hU α) (hW α) hU' hW'
    · have hcontact : ¬ (2 * k + 2 = 2 ∧ jetWordOrder α = 0) := by omega
      have hψ (x : X) : ψ α x = P x := by
        simp only [ψ, sourceRGRawOutgoingLowTest, P, h, ite_false, sub_zero]
      have hψc (x : X) : ψc α x = P (x + v) := by
        simp only [ψc, sourceRGRawOutgoingLowTest, h, ite_false, sub_zero, hprod]
      have hU' (x : X) : U (2 * k + 2) α (e x) * ψ α (e x) = Uc α x * ψc α x := by
        rw [hψ, hψc]
        rfl
      have hV' (x : X) : V (2 * k + 2) α (e x) * ψ α (e x) = W (2 * k + 2) α x * ψc α x := by
        rw [hψ, hψc]
        have hex (i : Fin (2 * k + 2)) : e x i - u = x i := add_sub_cancel_right _ _
        have hcond : ¬ (2 * k + 2 = 2 ∧ jetWordOrder α = 0 ∧ e x = fun _ => u) :=
          fun ht => hcontact ⟨ht.1, ht.2.1⟩
        simp only [V, sourceRGRawRestoreMarkedRepresentative, hcond, ite_false, add_zero]
        simp only [hex]
        rfl
      refine ⟨⟨e.summable_iff.mp ((hcenter α).1.congr fun x => (hU' x).symm),
        e.summable_iff.mp ((hcenter α).2.congr fun x => (hV' x).symm)⟩, ?_⟩
      rw [← e.tsum_eq (fun x => U (2 * k + 2) α x * ψ α x),
        ← e.tsum_eq (fun x => V (2 * k + 2) α x * ψ α x)]
      exact congrArg₂ (· - ·) (tsum_congr hU') (tsum_congr hV')
  refine ⟨fun α => (hrow α).1, sub_eq_zero.mp ?_⟩
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun α _ => (hrow α).2),
    Finset.sum_sub_distrib, heq, sub_self]

/-- The physical pairing field is recovered from the centered
representative on every adapted test. The coordinate identity uses
the same physical representative evaluated at positions relative to
the marked site (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawMarkedRepresentative_of_centeredPairing
    (D : AdaptedInfraredCutoffData) (j : ℕ) (u : ℤ × ℤ)
    (U W : SourceRGRawKernel) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (v : SourceRGRawSourceSpace)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell j) i : ℂ) *
      W (2 * i.1 + 2) i.2.1 i.2.2)
    (hU : ∀ k α, Summable (U (2 * k + 2) α)) :
    let Uc : SourceRGRawKernel := fun n α x => U n α (fun i => x i + u)
    (∀ k {R : ℝ} (φ : JetLowFamily R (2 * k + 2)), R ≤ Real.pi →
      (∀ i b, ∀ᵐ q ∂(φ i b).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
      let ψ := sourceRGRawOutgoingLowTest φ
      (∀ α, Summable (fun x => Uc (2 * k + 2) α x * ψ α x) ∧
        Summable (fun x => W (2 * k + 2) α x * ψ α x)) ∧
      (∑ α, ∑' x, Uc (2 * k + 2) α x * ψ α x) =
        ∑ α, ∑' x, W (2 * k + 2) α x * ψ α x) →
    ∃ V : SourceRGRawKernel,
      (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell j) i : ℂ) *
        V (2 * i.1 + 2) i.2.1 (fun l => i.2.2 l + u)) ∧
      ∀ k {R : ℝ} (φ : JetLowFamily R (2 * k + 2)), R ≤ Real.pi →
        (∀ i b, ∀ᵐ q ∂(φ i b).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
        let ψ := sourceRGRawOutgoingLowTest φ
        (∀ α, Summable (fun x => U (2 * k + 2) α x * ψ α x) ∧
          Summable (fun x => V (2 * k + 2) α x * ψ α x)) ∧
        (∑ α, ∑' x, U (2 * k + 2) α x * ψ α x) =
          ∑ α, ∑' x, V (2 * k + 2) α x * ψ α x := by
  intro Uc hcenter
  refine ⟨sourceRGRawRestoreMarkedRepresentative u U W, fun i => ?_, ?_⟩
  · rw [sourceRGRawRestoreMarkedRepresentative_weightedCoordinate]
    exact hv i
  · intro k R φ hR hs
    have h := hcenter k (sourceRGMarkedLowFamily φ u) hR hs
    have hscale : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
    exact sourceRGRawOutgoingLowTest_pairing_of_markedContact u U W k φ (hU k)
      (fun α => (sourceRGRawRow_norm_summable_of_weightedCoordinates hκ hρ hscale W v hv k α).of_norm)
      h.1 h.2

/-- The zero-jet contact at a nonzero marked site has positive weight
if its absolute positions are used in the origin-zero chart. The
recentered contact instead has zero weight. This records the required
translation in the weighted-coordinate field (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawRemainderWeight_absoluteContact_pos
    {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (α : Fin 2 → JetLeg) (hα : jetWordOrder α = 0)
    (u : ℤ × ℤ) (hu : u ≠ 0) :
    0 < sourceRGRawAnchoredRemainderWeight 0 κ ρ s
      (⟨0, α, fun _ => u⟩ : SourceRGRawSourceIndex) := by
  have hu' : rgIntegerDisplacement u ≠ 0 := by
    intro h
    apply hu
    have h₁ : (u.1 : ℝ) = 0 := congrArg Prod.fst h
    have h₂ : (u.2 : ℝ) = 0 := congrArg Prod.snd h
    exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  have hn : 0 < ‖rgIntegerDisplacement u‖ := norm_pos_iff.mpr hu'
  simp only [sourceRGRawAnchoredRemainderWeight, sourceRGRawRemainderWeight,
    sourceRGRawSourceWeight, hα, zero_add, ite_true, jetPositionWeight, Fin.sum_univ_two]
  positivity

end TiltedIsing.Impl.RG
