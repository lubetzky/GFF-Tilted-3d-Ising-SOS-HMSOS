-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairSelection
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairQuartic
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChartOrdering
import Mathlib.Tactic

/-! # Signed comparison of the inherited shell-one mixed contour -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem mixedContour_innerWeight_permute (z : ℝ) {m d : ℕ}
    (x : Fin (2 * (m + 1)) → Position)
    (S : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 1 => m))
    (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
    printedPreparedContourMixedInnerWeight z x (σ.toEmbedding.trans S) =
      (Equiv.Perm.sign σ : ℂ) * printedPreparedContourMixedInnerWeight z x S := by
  let A : PlaneWickDatum 1 d := ⟨fun _ => m, S, fun _ => (0, 0)⟩
  let B := planeWickDatumPermuteOutput A σ
  let W (l : List (PlaneSlot (fun _ : Fin 1 => m))) :=
    planePfaffian (fun i j => printedPreparedContourLine 1 z (x i.2) (x j.2)) l.length l
  change (if (planeInternalSlots B).isEmpty then 0 else planeExternalSign B * W (planeInternalSlots B)) =
    (Equiv.Perm.sign σ : ℂ) *
      (if (planeInternalSlots A).isEmpty then 0 else planeExternalSign A * W (planeInternalSlots A))
  rw [planeInternalSlots_permute_output A σ, planeExternalSign_permute_output A σ]
  split_ifs <;> simp only [mul_zero, mul_assoc]

private theorem mixedContour_sum_det_eq_factorial {m d : ℕ} (z : ℝ)
    (x : Fin (2 * (m + 1)) → Position) (q : Probe 2 (2 * (d + 1))) (t : Position) :
    let N := 2 * (d + 1)
    let I := Fin N ↪ PlaneSlot (fun _ : Fin 1 => m)
    let A (S : I) := printedPreparedContourMixedInnerWeight z x S
    let G (S : I) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i k =>
      let y := x (S i).2 + t
      chartConstantSiteVector y (q.color k) *
        packetAt (q.packet k) (y - chartCellSite (q.color k) 0)
    (∑ S : I, A S * (G S).det) =
      (N.factorial : ℂ) * ∑ S : I, A S * printedPreparedMixedPacket q (fun i => x (S i).2 + t) := by
  classical
  intro N I A G
  simp_rw [Matrix.det_apply', Finset.mul_sum]
  rw [Finset.sum_comm]
  have hp (σ : Equiv.Perm (Fin N)) :
      (∑ S : I, A S * ((Equiv.Perm.sign σ : ℂ) * ∏ i, G S (σ i) i)) =
        ∑ S : I, A S * printedPreparedMixedPacket q (fun i => x (S i).2 + t) := by
    let E : I ≃ I := σ.symm.embeddingCongr (Equiv.refl _)
    apply Fintype.sum_equiv E
    intro S
    have he : E S = σ.toEmbedding.trans S := rfl
    rw [he]
    let Q := printedPreparedMixedPacket q (fun i => x (S (σ i)).2 + t)
    change A S * ((Equiv.Perm.sign σ : ℂ) * Q) = A (σ.toEmbedding.trans S) * Q
    rw [show A (σ.toEmbedding.trans S) = (Equiv.Perm.sign σ : ℂ) * A S from
      mixedContour_innerWeight_permute z x S σ]
    ring
  simp_rw [hp]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum]

/-- The ordered printed mixed contour on the common anchor. The outgoing
factorial in the printed expression pays for the final retained
permutations, while the top retained factorial remains explicit. -/
theorem preparedInheritedContour_mixedTwoPair_hasSum_ordered (D : InfraredShellData)
    (a z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (e : BareEndpoint) (d : ℕ)
    (q : Probe 2 (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let I := Fin (2 * (d + 2)) ↪ PlaneSlot (fun _ : Fin 1 => e.degree)
    let J := Fin N ↪ PlaneSlot (fun _ : Fin 1 => d + 1)
    let X (R : I) (i : Fin (2 * (d + 2))) := e.sites (R i).2
    let P := contractFastChildren 0 0 (fun _ : Fin 1 => e.words a 0)
    let M := contractFastChildren 1 z
      (fun _ : Fin 1 => (P.filter (fun N => N.1 == d + 1)).flatMap (prepareWord z))
    HasSum (fun t : Position =>
      (rescaleEven z (d + 1) * e.activity a * printedPreparedFibreFactor (2 * (d + 2))) *
        (∑ R : I, ∑ S : J, (printedPreparedBareUnaryFastWeight e (d + 1) R *
          printedPreparedContourMixedInnerWeight z (X R) S) *
            printedPreparedMixedPacket q (fun i => X R (S i).2 + t)))
      (∑ γ : Fin N → Fin 4, torusPairing (preparedParentChargeProbe q γ) (M.symbol d γ)) := by
  classical
  intro N I J X P M
  refine (preparedInheritedContour_mixedTwoPair_hasSum_anchors D a z hz e d q).congr_fun fun t => ?_
  let A (R : I) := printedPreparedBareUnaryFastWeight e (d + 1) R
  let B (R : I) (S : J) := printedPreparedContourMixedInnerWeight z (X R) S
  let H (R : I) (S : J) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i k =>
    let y := X R (S i).2 + t
    chartConstantSiteVector y (q.color k) * packetAt (q.packet k) (y - chartCellSite (q.color k) 0)
  let Q (R : I) (S : J) := printedPreparedMixedPacket q (fun i => X R (S i).2 + t)
  let c := rescaleEven z (d + 1) * e.activity a * printedPreparedFibreFactor (2 * (d + 2))
  have h (R : I) :
      (∑ S : J, (A R * B R S) * (H R S).det) = (N.factorial : ℂ) * ∑ S : J, (A R * B R S) * Q R S := by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show (∑ S : J, B R S * (H R S).det) = (N.factorial : ℂ) * ∑ S : J, B R S * Q R S
      from mixedContour_sum_det_eq_factorial z (X R) q t]
    ring
  symm
  change (c * printedPreparedFibreFactor N) * (∑ R : I, ∑ S : J, (A R * B R S) * (H R S).det) =
    c * ∑ R : I, ∑ S : J, (A R * B R S) * Q R S
  simp_rw [h]
  rw [← Finset.mul_sum, printedPreparedFibreFactor]
  have hN : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  field_simp

/-- The raw mixed contour equals the printed top-pair then positive-pair
contraction, on the conserving packet with the chart factorial and the
incoming field rescaling. -/
theorem printedPreparedContour_mixedTwoPair_rawComparison (D : InfraredShellData)
    (a w z : ℝ) (hz : |z| ≤ 1 / 2) (e : BareEndpoint) (d : ℕ)
    (hd : d + 2 = e.degree) (q : Probe 2 (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let O := printedPreparedTopOutput D a
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    let P := contractFastChildren 0 0 (fun _ : Fin 1 => e.words a 0)
    let M := contractFastChildren 1 z
      (fun _ : Fin 1 => (P.filter (fun N => N.1 == d + 1)).flatMap (prepareWord z))
    rescaleEven z (d + 1) *
      (∑ j : PrintedPreparedBareUnarySector e (d + 1), ∑ i : PrintedPreparedContourReceivingOnePair d,
        (JetKernel.oneStepCanonicalSelf g i.val (O.term (.inr (.inl (j.val, e))))).lowForm
          (2 * d) (preparedParentCellProbe D q)) =
      printedPreparedFibreFactor N *
        ∑ γ : Fin N → Fin 4, torusPairing (preparedParentChargeProbe q γ) (M.symbol d γ) := by
  classical
  intro N O s g P M
  have hz' : ‖(z : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hz.trans_lt (by norm_num)
  have hraw := (printedPreparedContour_mixedTwoPair_lowForm_physical D a w z hz e d hd q).2
  rw [hraw]
  simp_rw [printedPreparedMixedContour_twoPair_sum_selection D a w z hz' e d hd q, tsum_mul_left]
  have H := (preparedInheritedContour_mixedTwoPair_hasSum_ordered D a z hz' e d q).tsum_eq
  rw [← H, tsum_mul_left]
  ring

/-- The normalized mixed path agrees on every eligible shell-one probe.
The normalization radius is the radius of the already isolated
receiving quadratic subtraction. -/
theorem printedPreparedContour_mixedTwoPairComparison (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (e : BareEndpoint) (d : ℕ), d + 2 = e.degree → ∀ q : Probe 2 (2 * (d + 1)),
        PrintedPreparedContourMixedTwoPairComparison D a w z e d q := by
  obtain ⟨r, hr, H⟩ := printedPreparedContour_mixedTwoPairComparison_iff_raw D
  refine ⟨r, hr, fun a w z ha hz e d hd q => ?_⟩
  exact (H a w z ha hz e d q).mpr
    (printedPreparedContour_mixedTwoPair_rawComparison D a w z (hz.trans (by norm_num)) e d hd q)

/-- At shell one, the raw two-pair positive-shell term and the
mixed two-shell term assemble with the prepared carry on the actual
inherited contour fibre. -/
theorem printedPreparedShellOneContour_output_hasSum_twoPair (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (e : BareEndpoint) (d : ℕ), d + 2 = e.degree → ∀ q : Probe 2 (2 * (d + 1)),
        let R := printedPreparedShellOneSeed D a z
        let τ : ShellTree 0 := ⟨0, fun _ => e⟩
        let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        let K := preparedParentPrintedQuarticKernel D 1 (w : ℂ)
        let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
        let O := (R.insert K).contract g
        HasSum (fun i :
          {i : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) i = .inr (.inl τ)} =>
            (O.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
          (printedPreparedFibreFactor (2 * (d + 1)) * preparedParentSampledForestFibre D a 0 s d q (.inr (.inl τ))) := by
  obtain ⟨r₀, hr₀, H₀⟩ := printedPreparedShellOneContour_output_hasSum_twoPair_of_mixed D
  obtain ⟨r₁, hr₁, H₁⟩ := printedPreparedContour_mixedTwoPairComparison D
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun a w z ha hz e d hd q => ?_⟩
  exact H₀ a w z (ha.trans_le (min_le_left _ _)) hz e d hd q
    (H₁ a w z (ha.trans_le (min_le_right _ _)) hz e d hd q)

end TiltedIsing.Impl.Reference.GMT17Printed
