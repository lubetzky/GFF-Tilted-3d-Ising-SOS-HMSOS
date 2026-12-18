-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout
public import TiltedIsing.Impl.Reference.GMT17PureLocalTranslation
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteLocalQuadratic
import Mathlib.Tactic

/-! # Translation of lifted anchors and the averaged local quadratic

Moving an anchor and a leg by a common grid shift preserves their nearest
displacement and changes the lift sign by the two endpoint signs. The
sampled diagonal pair integral allows derivative labels on either leg.
These identities are ingredients of the finite-size local correction and GMT20 Appendix B.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock

variable (c0 : ℝ)

private theorem nearestTaylorPeriod_add_period {L : ℝ} (hL : L ≠ 0)
    (d : ℝ × ℝ) (z : ℤ × ℤ) :
    nearestTaylorPeriod L (d + (L * (z.1 : ℝ), L * (z.2 : ℝ))) =
      nearestTaylorPeriod L d + z := by
  have h (x : ℝ) (j : ℤ) : (x + L * (j : ℝ)) / L = x / L + (j : ℝ) := by
    field_simp
  apply Prod.ext <;>
    simp [nearestTaylorPeriod, h, round_add_intCast]

/-- Translation of the nearest lift, with the exact relative wrap of
the two endpoints. This holds also when a displacement is tied between
two lifts. -/
theorem nearestTaylorPeriod_samplePoint_shift {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N)
    (a b j : Fin N × Fin N) :
    nearestTaylorPeriod L (samplePoint L N (b+j) - samplePoint L N (a+j)) =
      nearestTaylorPeriod L (samplePoint L N b - samplePoint L N a) +
        (wrapNum a.1 j.1 - wrapNum b.1 j.1, wrapNum a.2 j.2 - wrapNum b.2 j.2) := by
  rw [samplePoint_add hN, samplePoint_add hN]
  let z := (wrapNum a.1 j.1 - wrapNum b.1 j.1, wrapNum a.2 j.2 - wrapNum b.2 j.2)
  have h : (samplePoint L N b + samplePoint L N j -
        (L * (wrapNum b.1 j.1 : ℝ), L * (wrapNum b.2 j.2 : ℝ))) -
      (samplePoint L N a + samplePoint L N j -
        (L * (wrapNum a.1 j.1 : ℝ), L * (wrapNum a.2 j.2 : ℝ))) =
      (samplePoint L N b - samplePoint L N a) + (L * (z.1 : ℝ), L * (z.2 : ℝ)) := by
    apply Prod.ext <;> simp only [z, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Int.cast_sub] <;> ring
  rw [h, nearestTaylorPeriod_add_period hL]

/-- The signed Taylor displacement is independent of the translation of
the two sample points around the torus. -/
theorem nearestTaylorDisplacement_samplePoint_shift {L : ℝ} (hL : L ≠ 0) {N : ℕ}
    (hN : 0 < N) (a b j : Fin N × Fin N) :
    nearestTaylorDisplacement L (samplePoint L N (b+j) - samplePoint L N (a+j)) =
      nearestTaylorDisplacement L (samplePoint L N b - samplePoint L N a) := by
  unfold nearestTaylorDisplacement
  rw [nearestTaylorPeriod_samplePoint_shift hL hN, samplePoint_add hN, samplePoint_add hN]
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Int.cast_add, Int.cast_sub] <;> ring

private theorem imageSign_eq_product (z : ℤ × ℤ) : imageSign z = zsgn z.1 * zsgn z.2 := by
  rw [← zsgn_add]
  simp [imageSign, zsgn, neg_one_zpow_eq_ite]

/-- The lift sign transforms by one wrap sign for each endpoint. -/
theorem imageSign_nearestTaylorPeriod_samplePoint_shift {L : ℝ} (hL : L ≠ 0) {N : ℕ}
    (hN : 0 < N) (a b j : Fin N × Fin N) :
    imageSign (nearestTaylorPeriod L (samplePoint L N (b+j) - samplePoint L N (a+j))) =
      wrapSign a j * wrapSign b j *
        imageSign (nearestTaylorPeriod L (samplePoint L N b - samplePoint L N a)) := by
  rw [nearestTaylorPeriod_samplePoint_shift hL hN]
  simp only [imageSign_eq_product, Prod.fst_add, Prod.snd_add, zsgn_add, zsgn_sub, wrapSign]
  ring

/-- Averaging a pair at a common site enforces equality of the two mode
indices. Any multiplier on the positive leg can be moved to the negative
leg in the resulting local polynomial. -/
theorem sampled_modeWeightedPair_eq (L : ℝ) (hL : L ≠ 0) (N : ℕ) (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (w : ℤˣ) (f g : ℤ × ℤ → ℂ) :
    ((L : ℂ) / N)^2 • ∑ j : Fin N × Fin N,
      modeWeightedPositionField c0 L N true w f j *
        modeWeightedPositionField c0 L N false w g j =
      ((L : ℂ)^2)⁻¹ • ∑ n ∈ irModes c0 L,
        (f n * g n) • (phiMode c0 L true n w * phiMode c0 L false n w) := by
  let s := irModes c0 L
  let A := ((L : ℂ)^2)⁻¹
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hexp (j : Fin N × Fin N) :
      modeWeightedPositionField c0 L N true w f j *
        modeWeightedPositionField c0 L N false w g j =
      ∑ n ∈ s, ∑ m ∈ s, (A^2 * (f n * g m) *
        (signedSamplePhase N true n j * (signedSamplePhase N true m j)⁻¹)) •
          (phiMode c0 L true n w * phiMode c0 L false m w) := by
    unfold modeWeightedPositionField
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    rw [smul_mul_smul_comm]
    congr 1
    simp only [signedSamplePhase, ite_true, Bool.false_eq_true, ite_false, A]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  have hdiag (m : ℤ × ℤ) (hm : m ∈ s) :
      ((L : ℂ) / N)^2 • ∑ j : Fin N × Fin N, (A^2 * (f n * g m) *
        (signedSamplePhase N true n j * (signedSamplePhase N true m j)⁻¹)) •
          (phiMode c0 L true n w * phiMode c0 L false m w) =
      if n = m then (A * (f n * g n)) •
          (phiMode c0 L true n w * phiMode c0 L false n w) else 0 := by
    obtain ⟨hn₁, hn₂⟩ := hgrid n hn
    obtain ⟨hm₁, hm₂⟩ := hgrid m hm
    have h₁ : |(n-m).1| < N :=
      abs_sub _ _ |>.trans_lt (by linarith)
    have h₂ : |(n-m).2| < N :=
      abs_sub _ _ |>.trans_lt (by linarith)
    rw [← Finset.sum_smul, ← Finset.mul_sum, sum_signedSamplePhase_pair N hN true n m h₁ h₂]
    split_ifs with h
    · subst m
      rw [smul_smul]
      congr 1
      dsimp [A]
      field_simp
    · simp
  rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq]
  have hn' : n ∈ s := hn
  simp [hn', A, smul_smul]

/-- The local quadratic on the full Taylor-jet carrier, before multiplying
by the area of one grid cell. -/
@[expose] noncomputable def taylorJetLocalQuadratic (N : ℕ) (nu : ℤˣ → ℂ)
    (grad : ℤˣ → ℂ × ℂ) : Algebra (taylorJetDim N) :=
  ∑ j : Fin N × Fin N, ∑ w : ℤˣ, taylorJetGenerator N true ((j, w), (0, 0)) *
    (nu w • taylorJetGenerator N false ((j, w), (0, 0)) +
      (grad w).1 • taylorJetGenerator N false ((j, w), (1, 0)) +
      (grad w).2 • taylorJetGenerator N false ((j, w), (0, 1)))

/-- The momentum-space local quadratic is the readout of its on-site
Taylor generators. This includes both components of the gradient. -/
theorem localQuadratic_eq_taylorJetLocalQuadratic (L : ℝ) (hL : L ≠ 0) (N : ℕ)
    (hN : 0 < N) (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (nu : ℤˣ → ℂ) (grad : ℤˣ → ℂ × ℂ) :
    localQuadratic c0 L nu grad = ((L : ℂ) / N)^2 •
      taylorJetReadout c0 L N (taylorJetLocalQuadratic N nu grad) := by
  rw [localQuadratic_eq_sampled c0 L hL N hN hgrid, taylorJetLocalQuadratic, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [weightedField_quadWeight]
  simp [map_add, map_mul, map_smul, taylorJetReadout_generator, modeWeightedPositionField,
    taylorJetMultiplier, signedSamplePhase, positionField, weightedField]

end TiltedIsing.Impl.Reference.GMT20Parameters
