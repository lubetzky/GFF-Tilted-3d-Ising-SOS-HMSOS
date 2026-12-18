-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositivePreparedEnvelope

import Mathlib.Tactic

/-! # The scalar mass of the ordinary contracted observation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The ordinary contracted rows at the observation shell have one
linear activity cap. The estimate is taken from the sum of the
complete-colour envelopes. Local carries are treated separately in
the dimensionless readout. -/
theorem KernelChart.item4_contractedObservation_pretrim_of_trim (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ b M c₁ cΓ A : ℝ, 1 ≤ b → 1 ≤ M → 0 < c₁ → 0 < cΓ → 0 ≤ A →
      Real.sqrt cΓ / b ≤ 6 / 125 →
      ∃ C e₀ : ℝ, 0 < C ∧ 0 < e₀ ∧
      ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
        (g : JetKernelOneStepPairingData D.p) (ε radius : ℝ),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        0 ≤ ε → ε ≤ e₀ → 0 ≤ radius →
        let s := infraredScale D.shell (j + 1)
        let ζ := 1 + KernelChart.z H
        ‖(H (Fin.last (j + 1))).1‖ ≤ ε → ‖KernelChart.z H‖ ≤ ε →
        (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal (A * ε) →
        (∃ S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ,
          D.loc = .sine → S.HasDisplacementBound radius) →
        (D.loc = .sine → radius ≤ M * s ∧
          ∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let F (x : Pt) := ‖sineWickCovariance g.value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable F ∧ (∑' x, F x) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        let U := D.rootInput H (R.insert (D.oldLocal H))
        let O := U.contract (rescalePairing g ζ)
        let I := (JetKernelOneStepCanonicalSelfIndex × U.Ix) ⊕
          ((n : ℕ) × JetKernelOneStepColorDatum (n + 2) × (Fin (n + 2) → U.Ix))
        (∑' i : I, (wickJoinedReweight (O.term (.inr i)) κ s).pretrimNorm κ b s) ≤
          ENNReal.ofReal (C * ε) := by
  obtain ⟨cap, hcap, hCount⟩ := D.item4_positivePreparedEnvelope_of_joined
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  intro b M c₁ cΓ A hb hM hc₁ hcΓ hA hτ
  obtain ⟨L, hL, hCount⟩ := hCount κ hκ hκcap b M hb hM
  let G := ∑' n : ℕ, (24 / 25 : ℝ) ^ (n + 2)
  have hG : 0 < G := by
    dsimp only [G]
    simp only [pow_add, tsum_mul_right]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  let X := G * (A + L)
  let a := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b / (24 / 25)) ^ 2
  have ha : 0 ≤ a := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    have hs : 0 ≤ jetKernelOneStepSelfConstant := by linarith only [h]
    dsimp only [a]
    positivity
  have hX : 0 < X := mul_pos hG (add_pos_of_nonneg_of_pos hA hL)
  let C := (a + 2) * X
  let e₀ := min (1 / 96 : ℝ) (1 / ((c₁ / cΓ) * X))
  have hC : 0 < C := mul_pos (by linarith only [ha]) hX
  have he₀ : 0 < e₀ := lt_min (by norm_num) (by positivity)
  refine ⟨C, e₀, hC, he₀, ?_⟩
  intro j H R g ε radius hv hε hεcap hr s ζ hH hz hMass hS hLine U O I
  have he96 : ε ≤ 1 / 96 := hεcap.trans (min_le_left _ _)
  have hsmall : (c₁ / cΓ) * (X * ε) ≤ 1 := by
    have h := (le_div_iff₀ (mul_pos (div_pos hc₁ hcΓ) hX)).mp
      (hεcap.trans (min_le_right _ _))
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  let f (i : R.Ix) := wickJoinedNormAt (R.term i) κ b s
  let m (i : R.Ix) := (f i).toReal
  have hfin : (∑' i, f i) < ⊤ := hMass.trans_lt ENNReal.ofReal_lt_top
  have hpoint (i : R.Ix) : f i = ENNReal.ofReal (m i) :=
    (ENNReal.ofReal_toReal ((ENNReal.le_tsum i).trans_lt hfin).ne).symm
  have hms : Summable m := ENNReal.summable_toReal hfin.ne
  have hm₀ (i : R.Ix) : 0 ≤ m i := ENNReal.toReal_nonneg
  have hm : (∑' i, m i) ≤ A * ε := by
    have h := hMass
    change (∑' i, f i) ≤ _ at h
    simp_rw [hpoint, ← ENNReal.ofReal_tsum_of_nonneg hm₀ hms] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA hε)).mp h
  have hx : 0 ≤ A * ε := mul_nonneg hA hε
  have hInput : G * (A * ε + L * ε) = X * ε := by dsimp only [X]; ring
  obtain ⟨w, hw, hw₀, hwSum, hwPoint⟩ := hCount (Set.univ : Set Unit)
    (fun _ => H) (fun i _ => R.term i) R.initialR (fun _ => g) hv hc₁ hcΓ hr hε
      (he96.trans (by norm_num)) hx hτ (fun _ _ => ⟨hH, hz, hz.trans he96⟩)
      (fun _ _ => hS) (fun h => ⟨(hLine h).1, fun _ _ => (hLine h).2⟩)
      m hms hm₀ hm (fun _ _ i => (hpoint i).le)
      (by change (c₁ / cΓ) * (G * (A * ε + L * ε)) ≤ _; rwa [hInput])
  have hwB : (∑' i, w i) ≤ C * ε := by
    have hb := hwSum
    change _ ≤ a * (G * (A * ε + L * ε)) + 2 * (c₁ / cΓ) * (G * (A * ε + L * ε)) ^ 2 at hb
    rw [hInput] at hb
    refine hb.trans ?_
    have h := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hX.le hε)
    dsimp only [C]
    nlinarith only [h]
  have hterm := hwPoint () (Set.mem_univ ())
  dsimp only at hterm
  calc
    _ ≤ ∑' i, ENNReal.ofReal (w i) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' i, w i) := (ENNReal.ofReal_tsum_of_nonneg hw₀ hw).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hwB

end TiltedIsing.Impl.RG.Packet3
