-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioUpperEndpointFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineFiniteness
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTerminalReadout
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutSuffix
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedReadout
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import Mathlib.Tactic

/-! # Signed summation and upper-endpoint readout masses -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The upper-endpoint marks on the actual folded mixed schedules
have three-quarter memory. At a terminal unary the raw quartic uses
the higher-degree seed budget. Every marked terminal branch uses an
additional ordinary activity on its own side of the ordered replacement. -/
theorem printedFixedRatioUpperEndpoint_signedMass (D : InfraredShellData) :
    ∃ A Q ε : ℝ, 0 < A ∧ 0 < Q ∧ 0 < ε ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
        ∀ fresh cut d : ℕ,
          let l := d + 1
          let s := infraredScale D l
          let R := printedFixedRatioUpperEndpoint_sides D a w z fresh cut l
          let P := printedFixedRatioFoldedLineCut D a w z fresh cut
          let M := printedFixedRatioUpperEndpoint_descendants D a w z fresh cut d
          let N := printedFixedRatioTerminalMarks (P.pair l) R.2.1 R.2.2 M.2
          (∑' i, ENNReal.ofReal (((N i).localReadout (s / 2)).magnitude : ℝ)) ≤
            ENNReal.ofReal (A * η * memory (3 / 4) l 1) ∧
          (∑' i, ENNReal.ofReal ‖((N i).localReadout (s / 2)).quartic‖) ≤
            ENNReal.ofReal (Q * η ^ 2 * memory (3 / 4) l 1) ∧
          let C := printedFixedRatioTerminalFast (P.pair l) R.2.1
          let T := printedFixedRatioTerminalFast (P.pair l) R.2.2
          Nonempty (PrintedFixedRatioSignedFibre C T N) ∧
            ∃ κ b : ℝ, 0 < κ ∧ 1 ≤ b ∧
              (∑' i, (C i).normAt κ b (infraredScale D (l + 1))) < ⊤ ∧
              (∑' i, (T i).normAt κ b (infraredScale D (l + 1))) < ⊤ ∧
              ∀ i, (N i).FiniteAt κ b (infraredScale D (l + 1)) := by
  obtain ⟨p, c₁, cΓ, hp, h₁, hΓ, HP⟩ := printedFixedRatioFoldedLineCut_finiteData D
  obtain ⟨q, b₁, hq, hb₁, HQ⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨v, b₂, hv, hb₂, HV⟩ := printedPreparedShellOneSeed_high_joinedMass D
  obtain ⟨u, hu, HM⟩ := printedPreparedMixedMarkSuffix_highMass_of_seed_and_sides D c₁ cΓ h₁ hΓ
  obtain ⟨f, hf, HF⟩ := printedFixedRatioUpperEndpoint_terminalFibre_of_finiteAt D
  let κ := min p (min q (min v (min u f)))
  have hκ : 0 < κ := lt_min hp (lt_min hq (lt_min hv (lt_min hu hf)))
  have hκq : κ ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  have hκtail : κ ≤ min v (min u f) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨b₀, hb₀, HP⟩ := HP κ hκ (min_le_left _ _)
  obtain ⟨b₃, X, B, hb₃, hX, hB, HM⟩ := HM κ hκ ((hκtail.trans (min_le_right _ _)).trans (min_le_left _ _))
  let b := max b₀ (max b₁ (max b₂ b₃))
  have hb : 1 ≤ b := hb₀.trans (le_max_left _ _)
  have hbtail : max b₂ b₃ ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C, r₀, hC, hr₀, hRes, HP⟩ := HP b (le_max_left _ _)
  obtain ⟨A, r₁, hA, hr₁, HQ⟩ := HQ κ b hκ hκq ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨r₂, Q, hr₂, hQ, HV⟩ := HV κ b hκ (hκtail.trans (min_le_left _ _))
    ((le_max_left _ _).trans hbtail)
  obtain ⟨J, hJ, Hread⟩ := printedPreparedMixedMark_fastReadouts_le κ hκ
  let lam := c₁ / cΓ
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  let y := 2 * C
  let Q' := Q + B * y * A
  let J' := J * b⁻¹ ^ 2
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    dsimp only [L]
    positivity
  have hLam : 0 < lam := div_pos h₁ hΓ
  have hy : 0 < y := by dsimp only [y]; positivity
  have hQ' : 0 < Q' := by dsimp only [Q']; positivity
  let ε := min r₀ (min (r₁ / 2) (min r₂ (min 1 (X / y))))
  refine ⟨J' * (L + 2 * lam * y) * A, J' * (L * Q' + 2 * lam * y * A), ε,
    by dsimp only [J']; positivity, by dsimp only [J']; positivity,
    lt_min hr₀ (lt_min (half_pos hr₁) (lt_min hr₂ (lt_min zero_lt_one (div_pos hX hy)))), ?_⟩
  intro η hη hε a w z ha hw hz fresh cut d l s R P M N
  let C₀ := printedFixedRatioFoldedLineCut D 0 w z fresh cut
  let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
  let R₀ := printedPreparedShellOneSeed D a (z 1)
  let sides := printedFixedRatioUpperEndpoint_sides D a w z fresh cut
  have hGuard (l : ℕ) : ‖ζ l - 1‖ ≤ 1 / 96 := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz l
  have hεtail := hε.trans (min_le_right _ _)
  have hεtail' := hεtail.trans (min_le_right _ _)
  have hεtail'' := hεtail'.trans (min_le_right _ _)
  have hη₁ := hεtail''.trans (min_le_left _ _)
  have hx : y * η ≤ X := by
    rw [mul_comm]
    exact (le_div_iff₀ hy).mp (hεtail''.trans (min_le_right _ _))
  have hζ₁ : |a| < r₁ := (ha.trans (hεtail.trans (min_le_left _ _))).trans_lt (half_lt_self hr₁)
  obtain ⟨_, hI, H₀⟩ := HQ a (z 1) hζ₁ (hz 1)
  have H₁ := HV a (z 1) (ha.trans (hεtail'.trans (min_le_left _ _))) (hz 1)
  have hSeed : (∑' i, wickJoinedNormAt (R₀.term i) κ b (infraredScale D 1)) ≤
      ENNReal.ofReal (A * η) :=
    H₀.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ha hA.le))
  have hSeedHigh : (∑' i, wickJoinedNormAt (chartHigherDegree (R₀.term i)) κ b (infraredScale D 1)) ≤
      ENNReal.ofReal (Q * η ^ 2) :=
    H₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg a) ha _) hQ.le))
  obtain ⟨hSmall, Ha⟩ := HP η hη (hε.trans (min_le_left _ _)) a w z ha hw hz
  obtain ⟨_, Hzero⟩ := HP η hη (hε.trans (min_le_left _ _)) 0 w z (by simpa using hη) hw hz
  have hSide (n : ℕ) :
      let t := 1 + n
      let s := infraredScale D t
      let U := sides t
      Nonempty (JetKernelTreeShellControl (P.pair t) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
        ‖ζ (t + 1) - 1‖ ≤ 1 / 96 ∧
        (∑' i, wickJoinedNormAt (U.2.1 i) κ b s) +
          (∑' i, wickJoinedNormAt (U.2.2 i) κ b s) ≤ ENNReal.ofReal (y * η) := by
    intro t s U
    have ht : n + 1 = t := Nat.add_comm n 1
    obtain ⟨_, hG, hPa, _⟩ := Ha fresh cut n
    change Nonempty (JetKernelTreeShellControl (P.pair (n + 1))
      (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D (n + 1)) c₁ cΓ) at hG
    rw [ht] at hG
    refine ⟨hG, hGuard _, ?_⟩
    let he : C₀.seed.Ix = P.seed.Ix := printedFixedRatioUpperEndpoint_seed_index D a w z fresh cut
    change (∑' i, wickJoinedNormAt ((C₀.sides P he ζ t).2.1 i) κ b s) +
      (∑' i, wickJoinedNormAt ((C₀.sides P he ζ t).2.2 i) κ b s) ≤ _
    rw [schedule_sides_mass (S := C₀) (T := P) he ζ t κ b s, ← ht, Nat.succ_sub_one]
    have h := add_le_add (Hzero fresh cut n).2.2.1 hPa
    rw [← ENNReal.ofReal_add (mul_nonneg hC.le hη) (mul_nonneg hC.le hη),
      show C * η + C * η = y * η by dsimp only [y]; ring] at h
    simpa only [s, ← ht] using h
  have hld : 1 + d = l := Nat.add_comm 1 d
  have hData := HM b ((le_max_right _ _).trans hbtail) 1 d sides P.pair
    (fun l => ζ (l + 1)) ⟨R₀.Ix, R₀.term⟩ (y * η) (A * η) (Q * η ^ 2)
    (mul_nonneg hy.le hη) hx (by positivity) (by positivity) hI hSeed hSeedHigh (fun n _ => hSide n)
  obtain ⟨hMass, hHigh⟩ := hData d le_rfl
  obtain ⟨⟨G⟩, _, hSides⟩ := hSide d
  rw [hld] at hMass hHigh G hSides
  let m := memory (3 / 4) l 1
  have hm : 0 ≤ m := by dsimp only [m, memory]; positivity
  have hy' : Q * η ^ 2 + B * (y * η) * (A * η) = Q' * η ^ 2 := by dsimp only [Q']; ring
  rw [hy'] at hHigh
  have hOne : ‖(1 : ℂ) - 1‖ ≤ 1 / 96 := by norm_num
  have hRes₁ := hRes 1 hOne
  rw [Real.rpow_neg (by positivity), ← one_div, ← Real.sqrt_eq_rpow] at hRes₁
  obtain ⟨hScalar, hQuartic⟩ := Hread G hb 1 hOne hRes₁ R.2.1 R.2.2 M.2
    (by positivity : 0 ≤ y * η) (by positivity : 0 ≤ A * η * m)
    (by positivity : 0 ≤ Q' * η ^ 2 * m) hSmall hSides hMass hHigh
  refine ⟨?_, ?_, ?_⟩
  · rw [show (∑' i, ENNReal.ofReal (((N i).localReadout (s / 2)).magnitude : ℝ)) = _ from
      ENNReal.summable.tsum_sum ENNReal.summable]
    refine hScalar.trans (ENNReal.ofReal_le_ofReal ?_)
    change J' * (L * (A * η * m) + 2 * lam * (y * η) * (A * η * m)) ≤ _
    have h := mul_le_mul_of_nonneg_right hη₁ (show 0 ≤ J' * 2 * lam * y * A * η * m by
      dsimp only [J']; positivity)
    nlinarith only [h]
  · rw [show (∑' i, ENNReal.ofReal ‖((N i).localReadout (s / 2)).quartic‖) = _ from
      ENNReal.summable.tsum_sum ENNReal.summable]
    refine hQuartic.trans_eq ?_
    congr 1
    change J' * (L * (Q' * η ^ 2 * m) + 2 * lam * (y * η) * (A * η * m)) = _
    ring

  · have hRate : κ ≤ κ * Real.sqrt (Real.sqrt 2) :=
      le_mul_of_one_le_right hκ.le (Real.le_sqrt_of_sq_le (by
        simpa only [one_pow] using (Real.le_sqrt_of_sq_le (by norm_num) : 1 ≤ Real.sqrt 2)))
    have hNext (n : ℕ) (hn : n ≤ d) :
        let l := 1 + n
        let s := infraredScale D l
        let U := sides l
        let F := printedFixedRatioUpperEndpoint_descendants D a w z fresh cut n
        Nonempty (JetKernelTreeShellControl (P.pair l) κ s c₁ cΓ) ∧
          (∀ i, (U.2.1 i).FiniteAt κ b s ∧ (U.2.2 i).FiniteAt κ b s) ∧
          ∀ i, (F.2 i).FiniteAt κ b s := by
      intro l s U F
      obtain ⟨⟨G⟩, _, hU⟩ := hSide n
      have hD := hU.trans_lt ENNReal.ofReal_lt_top
      have hM := (hData n hn).1.trans_lt ENNReal.ofReal_lt_top
      let finite (I : Type) (K : I → JetKernel chartCellFermi)
          (hK : (∑' i, wickJoinedNormAt (K i) κ b s) < ⊤) (i : I) : (K i).FiniteAt κ b s :=
        ((wickNormAt_le_joinedNormAt (K i) κ b s hκ.le G.scale_pos.le).trans
          (ENNReal.le_tsum (f := fun i => wickJoinedNormAt (K i) κ b s) i)).trans_lt hK
      exact ⟨⟨G.lowerRate hκ.le hRate⟩, fun i =>
        ⟨finite _ U.2.1 (le_self_add.trans_lt hD) i, finite _ U.2.2 (le_add_self.trans_lt hD) i⟩,
        finite _ F.2 hM⟩
    let Z (l : ℕ) :=
      let V := sides l
      Nonempty (PrintedFixedRatioSignedFibre (printedFixedRatioTerminalFast (P.pair l) V.2.1)
        (printedFixedRatioTerminalFast (P.pair l) V.2.2)
        (printedFixedRatioTerminalMarks (P.pair l) V.2.1 V.2.2 M.2))
    have hF : Z (1 + d) :=
      HF a w z fresh cut d hκ ((hκtail.trans (min_le_right _ _)).trans (min_le_right _ _))
        (zero_lt_one.trans_le hb) (hz 1) hGuard hRes hNext
    have hNorm := printedFixedRatioTerminal_norm_finiteness_of_joined D l G hκ.le
      (zero_lt_one.trans_le hb) hRes₁ R.2.1 R.2.2 M.2
      (by positivity : 0 ≤ y * η) (by positivity : 0 ≤ A * η * m) hSmall hSides hMass
    have hF' : Z l := hld ▸ hF
    exact ⟨hF', κ, b, hκ, hb, hNorm⟩

end TiltedIsing.Impl.Reference.GMT17Printed
