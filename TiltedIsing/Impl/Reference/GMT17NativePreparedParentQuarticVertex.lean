-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryActiveSlice
public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryMemory
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarrySymbol
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import Mathlib.Tactic

/-! # The full printed onsite vertex at a receiving shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open GMT17Native GMT17Printed TiltedIsing.Impl.RG
open scoped ENNReal

/-- The printed onsite vertex in cell coordinates. The input is its signed
native weight, so this also represents the onsite term subtracted in an
inherited child when its weight is negative. -/
@[expose] noncomputable def preparedParentPrintedQuarticKernel
    (D : InfraredShellData) (l : ℕ) (w : ℂ) : JetKernel chartCellFermi :=
  (jetLocalQuartic chartCellFermi (w / 2)).add
    (preparedParentCarryKernel (chartCellSamplingRadius D l) w)

/-- The full onsite vertex has a uniform receiving norm. The phase defect
is localized, and the ordinary onsite coefficient and its correction use
the same scale and degree reserve. -/
theorem preparedParentPrintedQuarticKernel_normAt_le :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ (D : InfraredShellData) (l : ℕ), 1 ≤ l →
      ∀ (κ b : ℝ), κ ≤ κ₀ → ∀ w : ℂ,
        (preparedParentPrintedQuarticKernel D l w).normAt κ b (infraredScale D l) ≤
          ENNReal.ofReal ((1 / 2 + C * radius l) * b ^ 4 * ‖w‖) := by
  obtain ⟨C, κ₀, hC, hκ₀, hCarry⟩ := preparedParentCarryKernel_receiving_bound
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro D l hl κ b hκ w
  let s := infraredScale D l
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hr : 0 < radius l := by unfold radius; positivity
  have hd := (JetKernel.normAt_le_of_spatialWeight_le
    (preparedParentCarryKernel (chartCellSamplingRadius D l) w) (ρ := b)
    hs.le hκ).trans (hCarry D l l hl le_rfl b w)
  rw [div_self hr.ne', mul_one] at hd
  have hlocal := jetLocalQuartic_normAt_le chartCellFermi (w / 2) κ b s hs
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num] at hlocal
  refine (JetKernel.add_normAt_le _ _ κ b s hs.le).trans
    ((add_le_add hlocal hd).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private theorem preparedParentQuartic_no_wrap (D : InfraredShellData) (l : ℕ)
    (q : Fin 4 → GMT17Printed.Momentum)
    (hq : ∀ i, momentumNorm (q i) ≤ chartCellSamplingRadius D l)
    (m : Position) (hm : (∑ i, jetLabelSign i • q i) = momentumShift m) :
    ∑ i, chartSignedPhysicalMomentum q i = 0 := by
  have hsign (i : Fin 4) : |jetLabelSign i| = 1 := by
    unfold jetLabelSign
    split <;> norm_num
  have hcoord (f : ℝ × ℝ → ℝ)
      (hf : ∀ x, |f x| ≤ momentumNorm x)
      (hs : ∑ i, jetLabelSign i * f (q i) = 2 * Real.pi * (f (m.1, m.2))) :
      |f (m.1, m.2)| < 1 := by
    have h : |∑ i, jetLabelSign i * f (q i)| < 2 * Real.pi := calc
      _ ≤ ∑ i, |jetLabelSign i * f (q i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 4, chartCellSamplingRadius D l :=
        Finset.sum_le_sum fun i _ => by
          rw [abs_mul, hsign, one_mul]
          exact (hf _).trans (hq i)
      _ < _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        linarith [chartCellSamplingRadius_lt D l]
    rw [hs, abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)] at h
    exact lt_of_mul_lt_mul_left (by simpa using h) (by positivity)
  have h₁ := hcoord Prod.fst (fun x => (coord_le_momentumNorm x).1)
    (by simpa [momentumShift, Prod.fst_sum, Prod.smul_def, smul_eq_mul] using congrArg Prod.fst hm)
  have h₂ := hcoord Prod.snd (fun x => (coord_le_momentumNorm x).2)
    (by simpa [momentumShift, Prod.snd_sum, Prod.smul_def, smul_eq_mul] using congrArg Prod.snd hm)
  have hzero (x : ℤ) (hx : |(x : ℝ)| < 1) : x = 0 := by
    have hlo : (-1 : ℤ) < x := by exact_mod_cast (abs_lt.mp hx).1
    have hhi : x < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hx).2
    omega
  have hm₀ : m = 0 := Prod.ext (hzero _ h₁) (hzero _ h₂)
  have hsum : (∑ i, jetLabelSign i • q i) = 0 := by
    rw [hm, hm₀]
    simp [momentumShift]
  have h₁' := congrArg Prod.fst hsum
  have h₂' := congrArg Prod.snd hsum
  simp only [Fin.sum_univ_four, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    Prod.smul_def, smul_eq_mul] at h₁' h₂'
  apply Prod.ext <;>
    simp only [chartSignedPhysicalMomentum, chartCellMomentum, Fin.sum_univ_four,
      Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, Prod.smul_def, smul_eq_mul]
  · linear_combination (h₁' + h₂') / 2
  · linear_combination (h₁' - h₂') / 2

/-- On the lattice-conserving modes, the receiving kernel gives both
printed starts. On four active legs the cell reciprocal-lattice
condition implies exact conservation in the lifted physical momenta. -/
theorem preparedParentPrintedQuarticKernel_symbol_onActive (D : InfraredShellData) (l : ℕ)
    (hl : 1 ≤ l) (w : ℂ) (q : Fin 4 → GMT17Printed.Momentum)
    (hq : ∀ i, cutoffLift l (-chartCellMomentum (q i)) ≠ 0)
    (m : Position) (hm : (∑ i, jetLabelSign i • q i) = momentumShift m) :
    (preparedParentPrintedQuarticKernel D l w).symbol 3 id q =
      preparedParentPrintedCarryStart w 0 q + preparedParentPrintedCarryStart w e₁ q := by
  obtain ⟨C, κ, hC, hκ, hnorm⟩ := preparedParentCarryKernel_normAt_le
  let s := infraredScale D l
  let d := chartCellSamplingRadius D l
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hsd : s ≤ d :=
    (show s ≤ 2 * s by linarith).trans (le_max_left _ _)
  have hfinite : (preparedParentCarryKernel d w).FiniteAt κ 1 s :=
    (hnorm d (chartCellSamplingRadius_pos D l) (chartCellSamplingRadius_lt D l).le
      s 1 hs.le hsd w).trans_lt ENNReal.ofReal_lt_top
  have hlocal : (jetLocalQuartic chartCellFermi (w / 2)).FiniteAt κ 1 s :=
    (jetLocalQuartic_normAt_le _ _ κ 1 s hs).trans_lt ENNReal.ofReal_lt_top
  have hcons := preparedParentQuartic_no_wrap D l q
    (fun i => (chartCellSampler_includes_euclidean_inner D hl (q i) (hq i)).le) m hm
  rw [preparedParentPrintedQuarticKernel,
    hlocal.symbol_add hfinite hκ.le (by norm_num) hs 2 id q,
    jetLocalQuartic_symbol, preparedParentCarryKernel_symbol_onActive D l hl w q (hq 1) (hq 3),
    preparedParentPrintedCarryStart_eq w 0 q hcons,
    preparedParentPrintedCarryStart_eq w e₁ q hcons]
  unfold preparedParentCarryTransport
  ring

/-- At a fixed even anchor the receiving kernel restores the two
white evaluations together. The unchanged black factors or tree
coefficients can stay outside the sum. -/
theorem preparedParentPrintedQuarticKernel_hasSum_whitePair
    (D : InfraredShellData) (l : ℕ) {R : ℝ} (hR : R ≤ chartCellSamplingRadius D l)
    (w : ℂ) (t : Position) (φ : JetLowFunction R 1) (ψ : JetLowFunction R 3) :
    let K := preparedParentPrintedQuarticKernel D l w
    let v := preparedParentCarryWhiteOffset
    HasSum (fun xy : Position × Position =>
      K.value 4 jetQuarticWord (preparedParentCarryTuple xy).val *
        (φ.value (jetShellSite (t - xy.1)) * ψ.value (jetShellSite (t - xy.2))))
      ((w / 2) *
        (φ.value (jetShellSite t + v) * ψ.value (jetShellSite t + v))) := by
  classical
  intro K v
  let F (xy : Position × Position) :=
    φ.value (jetShellSite (t - xy.1)) * ψ.value (jetShellSite (t - xy.2))
  let Q := jetLocalQuartic chartCellFermi (w / 2)
  let E := preparedParentCarryKernel (chartCellSamplingRadius D l) w
  let T (xy : Position × Position) := (preparedParentCarryTuple xy).val
  have hc : HasSum (fun xy => Q.value 4 jetQuarticWord (T xy) * F xy)
      ((w / 2) * (φ.value (jetShellSite t) * ψ.value (jetShellSite t))) := by
    have h0 : T (0, 0) = fun _ => 0 := by
      funext i
      fin_cases i <;> simp [T, preparedParentCarryTuple]
    have eq₀ (xy : Position × Position) (hxy : xy ≠ (0, 0)) :
        Q.value 4 jetQuarticWord (T xy) * F xy = 0 := by
      have hn : ¬ (∀ i j, T xy i = T xy j) := by
        intro h
        apply hxy
        apply Prod.ext
        · have he := h 1 0
          change -xy.1 = 0 at he
          exact neg_eq_zero.mp he
        · have he := h 3 0
          change -xy.2 = 0 at he
          exact neg_eq_zero.mp he
      dsimp only [Q]
      rw [jetLocalQuartic, JetKernel.onsite_value]
      simp [hn]
    have h := hasSum_single (0, 0) eq₀
    simpa [h0, F, Q, jetLocalQuartic_canonical] using h
  have he := preparedParentCarryKernel_hasSum_activePair D l hR w t φ ψ
  have hsum := hc.add he
  have hv :
      (w / 2) * (φ.value (jetShellSite t) * ψ.value (jetShellSite t)) +
        (w / 2) *
          (φ.value (jetShellSite t + v) * ψ.value (jetShellSite t + v) -
            φ.value (jetShellSite t) * ψ.value (jetShellSite t)) =
      (w / 2) * (φ.value (jetShellSite t + v) * ψ.value (jetShellSite t + v)) := by ring
  rw [hv] at hsum
  exact hsum.congr_fun (fun xy => by
    change (Q.value 4 jetQuarticWord (T xy) + E.value 4 jetQuarticWord (T xy)) * F xy = _
    exact add_mul _ _ _)

end TiltedIsing.Impl.Reference.GMT17NativeShell
