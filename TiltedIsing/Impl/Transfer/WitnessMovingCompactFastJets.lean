-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionFamilyFastSymbolJets
import Mathlib.Tactic

/-! # Uniform quotient estimates for the moving fast multiplier -/

public section

namespace TiltedIsing.Impl.Transfer

open Filter RG
open scoped ContDiff Topology

private theorem movingFast_numerator_jets {ι : Type*} {χ : ι → ℝ × ℝ → ℂ}
    (hχ : UniformGevreyTwoFamily ι ℂ χ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ (∀ i, ContDiff ℝ ∞ (fun k => 1 - χ i k)) ∧
      ∀ i k a b, ‖shellMultiPartial (fun q => 1 - χ i q) (a,b) k‖ ≤
        A * B ^ (a+b) * (Nat.factorial (a+b) : ℝ)^2 := by
  obtain ⟨A,B,hA,hB,hs,hj⟩ := hχ
  refine ⟨1 + A, B, by positivity, hB, fun i => contDiff_const.sub (hs i), ?_⟩
  intro i k a b
  let g := fun q => (1 : ℂ) - χ i q
  have hg : ContDiff ℝ ∞ g := contDiff_const.sub (hs i)
  refine (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
    hg.contDiffOn k (Set.mem_univ k) a b).trans ?_
  generalize a+b = n
  cases n with
  | zero =>
    have hχ₀ := hj i 0 k
    simp only [norm_iteratedFDeriv_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, one_pow,
      mul_one] at hχ₀ ⊢
    exact (norm_sub_le _ _).trans (by simpa using add_le_add_left hχ₀ 1)
  | succ n =>
    have hcs : ContDiff ℝ (↑(n+1 : ℕ) : ℕ∞ω) (χ i) := (hs i).of_le (by simp)
    change ‖iteratedFDeriv ℝ (n+1) ((fun _ : ℝ × ℝ => (1 : ℂ)) - χ i) k‖ ≤ _
    have hone : ContDiffAt ℝ (↑(n+1 : ℕ) : ℕ∞ω) (fun _ : ℝ × ℝ => (1 : ℂ)) k :=
      contDiff_const.contDiffAt
    rw [iteratedFDeriv_sub_apply (i := n + 1) hone hcs.contDiffAt]
    simp only [iteratedFDeriv_succ_const, Pi.zero_apply, zero_sub, norm_neg]
    exact (hj i (n+1) k).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hB.le _)) (sq_nonneg _))

/-- Common numerator jets and a common symbol sublevel contained in the cutoff
plateau give common jets of the actual moving fast multiplier. The low-symbol
region is open, so every jet vanishes there, including at the bare zeros
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem witnessMovingFast_coordinateJets_of_cutoffAndPlateau {ι : Type*}
    (family : ι → DressedDispersionSourceFastFamily)
    (N R δ : ℝ) (hN : 0 < N) (hR : 0 < R) (hδ : 0 < δ)
    (hbare : ∀ i z n k,
      ‖iteratedFDeriv ℝ n (sourceFastSetup (family i) z).mu k‖ ≤
        N * R ^ n * (Nat.factorial n : ℝ)^2)
    (hχ : UniformGevreyTwoFamily
      (Σ i : ι, DressedSourceParameter (family i).toSmall.s₀.1 (family i).toSmall.bStar) ℂ
      (fun iz k => (physicalDispersionCutoff (sourceFastSetup (family iz.1) iz.2) k : ℂ)))
    (hplateau : ∀ i z k, ‖(sourceFastSetup (family i) z).mu k‖ < δ →
      physicalDispersionCutoff (sourceFastSetup (family i) z) k = 1) :
    (∀ i z, ContDiff ℝ ∞ (movingFastCovarianceSymbol (sourceFastSetup (family i) z))) ∧
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ i z k a b,
      ‖shellMultiPartial (movingFastCovarianceSymbol (sourceFastSetup (family i) z)) (a,b) k‖ ≤
        A * B ^ (a+b) * (Nat.factorial (a+b) : ℝ)^2 := by
  obtain ⟨C,S,hC,hS,hs,hj⟩ := movingFast_numerator_jets hχ
  let M := max S (4 * R * (1 + δ⁻¹ * N))
  have hM : 0 < M := hS.trans_le (le_max_left _ _)
  have hlocal (i : ι) (z : DressedSourceParameter (family i).toSmall.s₀.1
      (family i).toSmall.bStar) (k : ℝ × ℝ) :
      ContDiffAt ℝ ∞ (movingFastCovarianceSymbol (sourceFastSetup (family i) z)) k ∧
      ∀ a b,
        ‖shellMultiPartial (movingFastCovarianceSymbol (sourceFastSetup (family i) z)) (a,b) k‖ ≤
          (C * δ⁻¹) * (2 * M) ^ (a+b) * (Nat.factorial (a+b) : ℝ)^2 := by
    let P := sourceFastSetup (family i) z
    let f := movingFastCovarianceSymbol P
    let g : ℝ × ℝ → ℂ := fun q => 1 - (physicalDispersionCutoff P q : ℂ)
    have hμ : ContDiff ℝ ∞ P.mu := (family i).source.bareMomentumGevreyTwo.1
    have hg : ContDiff ℝ ∞ g := hs ⟨i,z⟩
    have hf : f = fun q => g q * (P.mu q)⁻¹ := by
      funext q
      by_cases hq : P.mu q = 0
      · simp [f, movingFastCovarianceSymbol, hq]
      · simp [f, movingFastCovarianceSymbol, hq, g, div_eq_mul_inv]
    by_cases hk : ‖P.mu k‖ < δ
    · have hzero : f =ᶠ[𝓝 k] (fun _ => (0 : ℂ)) := by
        filter_upwards [(isOpen_lt hμ.continuous.norm continuous_const).mem_nhds hk] with q hq
        rw [hf]
        have hq' : physicalDispersionCutoff P q = 1 := hplateau i z q hq
        simp [g, hq']
      refine ⟨contDiff_const.contDiffAt.congr_of_eventuallyEq hzero, fun a b => ?_⟩
      change ‖shellMultiPartial f (a,b) k‖ ≤ _
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1,0) a
        (infraredDirectionalJet_congr (0,1) b hzero)).eq_of_nhds]
      have hz (v : ℝ × ℝ) (n : ℕ) :
          infraredDirectionalJet v n (fun _ => (0 : ℂ)) = fun _ => 0 := by
        cases n <;> simp [infraredDirectionalJet, infraredDirectionalJet_const]
      rw [hz, hz, norm_zero]
      positivity
    · have hlo : δ ≤ ‖P.mu k‖ := le_of_not_gt hk
      have hk' : P.mu k ≠ 0 := by
        intro hz
        rw [hz, norm_zero] at hlo
        exact (not_le_of_gt hδ) hlo
      let U := {q | P.mu q ≠ 0}
      have hU : IsOpen U := isOpen_ne_fun hμ.continuous continuous_const
      have hmem : k ∈ U := hk'
      have hinv : ContDiffOn ℝ ∞ (fun q => (P.mu q)⁻¹) U :=
        hμ.contDiffOn.inv (fun _ hq => hq)
      refine ⟨?_, fun a b => ?_⟩
      · change ContDiffAt ℝ ∞ f k
        rw [hf]
        exact (hg.contDiffOn.mul hinv).contDiffAt (hU.mem_nhds hmem)
      · change ‖shellMultiPartial f (a,b) k‖ ≤ _
        rw [hf]
        apply shellMultiPartial_mul_gevreyTwo_bound hU hg.contDiffOn hinv k hmem
          C δ⁻¹ M hC.le (by positivity) hM.le
        · intro a b
          exact (hj ⟨i,z⟩ k a b).trans (by gcongr; exact le_max_left _ _)
        · intro a b
          have hrec := shellMultiPartial_inverse_gevreyTwo hU
            hμ.contDiffOn (fun _ hq => hq) k hmem δ N R hδ hN hR hlo
            (fun a b => (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hμ.contDiffOn
              k (Set.mem_univ k) a b).trans (hbare i z (a+b) k)) a b
          exact hrec.trans (by gcongr; exact le_max_right _ _)
  exact ⟨fun i z => contDiff_iff_contDiffAt.mpr fun k => (hlocal i z k).1,
    C * δ⁻¹, 2 * M, by positivity, by positivity, fun i z k => (hlocal i z k).2⟩

end TiltedIsing.Impl.Transfer
