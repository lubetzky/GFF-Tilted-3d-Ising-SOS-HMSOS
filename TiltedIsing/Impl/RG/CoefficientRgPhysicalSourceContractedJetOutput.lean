-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceContractedWickOutput
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedJetSubtraction
import Mathlib.Tactic

/-! # Two-contracted lattice output from the rescaled row mass -/

public section

namespace TiltedIsing.Impl.RG

/-- The rescaled two-contracted mass controls the jet-weighted mass of
a representative of the original signed subtraction. The retained test
has the same arguments on both sides of the difference (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGContractedHistory_jetOutput_of_rescaledMass
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} (g : JetKernelOneStepPairingData p)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (i l : Fin q) (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s)
    (K : (v : Fin (r + 1)) → (Fin (a.words v).length → JetLeg) →
      (Fin (a.words v).length → ℤ × ℤ) → ℂ) :
    let g' := sourceRGRescaledPairing g s
    let K' (v : Fin (r + 1)) (α : Fin (a.words v).length → JetLeg)
        (x : Fin (a.words v).length → ℤ × ℤ) :=
      (s : ℂ) ^ jetWordOrder α * K v α x
    let Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let first := sourceBlackBlock q n i
    let second := sourceWhiteBlock q n l
    let black := sourceRGOccurrenceInBlock (sourceBlackBlock q n) first
    let white := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) second
    let weight (z : Z) :=
      jetPositionWeight κ s (Fin.cons (0 : ℤ × ℤ) (fun v => (z (sourceRetainedBlock q n v)).2))
    let mass (u : Z × H) :=
      (s ^ 2)⁻¹ * (weight u.1 * ‖sourceRGContractedHistoryDifference g' a u.2 u.1 black white 0‖) *
        ‖jetKernelOneStepInputProduct a K' u.1‖
    ∀ (sign : H → ℂ), (∀ h, ‖sign h‖ = 1) →
    let value (u : Z × H) (z : Z) :=
      sign u.2 * (((s ^ 2)⁻¹ : ℝ) : ℂ) * jetKernelOneStepInputProduct a K u.1 *
        sourceShellHistoryValue u.2.1.val a.blackVertex a.whiteVertex u.2.2.val
          (fun k v => g.value (z (sourceBlackBlock q n k)) (z (sourceWhiteBlock q n v)))
    let moved (z : Z) := Function.update z first ((z first).1, (0 : ℤ × ℤ))
    let centered (z : Z) := Function.update (moved z) second ((moved z second).1, (0 : ℤ × ℤ))
    let sites (z : Z) (v : Fin n) := (z (sourceRetainedBlock q n v)).2
    let jet (u : Z × H) (v : Fin n) := (u.1 (sourceRetainedBlock q n v)).1
    let w (x : Fin n → ℤ × ℤ) := jetPositionWeight κ s (Fin.cons (0 : ℤ × ℤ) x)
    Summable mass →
    ∃ W : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ,
      (Summable (fun u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ) => w u.2 * s ^ jetWordOrder u.1 * ‖W u.1 u.2‖) ∧
        (∑' u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ), w u.2 * s ^ jetWordOrder u.1 * ‖W u.1 u.2‖) ≤ ∑' u, mass u) ∧
      ∀ (α : Fin n → JetLeg) (test : (Fin n → ℤ × ℤ) → ℂ) {B : ℝ},
        0 ≤ B → (∀ x, ‖test x‖ ≤ B) →
        HasSum (fun x => W α x * test x)
          (∑' u : {u : Z × H // jet u = α},
            ((value u.val u.val.1 - value u.val (centered u.val.1)) * test (sites u.val.1))) := by
  classical
  intro g' K' Z H first second black white weight mass sign hsign value moved centered sites jet w hm
  obtain ⟨V, ⟨hV, hBound⟩, hTest⟩ :=
    sourceRGContractedHistory_jointOutput_of_mass g' a i l κ s hκ K' sign hsign hm
  let c (α : Fin n → JetLeg) : ℂ := (s : ℂ) ^ jetWordOrder α
  have hc (α : Fin n → JetLeg) : c α ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne')
  let W (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) := (c α)⁻¹ * V α x
  have hMass (u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) :
      w u.2 * s ^ jetWordOrder u.1 * ‖W u.1 u.2‖ = w u.2 * ‖V u.1 u.2‖ := by
    have hcNorm : ‖c u.1‖ = s ^ jetWordOrder u.1 := by
      simp only [c, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    rw [← hcNorm]
    simp only [W, norm_mul, norm_inv]
    rw [← mul_assoc, mul_assoc (w u.2), mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hc u.1)), mul_one]
  refine ⟨W, ⟨hV.congr (fun u => (hMass u).symm), (tsum_congr hMass).trans_le hBound⟩, ?_⟩
  intro α test B hB ht
  let value' (u : Z × H) (z : Z) :=
    sign u.2 * (((s ^ 2)⁻¹ : ℝ) : ℂ) * jetKernelOneStepInputProduct a K' u.1 *
      sourceShellHistoryValue u.2.1.val a.blackVertex a.whiteVertex u.2.2.val
        (fun k v => g'.value (z (sourceBlackBlock q n k)) (z (sourceWhiteBlock q n v)))
  let term (u : {u : Z × H // jet u = α}) :=
    (value u.val u.val.1 - value u.val (centered u.val.1)) * test (sites u.val.1)
  let term' (u : {u : Z × H // jet u = α}) :=
    (value' u.val u.val.1 - value' u.val (centered u.val.1)) * test (sites u.val.1)
  have hterm (u : {u : Z × H // jet u = α}) : term' u = c α * term u := by
    have hMove (z : Z) (k v : Fin (q + q + n)) :
        (Function.update z k ((z k).1, (0 : ℤ × ℤ)) v).1 = (z v).1 := by
      by_cases h : v = k
      · subst v
        rw [Function.update_self]
      · rw [Function.update_of_ne h]
    have hlabels (v : Fin (q + q + n)) : (centered u.val.1 v).1 = (u.val.1 v).1 := by
      unfold centered moved
      rw [hMove, hMove]
    have h := sourceRGWickHistory_sub_withChildJetWeight g hs a u.val.2
      u.val.1 u.val.1 (centered u.val.1) (fun _ => rfl) hlabels K
      (sign u.val.2 * (((s ^ 2)⁻¹ : ℝ) : ℂ))
      (test (sites u.val.1)) (test (sites u.val.1))
    change _ = c (jet u.val) * _ at h
    rw [u.property] at h
    dsimp only [term, term', value, value', g', K'] at *
    linear_combination h
  have hSum : HasSum (fun x => V α x * test x) (∑' u, term' u) :=
    hTest α test hB ht
  rw [tsum_congr hterm, tsum_mul_left] at hSum
  have hTest' := hSum.mul_left (c α)⁻¹
  rw [← mul_assoc, inv_mul_cancel₀ (hc α), one_mul] at hTest'
  simpa only [W, mul_assoc] using hTest'

end TiltedIsing.Impl.RG
