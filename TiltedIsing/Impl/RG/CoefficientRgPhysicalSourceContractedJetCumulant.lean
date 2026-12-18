-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceContractedJetOutput
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRescaledWickPairing
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedWickMassBridge
import Mathlib.Tactic

/-! # Cumulant identification of the rescaled two-contracted lattice output -/

public section

namespace TiltedIsing.Impl.RG

/-- The representative constructed using rescaled contraction rows acts on
the original two-contracted cumulant. Bounded tests suffice because
centering moves only the contracted positions (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGContractedHistory_jetCumulantOutput_of_rescaledMass
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} (g : JetKernelOneStepPairingData p)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ v, Even (a.words v).length)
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
    let moved (z : Z) := Function.update z first ((z first).1, (0 : ℤ × ℤ))
    let centered (z : Z) := Function.update (moved z) second ((moved z second).1, (0 : ℤ × ℤ))
    let sites (z : Z) (v : Fin n) := (z (sourceRetainedBlock q n v)).2
    let jet (z : Z) (v : Fin n) := (z (sourceRetainedBlock q n v)).1
    let covariance (z : Z) : Matrix (Fin q) (Fin q) ℂ :=
      fun b v => g.value (z (sourceBlackBlock q n b)) (z (sourceWhiteBlock q n v))
    let coeff (z : Z) := (((s ^ 2)⁻¹ : ℝ) : ℂ) * jetKernelOneStepInputProduct a K z
    let w (x : Fin n → ℤ × ℤ) := jetPositionWeight κ s (Fin.cons (0 : ℤ × ℤ) x)
    Summable mass →
    ∃ W : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ,
      (Summable (fun u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ) => w u.2 * s ^ jetWordOrder u.1 * ‖W u.1 u.2‖) ∧
        (∑' u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ), w u.2 * s ^ jetWordOrder u.1 * ‖W u.1 u.2‖) ≤ ∑' u, mass u) ∧
      ∀ (α : Fin n → JetLeg) (test : (Fin n → ℤ × ℤ) → ℂ) {B : ℝ},
        0 ≤ B → (∀ x, ‖test x‖ ≤ B) →
        HasSum (fun x => W α x * test x)
          (∑' z : {z : Z // jet z = α}, coeff z.val *
            (renormalizedVertexCumulant a (covariance z.val) * test (sites z.val) -
              renormalizedVertexCumulant a (covariance (centered z.val)) *
                test (sites (centered z.val)))) := by
  intro g' K' Z H first second black white weight mass moved centered sites jet covariance coeff w hm
  let sign := sourceRGWickHistorySign a
  have hsign := norm_sourceRGWickHistorySign a
  obtain ⟨W, hW, hTest⟩ :=
    sourceRGContractedHistory_jetOutput_of_rescaledMass g a i l κ s hκ hs K sign hsign hm
  obtain ⟨hmass, -⟩ :=
    sourceRGContractedHistory_signedPhysicalMass_of_mass g' a i l κ s K' sign hsign hm
  refine ⟨W, hW, ?_⟩
  intro α test B hB ht
  let I := {u : Z × H // jet u.1 = α}
  have hfirst : first.val < q + q := by
    change i.val < q + q
    have := i.isLt
    omega
  have hsecond : second.val < q + q := by
    change q + l.val < q + q
    have := l.isLt
    omega
  have hsites (z : Z) : sites (centered z) = sites z := by
    funext v
    exact congrArg Prod.snd (congrFun
      (sourceRGContractedHistory_centeredAssignment z first second hfirst hsecond 0) v)
  have hlabels (z : Z) (v : Fin (q + q + n)) : (centered z v).1 = (z v).1 := by
    have move (y : Z) (k : Fin (q + q + n)) :
        (Function.update y k ((y k).1, (0 : ℤ × ℤ)) v).1 = (y v).1 := by
      by_cases h : v = k
      · subst v
        rw [Function.update_self]
      · rw [Function.update_of_ne h]
    unfold centered moved
    rw [move, move]
  let value (G : JetKernelOneStepPairingData p)
      (U : (v : Fin (r + 1)) → (Fin (a.words v).length → JetLeg) →
        (Fin (a.words v).length → ℤ × ℤ) → ℂ) (u : Z × H) (z : Z) :=
    sign u.2 * (((s ^ 2)⁻¹ : ℝ) : ℂ) * jetKernelOneStepInputProduct a U u.1 *
      sourceShellHistoryValue u.2.1.val a.blackVertex a.whiteVertex u.2.2.val
        (fun b v => G.value (z (sourceBlackBlock q n b)) (z (sourceWhiteBlock q n v)))
  let tested (G : JetKernelOneStepPairingData p)
      (U : (v : Fin (r + 1)) → (Fin (a.words v).length → JetLeg) →
        (Fin (a.words v).length → ℤ × ℤ) → ℂ) (u : I) :=
    (value G U u.val u.val.1 - value G U u.val (centered u.val.1)) * test (sites u.val.1)
  let term (G : JetKernelOneStepPairingData p)
      (U : (v : Fin (r + 1)) → (Fin (a.words v).length → JetLeg) →
        (Fin (a.words v).length → ℤ × ℤ) → ℂ) (u : I) :=
    let V (z : Z) := sourceShellHistoryValue u.val.2.1.val a.blackVertex a.whiteVertex
      u.val.2.2.val (fun b v => G.value (z (sourceBlackBlock q n b)) (z (sourceWhiteBlock q n v)))
    ((((s ^ 2)⁻¹ : ℝ) : ℂ) * jetKernelOneStepInputProduct a U u.val.1) * sign u.val.2 *
      (V u.val.1 * test (sites u.val.1) - V (centered u.val.1) * test (sites (centered u.val.1)))
  have hterm G U (u : I) : tested G U u = term G U u := by
    dsimp only [tested, value, term]
    rw [hsites]
    ring
  have hA : Summable (fun u : I => w (sites u.val.1) *
      ‖value g' K' u.val u.val.1 - value g' K' u.val (centered u.val.1)‖) := by
    exact (hmass.subtype {u : Z × H | jet u.1 = α}).congr (fun _ => rfl)
  have hT : Summable (tested g' K') := by
    apply Summable.of_norm
    refine (hA.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro u
    have hw : 1 ≤ w (sites u.val.1) :=
      Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
    rw [show ‖tested g' K' u‖ =
      ‖value g' K' u.val u.val.1 - value g' K' u.val (centered u.val.1)‖ *
        ‖test (sites u.val.1)‖ from norm_mul _ _]
    exact (mul_le_mul_of_nonneg_left (ht _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) hw) hB)
  have hpair := (sourceRGCenteredWickPairing_summable_and_tsum_eq_of_rescaled g a heven hs
    α test centered hlabels K (hT.congr (hterm g' K'))).2
  change (∑' u : I, term g K u) = _ at hpair
  have hsum : HasSum (fun x => W α x * test x) (∑' u : I, tested g K u) :=
    hTest α test hB ht
  rwa [tsum_congr (hterm g K), hpair] at hsum

end TiltedIsing.Impl.RG
