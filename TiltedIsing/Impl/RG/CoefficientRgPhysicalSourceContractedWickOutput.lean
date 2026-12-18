-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedJointMass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedWickMassBridge
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceContractedHistoryFiber
import Mathlib.Tactic

/-! # Lattice representatives for the signed two-contracted Wick sector -/

public section

namespace TiltedIsing.Impl.RG

/-- The two-contracted physical mass bounds the representative jointly in
retained words and positions. Since the centered occurrences are internal,
the representative evaluates the original test at the unchanged retained
sites (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGContractedHistory_jointOutput_of_mass
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} (g : JetKernelOneStepPairingData p)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (i l : Fin q) (κ s : ℝ) (hκ : 0 ≤ κ)
    (K : (v : Fin (r + 1)) → (Fin (a.words v).length → JetLeg) →
      (Fin (a.words v).length → ℤ × ℤ) → ℂ) :
    let Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let first := sourceBlackBlock q n i
    let second := sourceWhiteBlock q n l
    let black := sourceRGOccurrenceInBlock (sourceBlackBlock q n) first
    let white := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) second
    let weight (z : Z) :=
      jetPositionWeight κ s (Fin.cons (0 : ℤ × ℤ) (fun v => (z (sourceRetainedBlock q n v)).2))
    let mass (u : Z × H) :=
      (s ^ 2)⁻¹ * (weight u.1 * ‖sourceRGContractedHistoryDifference g a u.2 u.1 black white 0‖) *
        ‖jetKernelOneStepInputProduct a K u.1‖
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
      (Summable (fun u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ) => w u.2 * ‖W u.1 u.2‖) ∧
        (∑' u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ), w u.2 * ‖W u.1 u.2‖) ≤ ∑' u, mass u) ∧
      ∀ (α : Fin n → JetLeg) (test : (Fin n → ℤ × ℤ) → ℂ) {B : ℝ},
        0 ≤ B → (∀ x, ‖test x‖ ≤ B) →
        HasSum (fun x => W α x * test x)
          (∑' u : {u : Z × H // jet u = α},
            ((value u.val u.val.1 - value u.val (centered u.val.1)) * test (sites u.val.1))) := by
  classical
  intro Z H first second black white weight mass sign hsign value moved centered sites jet w h
  obtain ⟨hA, hEq⟩ := sourceRGContractedHistory_signedPhysicalMass_of_mass g a i l κ s K sign hsign h
  have hf : first.val < q + q := by
    change i.val < q + q
    have := i.isLt
    omega
  have hs : second.val < q + q := by
    change q + l.val < q + q
    have := l.isLt
    omega
  have hw (x : Fin n → ℤ × ℤ) : 1 ≤ w x :=
    Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  let A (u : Z × H) := w (sites u.1) * ‖value u u.1 - value u (centered u.1)‖
  change Summable A at hA
  change (∑' u, A u) = ∑' u, mass u at hEq
  choose W hW hTest using fun α =>
    sourceRGContractedWickFiber_output_of_summable Prod.fst value first second hf hs 0 α w hw hA
  refine ⟨W, ?_, ?_⟩
  · have hJoint := sourceRGRetainedWickFiber_jointMass_of_summable jet A
      (fun _ : (Z × H) × Unit => (0 : ℝ)) hA summable_zero (W := W) w
        (fun x => zero_le_one.trans (hw x)) (fun α => by simpa only [tsum_zero, add_zero] using hW α)
    exact ⟨hJoint.1, by simpa only [tsum_zero, add_zero, hEq] using hJoint.2⟩
  · intro α test B hB ht
    have hsites (u : Z × H) : sites (centered u.1) = sites u.1 := by
      funext v
      exact congrArg Prod.snd (congrFun
        (sourceRGContractedHistory_centeredAssignment u.1 first second hf hs 0) v)
    have hEqTest :
        (∑' u : {u : Z × H // jet u = α},
          (value u.val u.val.1 * test (sites u.val.1) -
            value u.val (centered u.val.1) * test (sites (centered u.val.1)))) =
        ∑' u : {u : Z × H // jet u = α},
          (value u.val u.val.1 - value u.val (centered u.val.1)) * test (sites u.val.1) := by
      apply tsum_congr
      intro u
      rw [hsites, sub_mul]
    rw [← hEqTest]
    exact hTest α test hB ht

end TiltedIsing.Impl.RG
