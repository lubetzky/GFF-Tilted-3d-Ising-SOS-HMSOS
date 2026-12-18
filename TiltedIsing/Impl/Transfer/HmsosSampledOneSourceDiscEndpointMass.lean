-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialEnvelope
public import TiltedIsing.Impl.RG.CoefficientRgRawKernelEnvelope
import Mathlib.Tactic

/-! # Translation envelopes for unmarked source-dependent endpoints -/

public section

namespace TiltedIsing.Impl.RG

/-- A source disc envelope can occupy an ordinary slot of the
multilinear contraction after summing its global translates. The
complete-degree ordinary weight is preserved, and the resulting
pinning mass is bounded by the original unpinned marked mass.
This allows other source-dependent slots when one slot is marked
for differentiation (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceDiscWeight_translationEnvelope_pinned_le
    (U : SourceRGRawKernel) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (u : ℤ × ℤ)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s u i * ‖U i.1 i.2.1 i.2.2‖)
    (n : ℕ) (p : Fin n) :
    let X := Fin n → JetLeg × (ℤ × ℤ)
    let d := (ρ * Real.sqrt s) ^ n / (n.factorial : ℝ)
    let W (z : X) := d * s ^ jetWordOrder (fun j => (z j).1) *
      ((s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (z j).2))
    let M (z : X) :=
      hmsosSampledSourceDiscWeight κ ρ s u ⟨n, (fun j => (z j).1), (fun j => (z j).2)⟩ *
        ‖U n (fun j => (z j).1) (fun j => (z j).2)‖
    let P (z : {z : X // (z p).2 = 0}) := W z.val *
      ‖translationEnvelope (U n) (fun j => (z.val j).1) (fun j => (z.val j).2)‖
    Summable M ∧ Summable P ∧ (∑' z, P z) ≤ ∑' z, M z := by
  intro X d W M P
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => JetLeg) (fun _ => ℤ × ℤ)
  let f (z : X) : HmsosSampledSourceCoefficient := ⟨n, e z⟩
  have hf : Function.Injective f := fun x y h => e.injective (Sigma.mk.inj h).2.eq
  have hM : Summable M := hU.comp_injective hf
  have hD (x : Fin n → ℤ × ℤ) : jetPositionWeight κ s x ≤
      jetPositionWeight κ s (Fin.cons u x) := by
    have he : (Fin.cons u x) ∘ Fin.succ = x := by
      funext j
      simp only [Function.comp_apply, Fin.cons_succ]
    simpa only [he] using jetPositionWeight_comap_le (Fin.cons u x) Fin.succ hκ hs.le
  have hW (z : X) : 0 ≤ W z := by
    unfold W d jetPositionWeight
    positivity
  have hWM (z : X) : W z ≤
      hmsosSampledSourceDiscWeight κ ρ s u ⟨n, (fun j => (z j).1), (fun j => (z j).2)⟩ := by
    unfold W hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight
    apply mul_le_mul_of_nonneg_left _ (by unfold d; positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hD _
  have ht (z : X) t : W (configTranslate z t) = W z := by
    unfold W jetPositionWeight
    simp only [configTranslate, jetPositionDiameter_translate]
  have hOrd : Summable (fun z : X => W z * ‖U n (fun j => (z j).1) (fun j => (z j).2)‖) :=
    hM.of_nonneg_of_le (fun z => mul_nonneg (hW z) (norm_nonneg _))
      (fun z => mul_le_mul_of_nonneg_right (hWM z) (norm_nonneg _))
  have hPin := translationEnvelope_pinnedMass (U n) p W hW ht hOrd
  exact ⟨hM, hPin.1, hPin.2.le.trans (hOrd.tsum_le_tsum
    (fun z => mul_le_mul_of_nonneg_right (hWM z) (norm_nonneg _)) hM)⟩

/-- The translation envelope of an anchored source increment has a
summable ordinary degree budget. Its budget is bounded by the full
anchored disc mass. No absolute sum over translations of the ordinary
zero-source kernel enters this estimate (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceDiscWeight_translationEnvelope_degreeMass
    (U : SourceRGRawKernel) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (u : ℤ × ℤ)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s u i * ‖U i.1 i.2.1 i.2.2‖)
    (p : (n : ℕ) → Fin (n + 2)) :
    let X (n : ℕ) := Fin (n + 2) → JetLeg × (ℤ × ℤ)
    let P (n : ℕ) (z : {z : X n // (z (p n)).2 = 0}) :=
      (((ρ * Real.sqrt s) ^ (n + 2) / ((n + 2).factorial : ℝ)) *
        s ^ jetWordOrder (fun j => (z.val j).1) *
        ((s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (z.val j).2))) *
        ‖translationEnvelope (U (n + 2)) (fun j => (z.val j).1) (fun j => (z.val j).2)‖
    (∀ n, Summable (P n)) ∧ Summable (fun n => ∑' z, P n z) ∧
      (∑' n, ∑' z, P n z) ≤ ∑' i : HmsosSampledSourceCoefficient,
        hmsosSampledSourceDiscWeight κ ρ s u i * ‖U i.1 i.2.1 i.2.2‖ := by
  intro X P
  let S (i : HmsosSampledSourceCoefficient) :=
    hmsosSampledSourceDiscWeight κ ρ s u i * ‖U i.1 i.2.1 i.2.2‖
  have hS i : 0 ≤ S i := by
    unfold S hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  let e (n : ℕ) := Equiv.arrowProdEquivProdArrow (Fin (n + 2)) (fun _ => JetLeg) (fun _ => ℤ × ℤ)
  let M (n : ℕ) (z : X n) := S ⟨n + 2, e n z⟩
  let E (z : Σ n, X n) : HmsosSampledSourceCoefficient := ⟨z.1 + 2, e z.1 z.2⟩
  have hE : Function.Injective E := by
    rintro ⟨n, x⟩ ⟨m, y⟩ h
    have hn := congrArg Sigma.fst h
    dsimp only [E] at hn
    obtain rfl : n = m := by omega
    exact congrArg (Sigma.mk n) ((e n).injective (Sigma.mk.inj h).2.eq)
  have hM : Summable (fun z : Σ n, X n => M z.1 z.2) := hU.comp_injective hE
  have hP (n : ℕ) : Summable (P n) ∧ (∑' z, P n z) ≤ ∑' z, M n z :=
    (hmsosSampledSourceDiscWeight_translationEnvelope_pinned_le U hκ hρ hs u hU (n + 2) (p n)).2
  have hP₀ (n : ℕ) : 0 ≤ ∑' z, P n z := tsum_nonneg fun z => by
    unfold P jetPositionWeight
    positivity
  obtain ⟨hInner, hOuter⟩ := (summable_sigma_of_nonneg (fun z => hS (E z))).mp hM
  have hPS := hOuter.of_nonneg_of_le hP₀ (fun n => (hP n).2)
  refine ⟨fun n => (hP n).1, hPS, (hPS.tsum_le_tsum (fun n => (hP n).2) hOuter).trans ?_⟩
  rw [← hM.tsum_sigma' hInner]
  exact hM.tsum_le_tsum_of_inj E hE (fun i _ => hS i) (fun _ => le_rfl) hU

end TiltedIsing.Impl.RG
