-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBranchingWeightedDatum
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceSelfHalfScale
import TiltedIsing.Impl.RG.JetKernelOneStepAbstractSelf
import Mathlib.Tactic

/-! # Single-child coefficient bounds at the sampled source scale -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators

/-- In a canonical self datum the source is the only endpoint.
The empty Wick tree has at most one assignment. The marked coefficient
mass and its original factorial therefore suffice for the full retained
jet mass (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepCanonicalSelfIndex.anchoredJetMass_le_of_markedMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (z : JetKernelOneStepCanonicalSelfIndex)
    (K : SourceRGRawKernel) {N : ℝ} (hN : 0 ≤ N) :
    let d := z.datum
    let M (y : Fin (d.family.words 0).length → JetLeg × (ℤ × ℤ)) :=
      jetPositionWeight κ s (Fin.cons 0 (fun f => (y f).2)) *
        ((s ^ 2)⁻¹ * ‖(s : ℂ) ^ jetWordOrder (fun f => (y f).1) *
          sourceRGRawMaskedInput d.family d.mask (fun _ => K) 0
            (fun f => (y f).1) (fun f => (y f).2)‖)
    Summable M → (∑' y, M y) ≤ N →
    let B (u : (Fin d.external → JetLeg) × (Fin d.external → ℤ × ℤ)) :=
      sourceAnchoredAreaWeight κ s 0 u.2 *
        (s ^ jetWordOrder u.1 * ‖sourceRGRawColorContraction g 1 d (fun _ => K)
          d.external u.1 u.2‖) / (d.external.factorial : ℝ)
    Summable B ∧ (∑' u, B u) ≤ (cΓ * s) ^ d.pairs * N / ((z.1 + 2).factorial : ℝ) := by
  intro d M hM hmass B
  let pivot (i : Fin 1) : Fin (d.family.words i).length := ⟨0, by rw [d.length]; omega⟩
  have hzero (i : Fin (0 + 1)) : i = 0 := Fin.ext (by have hi := i.isLt; omega)
  have hinput : CoefficientRgCenteredColorInputs d 0 pivot κ s 0 (fun _ => K) (fun _ => N) := by
    refine ⟨fun i hi => (hi (hzero i)).elim, fun i hi => (hi (hzero i)).elim, ?_⟩
    simpa only [M, zero_mul, add_zero] using And.intro hM hmass
  obtain ⟨hB, hb⟩ := d.sourceAnchoredJetMass_le_of_inputs G 0 pivot
    (fun _ => K) (fun _ => N) (fun _ => hN) hinput
  have hcount : (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun i => d.degree i + 2 - d.retained i)) : ℝ) ≤ 1 := by
    exact_mod_cast jetKernelOneStep_single_assignment_count (fun i => d.degree i + 2 - d.retained i)
  have hw : (d.family.words 0).length = z.1 + 2 := d.length 0
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, hw, Nat.sub_zero, pow_zero] at hb
  refine ⟨hB, hb.trans ?_⟩
  calc
    _ = ((Nat.card (JetKernelOneStepAssignedWickTrees
        (fun i => d.degree i + 2 - d.retained i)) : ℝ) * ((cΓ * s) ^ d.pairs * N)) /
          ((z.1 + 2).factorial : ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_of_le_one_left
        (mul_nonneg (pow_nonneg (mul_nonneg G.gram_pos.le G.scale_pos.le) _) hN) hcount)
      (by positivity)

/-- The normalized positive even self output has the same retained-leg
cost as the half-scale carry. The factor `2 * s * C` cancels the
engineering area factor at the incoming marked endpoint. The estimate
keeps the signed fixed-datum coefficient and its output factorial
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepCanonicalSelfIndex.anchoredRemainderMass_le_of_markedMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (hκ : 0 < κ) (G : JetKernelTreeShellControl g κ s c₁ cΓ) :
    ∃ C > 0, ∀ (z : JetKernelOneStepCanonicalSelfIndex) (k : ℕ)
        (_hk : z.datum.external = 2 * k + 2) (K : SourceRGRawKernel) (ζ : ℂ)
        {ρ N : ℝ}, 0 ≤ ρ → 0 ≤ N →
      let d := z.datum
      let M (y : Fin (d.family.words 0).length → JetLeg × (ℤ × ℤ)) :=
        jetPositionWeight κ s (Fin.cons 0 (fun f => (y f).2)) *
          ((s ^ 2)⁻¹ * ‖(s : ℂ) ^ jetWordOrder (fun f => (y f).1) *
            sourceRGRawMaskedInput d.family d.mask (fun _ => K) 0
              (fun f => (y f).1) (fun f => (y f).2)‖)
      Summable M → (∑' y, M y) ≤ N →
      let T := sourceRGRawColorContraction g 1 d (fun _ => K)
      let W (u : (Fin (2 * k + 2) → JetLeg) × (Fin (2 * k + 2) → ℤ × ℤ)) :=
        sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) ⟨k, u⟩ *
          ‖sourceRGRawNormalize ζ T (2 * k + 2) u.1 u.2‖
      Summable W ∧ (∑' u, W u) ≤
        (2 * s * C) * ((Real.sqrt (‖ζ⁻¹‖ / 2) * (ρ * Real.sqrt s)) ^ (2 * k + 2) *
          ((cΓ * s) ^ d.pairs * N / ((z.1 + 2).factorial : ℝ))) := by
  obtain ⟨C, hC, hhalf⟩ := sourceRGRemainderWeight_normalize_half_le
    (κ := 0) (κa := κ) le_rfl (by simpa only [zero_add] using hκ)
  refine ⟨C, hC, ?_⟩
  intro z k hk K ζ ρ N hρ hN d M hM hmass T W
  let B (n : ℕ) (u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) :=
    sourceAnchoredAreaWeight κ s 0 u.2 *
      (s ^ jetWordOrder u.1 * ‖T n u.1 u.2‖) / (n.factorial : ℝ)
  have hk' : d.external = 2 * k + 2 := hk
  have htransport {m n : ℕ} (h : m = n) :
      ∃ e : ((Fin n → JetLeg) × (Fin n → ℤ × ℤ)) ≃
          ((Fin m → JetLeg) × (Fin m → ℤ × ℤ)), ∀ u, B m (e u) = B n u := by
    subst n
    exact ⟨Equiv.refl _, fun _ => rfl⟩
  obtain ⟨e, he⟩ := htransport hk'
  obtain ⟨hB, hb⟩ := z.anchoredJetMass_le_of_markedMass G K hN hM hmass
  change Summable (B d.external) at hB
  change (∑' u, B d.external u) ≤ _ at hb
  let A := (2 * s * C) * (Real.sqrt (‖ζ⁻¹‖ / 2) * (ρ * Real.sqrt s)) ^ (2 * k + 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity [G.scale_pos.le]
  have hbound (u) : W u ≤ A * B d.external (e u) := by
    rw [he u]
    simpa only [W, A, B, zero_add, mul_assoc] using hhalf hρ G.scale_pos ζ T ⟨k, u⟩
  have hsum : Summable (fun u => A * B d.external (e u)) :=
    (hB.comp_injective e.injective).mul_left A
  have hW : ∀ u, 0 ≤ W u := by
    intro u
    unfold W sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
      sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity [G.scale_pos.le]
  have hWs := hsum.of_nonneg_of_le hW hbound
  refine ⟨hWs, (hWs.tsum_le_tsum hbound hsum).trans ?_⟩
  rw [tsum_mul_left, e.tsum_eq (B d.external)]
  exact (mul_le_mul_of_nonneg_left hb hA).trans_eq (by dsimp only [A]; ring)

end TiltedIsing.Impl.RG
