-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedSplitAllocation
import all TiltedIsing.Impl.RG.RouteBProjectedJointContractionMass
import all TiltedIsing.Impl.RG.RouteBSourceScale
import TiltedIsing.Impl.RG.RouteBProjectedPairStep

/-! # Smearing the pair on its common child -/

public section

namespace TiltedIsing.Impl.RG

/-- An absolutely summable profile on a marked slot can be moved through
the signed colour contraction, jointly with the outgoing positions. -/
theorem sourceRGRawColorContraction_anchor_tsum_of_positionMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (K : Fin (r + 1) → SourceRGRawKernel) (root : Fin (r + 1))
    {I : Type*} (U : I → SourceRGRawKernel)
    (hOrd : ∀ i, i ≠ root → ∃ W : JetKernel p, W.FiniteAt κ ρ s ∧ K i = W.value)
    (hRoot : Summable (fun z : I × (Fin (d.family.words root).length → JetLeg × (ℤ × ℤ)) =>
      ‖U z.1 (d.family.words root).length (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖))
    (a : Fin d.external → JetLeg) :
    let read (W : SourceRGRawKernel) :=
      sourceRGRawColorContraction g (r + 1) d (Function.update K root W) d.external a
    Summable (fun z : (Fin d.external → ℤ × ℤ) × I => ‖read (U z.2) z.1‖) ∧
      ∀ x, read (fun n a y => ∑' u, U u n a y) x = ∑' u, read (U u) x := by
  intro read
  have hLen (i : Fin (r + 1)) : 2 ≤ (d.family.words i).length := by
    rw [d.length]
    omega
  have hMass := sourceRGRawCompleteMajorant_anchor_summable_of_positionMass
    (q := d.pairs) (n := d.external) G hs hρ d.family hLen d.mask K {root} root
    (Finset.mem_singleton_self _) U
    (fun i hi => hOrd i (by simpa only [Finset.mem_singleton] using hi))
    (fun i hi he => (he (Finset.mem_singleton.mp hi)).elim)
    hRoot (Real.sqrt (cΓ * s)) (Real.sqrt_nonneg _)
  have hRows := sourceRGRawColorContraction_joint_summable_of_completeMajorant d G hs
    (fun u => Function.update K root (U u)) hMass d.external a
  refine ⟨hRows, ?_⟩
  intro x
  exact sourceRGRawColorContraction_update_tsum_of_completeMajorant g d root K U _
    (colorCumulant_le_shellMajorant d G hs) hMass a x

namespace Packet3

/-- When both ordered labels go to one child, the site's original two-label
input is retained and smeared jointly. This also covers a self-contraction. -/
theorem routeB_contactAllocation_smear_of_positionMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (P : SourceWord → Raw)
    (V₀ : JetKernel p) (hV₀ : V₀.FiniteAt κ ρ s) (hOrd : P [] = V₀.value)
    (A B : Pt → ℂ) (c : Fin 2 → Fin 3) (owner : Fin 2 → Fin (r + 1))
    (he : owner 0 = owner 1)
    (hPair : Summable (fun z : (Pt × Pt) × (Fin (d.family.words (owner 0)).length → JetLeg × Pt) =>
      ‖(A z.1.1 * B z.1.2) * P [(z.1.1,c 0),(z.1.2,c 1)]
        (d.family.words (owner 0)).length (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖))
    (a : Fin d.external → JetLeg) :
    let F (z : Pt × Pt) (x : Fin d.external → Pt) :=
      (A z.1 * B z.2) * sourceRGRawColorContraction g (r + 1) d
        (fun i => P (subword [(z.1,c 0),(z.2,c 1)] owner i)) d.external a x
    Summable (fun z : (Fin d.external → Pt) × (Pt × Pt) => ‖F z.2 z.1‖) ∧
      ∀ x : Fin d.external → Pt,
        (∑' z : Pt × Pt, F z x) =
          sourceRGRawColorContraction g (r + 1) d
            (Function.update (fun _ => P []) (owner 0) (routeBSmear₂ A B c P)) d.external a x := by
  classical
  intro F
  let K : Fin (r + 1) → Raw := fun _ => P []
  let U (z : Pt × Pt) := routeBRawMul (A z.1 * B z.2) (P [(z.1,c 0),(z.2,c 1)])
  obtain ⟨hRows, hRead⟩ := sourceRGRawColorContraction_anchor_tsum_of_positionMass
    G hs hρ d K (owner 0) U (fun _ _ => ⟨V₀, hV₀, hOrd⟩) hPair a
  have hRow (z : Pt × Pt) (x : Fin d.external → Pt) :
      sourceRGRawColorContraction g (r + 1) d (Function.update K (owner 0) (U z))
        d.external a x = F z x := by
    let L (i : Fin (r + 1)) := P (subword [(z.1,c 0),(z.2,c 1)] owner i)
    let w (i : Fin (r + 1)) := if i = owner 0 then A z.1 * B z.2 else 1
    have hInputs : Function.update K (owner 0) (U z) = fun i => routeBRawMul (w i) (L i) := by
      funext i
      by_cases hi : i = owner 0
      · subst i
        simp only [Function.update_self, U, w, L, subword_pair_eq_owner_cases, ← he, ite_true]
      · funext n a x
        simp only [Function.update_of_ne hi, K, w, L, subword_pair_eq_owner_cases, ← he,
          if_neg hi, if_neg (Ne.symm hi), routeBRawMul, one_mul]
    have hWeight : ∏ i, w i = A z.1 * B z.2 := by
      simp only [w, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    rw [hInputs, routeB_colorContraction_mul, hWeight]
  refine ⟨hRows.congr (fun z => congrArg norm (hRow z.2 z.1)), fun x => ?_⟩
  exact (tsum_congr (fun z => (hRow z x).symm)).trans (hRead x).symm

end Packet3
end TiltedIsing.Impl.RG
