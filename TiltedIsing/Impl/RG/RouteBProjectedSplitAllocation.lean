-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedJointSignedExchange
public import TiltedIsing.Impl.RG.RouteBProjectedSmearedTests
import TiltedIsing.Impl.RG.RouteBProjectedPairStep
import all TiltedIsing.Impl.RG.RouteBSourceScale

/-! # Smearing a split allocation of the two ordered marks -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- When the two labels go to different children, smearing the native
allocation is equivalent to smearing the two singleton inputs separately.
The signed colour contraction retains its original allocation and masks. -/
theorem routeB_splitAllocation_smear_of_positionMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (P : SourceWord → Raw)
    (V₀ : JetKernel p) (hV₀ : V₀.FiniteAt κ ρ s) (hOrd : P [] = V₀.value)
    (A B : Pt → ℂ) (c : Fin 2 → Fin 3) (owner : Fin 2 → Fin (r + 1))
    (hne : owner 0 ≠ owner 1)
    (hA : Summable (fun z : Pt × (Fin (d.family.words (owner 0)).length → JetLeg × Pt) =>
      ‖A z.1 * P [(z.1,c 0)] (d.family.words (owner 0)).length (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖))
    (hB : Summable (fun z : Pt × (Fin (d.family.words (owner 1)).length → JetLeg × Pt) =>
      ‖B z.1 * P [(z.1,c 1)] (d.family.words (owner 1)).length (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖))
    (a : Fin d.external → JetLeg) :
    let F (z : Pt × Pt) (x : Fin d.external → Pt) :=
      (A z.1 * B z.2) * sourceRGRawColorContraction g (r + 1) d
        (fun i => P (subword [(z.1,c 0),(z.2,c 1)] owner i)) d.external a x
    Summable (fun z : (Fin d.external → Pt) × (Pt × Pt) => ‖F z.2 z.1‖) ∧
      ∀ x : Fin d.external → Pt,
        (∑' z : Pt × Pt, F z x) =
          sourceRGRawColorContraction g (r + 1) d
            (Function.update (Function.update (fun _ => P []) (owner 0) (routeBSmear₁ A (c 0) P))
              (owner 1) (routeBSmear₁ B (c 1) P)) d.external a x := by
  classical
  intro F
  let K : Fin (r + 1) → Raw := fun _ => P []
  let U (u : Pt) : Raw := routeBRawMul (A u) (P [(u,c 0)])
  let V (v : Pt) : Raw := routeBRawMul (B v) (P [(v,c 1)])
  let put (S T : Raw) := Function.update (Function.update K (owner 0) S) (owner 1) T
  have hlen (i : Fin (r + 1)) : 2 ≤ (d.family.words i).length := by
    rw [d.length]
    omega
  have hMass := sourceRGRawCompleteMajorant_splitAnchors_summable_of_positionMass
    (q := d.pairs) (n := d.external) G hs hρ d.family hlen d.mask K (owner 0) (owner 1)
      hne U V (fun _ _ _ => ⟨V₀, hV₀, hOrd⟩) hA hB (Real.sqrt (cΓ * s)) (Real.sqrt_nonneg _)
  obtain ⟨hRows, hRead⟩ := sourceRGRawColorContraction_splitAnchor_tsum_of_completeMajorant
    G hs d (owner 0) (owner 1) hne K U V a hMass
  have hRow (z : Pt × Pt) (x : Fin d.external → Pt) :
      sourceRGRawColorContraction g (r + 1) d (put (U z.1) (V z.2)) d.external a x =
        F z x := by
    let L (i : Fin (r + 1)) := P (subword [(z.1,c 0),(z.2,c 1)] owner i)
    let w (i : Fin (r + 1)) :=
      (if i = owner 0 then A z.1 else 1) * (if i = owner 1 then B z.2 else 1)
    have hInputs : put (U z.1) (V z.2) = fun i => routeBRawMul (w i) (L i) := by
      funext i
      by_cases h0 : i = owner 0
      · subst i
        simp only [put, Function.update_of_ne hne, Function.update_self, U, w, L,
          subword_pair_eq_owner_cases, ite_true, if_neg hne, if_neg (Ne.symm hne), mul_one]
      · by_cases h1 : i = owner 1
        · subst i
          simp only [put, Function.update_self, V, w, L, subword_pair_eq_owner_cases,
            if_neg h0, if_neg hne, ite_true, one_mul]
        · funext n a x
          simp only [put, Function.update_of_ne h1, Function.update_of_ne h0, K, w, L,
            subword_pair_eq_owner_cases, if_neg h0, if_neg h1, if_neg (Ne.symm h0),
            if_neg (Ne.symm h1), mul_one, routeBRawMul, one_mul]
    have hWeight : ∏ i, w i = A z.1 * B z.2 := by
      simp only [w, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    rw [hInputs, routeB_colorContraction_mul, hWeight]
  refine ⟨hRows.congr (fun z => congrArg norm (hRow z.2 z.1)), fun x => ?_⟩
  refine (tsum_congr (fun z => (hRow z x).symm)).trans ?_
  exact (hRead x).symm

end TiltedIsing.Impl.RG.Packet3
