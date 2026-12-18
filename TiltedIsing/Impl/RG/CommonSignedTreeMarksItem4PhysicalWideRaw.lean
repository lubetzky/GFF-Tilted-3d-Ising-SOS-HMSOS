-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalRawEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveAddressEnvelope
import Mathlib.Tactic

/-! # Uniform norm bounds across the physical correction pencils -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- A quantitative previous trim budget bounds the untrimmed production
terms of the next shell, on any pencil with the same primitive budgets.
The numerical bound is independent of the kernel, history, and variation
at that shell. -/
theorem KernelChart.item4Physical_positiveRawMass_of_previousTrim (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (b M c₁ cΓ A : ℝ), 1 ≤ b → 1 ≤ M → 0 < c₁ → 0 < cΓ → 0 ≤ A →
      Real.sqrt cΓ / b ≤ 6 / 125 →
      ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (V : JetKernel D.p) (u : ℕ → JetFlowLocalVector × ℂ)
        (g : ℕ → JetKernelOneStepPairingData D.p) (gOld : JetKernelOneStepPairingData D.p)
        (radius ε : ℝ),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        0 ≤ ε → ε ≤ e₀ → 0 ≤ radius →
        let s := infraredScale D.shell (j + 1)
        let t := infraredScale D.shell (j + 2)
        let ζ := 1 + (u (j + 1)).2
        ‖(u (j + 1)).1‖ ≤ ε → ‖(u (j + 1)).2‖ ≤ ε → ‖(u (j + 1)).2‖ ≤ 1 / 96 →
        g (j + 1) = rescalePairing gOld ζ →
        (∃ S : JetKernelTreeShellControl gOld (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ,
          D.loc = .sine → S.HasDisplacementBound radius) →
        (D.loc = .sine → radius ≤ M * s ∧
          ∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let F (x : Pt) := ‖sineWickCovariance gOld.value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable F ∧ (∑' x, F x) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        (∑' i : Item4RootIx j, wickJoinedNormAt
          (D.rem (j + 1) ((D.item4AddressedOut V u g j).term i)) κ b s) ≤ ENNReal.ofReal (A * ε) →
        (∑' i : Item4RootIx (j + 1), ((D.item4AddressedOut V u g (j + 1)).term i).normAt κ b t) ≤
          ENNReal.ofReal B
    := by
  obtain ⟨cap, hcap, hRaw⟩ := D.item4Physical_positiveRawEnvelope_of_joined
  refine ⟨cap, hcap, ?_⟩
  intro κ hκ hk b M c₁ cΓ A hb hM hc₁ hcΓ hA hGram
  obtain ⟨L, hL, hRaw⟩ := hRaw κ hκ hk b M hb hM
  let G := ∑' n : ℕ, (24 / 25 : ℝ) ^ (n + 2)
  let τ := Real.sqrt cΓ / b / (24 / 25)
  let z₁ := G * (A + L)
  let e₀ := min 1 ((1 + (c₁ / cΓ) * z₁)⁻¹)
  have hG : 0 ≤ G := tsum_nonneg (fun n => by positivity)
  have hz₁ : 0 ≤ z₁ := mul_nonneg hG (add_nonneg hA hL.le)
  have hCost : 0 ≤ (c₁ / cΓ) * z₁ := mul_nonneg (div_nonneg hc₁.le hcΓ.le) hz₁
  have he₀ : 0 < e₀ := lt_min one_pos (inv_pos.mpr (by linarith))
  have hSelf : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  refine ⟨e₀, he₀, ?_⟩
  intro j
  obtain ⟨B₀, hB₀, hRoot⟩ := hRaw j
  let d := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  let B := 3 * B₀ + d * A +
    (4 * jetKernelOneStepSelfConstant * τ ^ 2 * z₁ + 2 * (c₁ / cΓ) * z₁ ^ 2)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro V u g gOld radius ε hv hε he hRadius s t ζ hLoc hz hz₉₆ hg hShell hLines hTrim
  have hε₁ : ε ≤ 1 := he.trans (min_le_left _ _)
  let x := A * ε
  let z := G * (x + L * ε)
  have hx : 0 ≤ x := mul_nonneg hA hε
  have hz₀ : 0 ≤ z := mul_nonneg hG (add_nonneg hx (mul_nonneg hL.le hε))
  have hzEq : z = z₁ * ε := by dsimp only [z, z₁, x]; ring
  have hzLe : z ≤ z₁ := by rw [hzEq]; exact mul_le_of_le_one_right hz₁ hε₁
  have hxLe : x ≤ A := mul_le_of_le_one_right hA hε₁
  have hSmall : (c₁ / cΓ) * z ≤ 1 := by
    rw [hzEq, ← mul_assoc]
    have hInv := he.trans (min_le_right (1 : ℝ) ((1 + (c₁ / cΓ) * z₁)⁻¹))
    rw [← one_div] at hInv
    have hr := (le_div_iff₀ (by linarith : 0 < 1 + (c₁ / cΓ) * z₁)).mp hInv
    nlinarith only [hε, hr]
  let I := Item4RootIx j
  let H : Hist (j + 1) := fun i => u i.val
  let K (i : I) := D.rem (j + 1) ((D.item4AddressedOut V u g j).term i)
  let m (i : I) := (wickJoinedNormAt (K i) κ b s).toReal
  have hFinite : (∑' i : I, wickJoinedNormAt (K i) κ b s) ≠ ⊤ :=
    (hTrim.trans_lt ENNReal.ofReal_lt_top).ne
  have hTerm (i : I) : wickJoinedNormAt (K i) κ b s ≠ ⊤ :=
    ((ENNReal.le_tsum i).trans_lt (lt_top_iff_ne_top.mpr hFinite)).ne
  have hm : Summable m := ENNReal.summable_toReal hFinite
  have hmx : (∑' i, m i) ≤ x := by
    rw [show (∑' i, m i) = (∑' i : I, wickJoinedNormAt (K i) κ b s).toReal from
      (ENNReal.tsum_toReal_eq hTerm).symm, ← ENNReal.toReal_ofReal hx]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hTrim
  let R : KernelRoots D.p := ⟨I, K, fun _ => false⟩
  let O := (D.rootInput H (R.insert (D.oldLocal H))).contract (rescalePairing gOld ζ)
  obtain ⟨v, hvS, hv₀, hvB, hV⟩ := hRoot (Set.univ : Set Unit) (fun _ => H) (fun i _ => K i)
    (fun _ => false) (fun _ => gOld) hv hc₁ hcΓ hRadius hε hε₁ hx hGram
    (fun _ _ => ⟨hLoc, hz, hz₉₆⟩) (fun _ _ => hShell)
    (fun h => ⟨(hLines h).1, fun _ _ => (hLines h).2⟩) m hm (fun _ => ENNReal.toReal_nonneg) hmx
    (fun _ _ i => ⟨D.rem_isIrrelevant _ _, (ENNReal.ofReal_toReal (hTerm i)).ge⟩) hSmall
  have hV₀ (i : Item4RootIx (j + 1)) :
      ((D.item4AddressedOut V u g (j + 1)).term i).normAt κ b t ≤ ENNReal.ofReal (v i) := by
    have ht := D.item4AddressedOut_succ_term V u g j (fun _ => false) i
    change (D.item4AddressedOut V u g (j + 1)).term i =
      ((D.rootInput H (R.insert (D.oldLocal H))).contract (g (j + 1))).term i at ht
    rw [ht, hg]
    exact hV () (Set.mem_univ ()) i
  refine (ENNReal.tsum_le_tsum hV₀).trans ?_
  change (∑' i : ContractIx (Unit ⊕ Unit ⊕ Unit ⊕ I), ENNReal.ofReal (v i)) ≤ ENNReal.ofReal B
  rw [← ENNReal.ofReal_tsum_of_nonneg hv₀ hvS]
  apply ENNReal.ofReal_le_ofReal
  refine hvB.trans ?_
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxLe hd))
    (add_le_add (mul_le_mul_of_nonneg_left hzLe (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₀ hzLe 2) (by positivity)))

end TiltedIsing.Impl.RG.Packet3
