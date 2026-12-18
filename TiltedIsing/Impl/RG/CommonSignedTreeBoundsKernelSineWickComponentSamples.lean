-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickJetTransport

import Mathlib.Tactic

/-! # Position sums of sampled, completely labelled sine component rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The actual displacement fibres inside a given complete label word
inject into the unrestricted centered configuration space. -/
noncomputable def wickSineLabelledCoordinatesEmbedding {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (α : Fin (q + q + n) → JetLeg) :
    let P := wickSinePivot L pivot
    let Y := (i : Fin (r + 1)) →
      {y : {y : Fin (d.words i).length → JetLeg × Pt // (y (P i)).2 = 0} //
        wickSineRelativeCenter (L i) y.val}
    let X := {x : Fin (r + 1) → Pt // x root = 0}
    let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root P
    {u : Y × X // (fun i => ((e.symm ((fun j => (u.1 j).val), u.2)).val i).1) = α} ↪
      WickCenteredCoordinates d root P := by
  intro P Y X e
  refine ⟨fun u => ((fun i => (u.val.1 i).val), u.val.2), ?_⟩
  intro u v h
  apply Subtype.ext
  apply Prod.ext
  · funext i
    apply Subtype.ext
    exact congrFun (congrArg Prod.fst h) i
  · exact congrArg (fun z : WickCenteredCoordinates d root P => z.2) h

/-- Positive position and sampler mass of one completely labelled
Wick component. Its finite displacement sum is signed. -/
@[expose] noncomputable def wickSineLabelledSampleMass [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (D : InfraredShellData) (k : ℕ) (κ s : ℝ)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g : JetKernelOneStepPairingData p)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (α : Fin (q + q + (n + 1)) → JetLeg)
    (j : Fin (n + 1)) (β : JetMultiIndex) : ENNReal :=
  let t := infraredScale D k
  let P := wickSinePivot L pivot
  let C₁ (i : Fin q) := Fin.castAdd (n + 1) (Fin.castAdd q i)
  let C₂ (j : Fin q) := Fin.castAdd (n + 1) (Fin.natAdd q j)
  let Y := (i : Fin (r + 1)) →
    {y : {y : Fin (d.words i).length → JetLeg × Pt // (y (P i)).2 = 0} //
      wickSineRelativeCenter (L i) y.val}
  let X := {x : Fin (r + 1) → Pt // x root = 0}
  let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root P
  let I := {u : Y × X // (fun i => ((e.symm ((fun j => (u.1 j).val), u.2)).val i).1) = α}
  let M := jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)
  let hpin' := wickSinePivot_get_of_retained d L pivot root 0 hpin
  (∑' u : I, ∑' y : Pt,
    let x := wickCenteredExternal d root P hpin' (((fun i => (u.val.1 i).val), u.val.2))
    let F := ∑ b : (i : Fin (r + 1)) → wickSineChoice (L i),
      let z' := ((wickSineSpatialSupportEquiv L root pivot).symm
        (u.val.1, b, u.val.2)).val.val
      jetKernelOneStepInputProduct d M z' *
        renormalizedVertexBBFChannel d (fun i j => jetKernelOneStepJetPairing s g.value (z' (C₁ i)) (z' (C₂ j))) h.1.val h.2.val
    ENNReal.ofReal (t ^ β.order *
      Real.exp (κ * wickSpatialLength (wickSpatialSites t (jetTaylorOutput x j y)))) *
      ‖F * (jetTaylorMonomial (x.val j) β * (β.order.factorial : ℂ) *
        jetTaylorSampling D k β.order (x.val j) y)‖ₑ)

/-- One actual completely labelled branch, including its signed sites,
admits a summed fixed-sampler bound. The position and sampler sums
contain the modulus after grouping sites at the chosen occurrence.
The rescaled covariance cancels the contracted jet powers. Each slope
retains its displacement factor. The spatial sample supplies its own
Taylor order. -/
theorem wickHistory_sineFibre_sampledMass_le_of_rows [JetSamplingKernel] :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (k : ℕ),
        JetSamplingKernel.Valid D k →
        ∀ {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {s c₁ cΓ R : ℝ}
          (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ),
        S.HasDisplacementBound R → 0 ≤ R → infraredScale D k ≤ s / 2 →
        ∀ {r q n : ℕ}, n + 1 ≤ 4 →
        ∀ (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
          (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
          (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
          (K : Fin (r + 1) → JetKernel p)
          (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
          (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
          (α : Fin (q + q + (n + 1)) → JetLeg) (N : Fin (r + 1) → ℝ)
          (j : Fin (n + 1)) (β : JetMultiIndex),
        (∀ i leaf, L i = some leaf →
          K i = (sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient) →
        (∀ i leaf, L i = some leaf →
          (fun k : Fin 2 => α ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))) =
            jetQuadraticWord leaf.flavor JetMultiIndex.zero) →
        let t := infraredScale D k
        let C₁ (i : Fin q) := Fin.castAdd (n + 1) (Fin.castAdd q i)
        let C₂ (j : Fin q) := Fin.castAdd (n + 1) (Fin.natAdd q j)
        let a i := wickSineAxis L (C₁ i)
        let b j := wickSineAxis L (C₂ j)
        let f i := (a i).elim 1 (fun _ => R) * s ^ (α (C₁ i)).2.order
        let f' j := (b j).elim 1 (fun _ => R) * s ^ (α (C₂ j)).2.order
        (∀ i j,
          let F (x : Pt) := ‖sineWickCovariance g.value (a i) (b j)
              (α (C₁ i), x) (α (C₂ j), 0)‖ *
            jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
          Summable F ∧ (∑' x, F x) ≤ (c₁ / s) * f i * f' j) →
        let P := wickSinePivot L pivot
        let B i := wickSineCenteredInput s mask K (L i) (pivot i)
        let A i (y : {y : Fin (d.words i).length → JetLeg × Pt // (y (P i)).2 = 0}) :=
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun h => (y.val h).2))) * ‖B i y‖
        (∀ i, Summable (A i)) → (∀ i, ∑' y, A i y ≤ N i) →
        wickSineLabelledSampleMass D k κ s d h g mask K L root pivot hpin α j β ≤
          ENNReal.ofReal (C * (t / s) ^ β.order *
            ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r *
              (∏ i, (L i).elim 1 (fun _ => R)) * ∏ i, N i)) := by
  obtain ⟨c, hc, hsample⟩ := wickCenteredRow_sampledMass_le_of_rows
  refine ⟨c, hc, fun κ hκ hκc => ?_⟩
  obtain ⟨C, hC, hsample⟩ := hsample κ hκ hκc
  refine ⟨C, hC, ?_⟩
  intro D k hvalid p g s c₁ cΓ R S hS hR hgap r q n hn d h mask K L root pivot hpin
    α N j β hK hα t C₁ C₂ a b f f' hline P B A hAs hN
  let Y := (i : Fin (r + 1)) →
    {y : {y : Fin (d.words i).length → JetLeg × Pt // (y (P i)).2 = 0} //
      wickSineRelativeCenter (L i) y.val}
  let X := {x : Fin (r + 1) → Pt // x root = 0}
  let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root P
  let I := {u : Y × X // (fun i => ((e.symm ((fun j => (u.1 j).val), u.2)).val i).1) = α}
  let M := jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)
  let hpin' := wickSinePivot_get_of_retained d L pivot root 0 hpin
  let J : I ↪ WickCenteredCoordinates d root P :=
    wickSineLabelledCoordinatesEmbedding d L root pivot α
  let G (u : WickCenteredCoordinates d root P) (y : Pt) :=
    let x := wickCenteredExternal d root P hpin' u
    ENNReal.ofReal (t ^ β.order *
      Real.exp (κ * wickSpatialLength (wickSpatialSites t (jetTaylorOutput x j y)))) *
      ‖wickCenteredRow d h root P g.value a b (fun i => α (C₁ i)) (fun j => α (C₂ j)) B u *
        (jetTaylorMonomial (x.val j) β * (β.order.factorial : ℂ) *
          jetTaylorSampling D k β.order (x.val j) y)‖ₑ
  let order := jetWordOrder (α ∘ C₁) + jetWordOrder (α ∘ C₂)
  let cJet : ℂ := ((s : ℂ) ^ order)⁻¹
  let wJet : ℝ := (s ^ order)⁻¹
  have hwJet : 0 ≤ wJet := inv_nonneg.mpr (pow_nonneg S.scale_pos.le _)
  have hJet : ‖cJet‖ₑ = ENNReal.ofReal wJet := by
    rw [← ofReal_norm]
    dsimp only [cJet, wJet]
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos S.scale_pos]
  calc
    _ = ∑' u : I, ∑' y : Pt, ENNReal.ofReal wJet * G (J u) y := by
      apply tsum_congr
      intro u
      apply tsum_congr
      intro y
      let z := (e.symm (J u)).val
      have hlabels (i : Fin (q + q + (n + 1))) : (z i).1 = α i := congrFun u.property i
      have htags i leaf (hi : L i = some leaf) :
          (fun k : Fin 2 => (z ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))).1) =
            jetQuadraticWord leaf.flavor JetMultiIndex.zero := by
        simp_rw [hlabels]
        exact hα i leaf hi
      have hnorm := wickHistory_spatialSineFibre_norm_eq_centeredRow
        d s h mask K L g.value root pivot u.val.1 u.val.2 hK htags
      have hl : (fun i : Fin q => (z (C₁ i)).1) = fun i => α (C₁ i) :=
        funext fun i => hlabels (C₁ i)
      have hr : (fun j : Fin q => (z (C₂ j)).1) = fun j => α (C₂ j) :=
        funext fun j => hlabels (C₂ j)
      change ‖_‖ = ‖wickCenteredRow d h root P g.value a b
        (fun i => (z (C₁ i)).1) (fun j => (z (C₂ j)).1) B (J u)‖ at hnorm
      rw [hl, hr] at hnorm
      let x := wickCenteredExternal d root P hpin' (J u)
      let weight := ENNReal.ofReal (t ^ β.order *
        Real.exp (κ * wickSpatialLength (wickSpatialSites t (jetTaylorOutput x j y))))
      let sample := jetTaylorMonomial (x.val j) β * (β.order.factorial : ℂ) *
        jetTaylorSampling D k β.order (x.val j) y
      let F := ∑ b : (i : Fin (r + 1)) → wickSineChoice (L i),
        let z' := ((wickSineSpatialSupportEquiv L root pivot).symm
          (u.val.1, b, u.val.2)).val.val
        jetKernelOneStepInputProduct d M z' *
          renormalizedVertexBBFChannel d (fun i j => g.value (z' (C₁ i)) (z' (C₂ j))) h.1.val h.2.val
      let H := wickCenteredRow d h root P g.value a b (fun i => α (C₁ i)) (fun j => α (C₂ j)) B (J u)
      let F' := ∑ b : (i : Fin (r + 1)) → wickSineChoice (L i),
        let z' := ((wickSineSpatialSupportEquiv L root pivot).symm
          (u.val.1, b, u.val.2)).val.val
        jetKernelOneStepInputProduct d M z' *
          renormalizedVertexBBFChannel d
            (fun i j => jetKernelOneStepJetPairing s g.value (z' (C₁ i)) (z' (C₂ j))) h.1.val h.2.val
      have hF : F' = cJet * F := wickHistory_sum_spatialSineFibre_jetPairing d h L root pivot
        u.val.1 u.val.2 α s g.value (jetKernelOneStepInputProduct d M) u.property
      change weight * ‖F' * sample‖ₑ = ENNReal.ofReal wJet * (weight * ‖H * sample‖ₑ)
      change ‖F‖ = ‖H‖ at hnorm
      rw [enorm_mul F' sample, enorm_mul H sample, hF, enorm_mul cJet F, hJet,
        ← ofReal_norm F, ← ofReal_norm H, hnorm]
      ac_rfl
    _ ≤ ∑' u : WickCenteredCoordinates d root P, ∑' y : Pt, ENNReal.ofReal wJet * G u y :=
      ENNReal.tsum_comp_le_tsum_of_injective J.injective
        (fun u => ∑' y : Pt, ENNReal.ofReal wJet * G u y)
    _ ≤ _ := by
      simp_rw [ENNReal.tsum_mul_left]
      have hbound := hsample D k hvalid S hS hR hgap hn d h root P hpin' a b
        (fun i => α (C₁ i)) (fun j => α (C₂ j)) B N j β hline hAs hN
      refine (mul_le_mul_right hbound (ENNReal.ofReal wJet)).trans_eq ?_
      rw [← ENNReal.ofReal_mul hwJet]
      congr 1
      have hp := wickSineAxis_jetFactor_product L R s (α ∘ C₁) (α ∘ C₂)
      change (∏ i, f i) * ∏ j, f' j = _ at hp
      rw [hp]
      dsimp only [wJet]
      have hs : s ^ order ≠ 0 := pow_ne_zero _ S.scale_pos.ne'
      suffices hfactor : (s ^ order)⁻¹ * s ^ order = 1 by
        calc
          _ = ((s ^ order)⁻¹ * s ^ order) * (C * (t / s) ^ β.order *
              ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r *
                (∏ i, (L i).elim 1 (fun _ => R)) * ∏ i, N i)) := by ring
          _ = _ := by rw [hfactor, one_mul]
      exact inv_mul_cancel₀ hs

end TiltedIsing.Impl.RG.Packet3
