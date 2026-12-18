-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickComponentSamples

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import Mathlib.Tactic

/-! # Joined mass of directly retained sine Wick components -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- Positive retained position mass of one completely labelled
Wick component. Its finite displacement sum is signed. -/
@[expose] noncomputable def wickSineLabelledRetainedMass
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (κ s t : ℝ)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g : JetKernelOneStepPairingData p)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (α : Fin (q + q + (n + 1)) → JetLeg) : ENNReal :=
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
  (∑' u : I,
    let x := wickCenteredExternal d root P hpin' (((fun i => (u.val.1 i).val), u.val.2))
    let F := ∑ b : (i : Fin (r + 1)) → wickSineChoice (L i),
      let z' := ((wickSineSpatialSupportEquiv L root pivot).symm
        (u.val.1, b, u.val.2)).val.val
      jetKernelOneStepInputProduct d M z' *
        renormalizedVertexBBFChannel d (fun i j => jetKernelOneStepJetPairing s g.value (z' (C₁ i)) (z' (C₂ j))) h.1.val h.2.val
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites t x.val))) * ‖F‖ₑ)

/-- The retained branch groups signed sine sites at a complete label,
then bounds the joined outgoing position mass by the child and covariance
budgets. It applies at arbitrary retained degree. Jet powers on retained
slots are already present in the rescaled child coefficients. -/
theorem wickHistory_sineFibre_retainedMass_le_of_rows
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {s t κ c₁ cΓ R : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hS : S.HasDisplacementBound R) (hκ : 0 ≤ κ) (hR : 0 ≤ R)
    (ht : 0 ≤ t) (hts : t ≤ s) {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p)
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (α : Fin (q + q + (n + 1)) → JetLeg) (N : Fin (r + 1) → ℝ) :
  (∀ i leaf, L i = some leaf →
    K i = (sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient) →
  (∀ i leaf, L i = some leaf →
    (fun k : Fin 2 => α ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))) =
      jetQuadraticWord leaf.flavor JetMultiIndex.zero) →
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
  wickSineLabelledRetainedMass κ s t d h g mask K L root pivot hpin α ≤
    ENNReal.ofReal ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r *
        (∏ i, (L i).elim 1 (fun _ => R)) * ∏ i, N i) := by
  intro hK hα C₁ C₂ a b f f' hline P B A hAs hN
  let Y := (i : Fin (r + 1)) →
    {y : {y : Fin (d.words i).length → JetLeg × Pt // (y (P i)).2 = 0} //
      wickSineRelativeCenter (L i) y.val}
  let X := {x : Fin (r + 1) → Pt // x root = 0}
  let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root P
  let I := {u : Y × X // (fun i => ((e.symm ((fun j => (u.1 j).val), u.2)).val i).1) = α}
  let M := jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)
  let hpin' := wickSinePivot_get_of_retained d L pivot root 0 hpin
  let J (u : I) : WickCenteredCoordinates d root P :=
    ((fun i => (u.val.1 i).val), u.val.2)
  have hJ : Function.Injective J := by
    intro u v he
    apply Subtype.ext
    apply Prod.ext
    · funext i
      apply Subtype.ext
      exact congrFun (congrArg Prod.fst he) i
    · exact congrArg (fun z : WickCenteredCoordinates d root P => z.2) he
  let order := jetWordOrder (α ∘ C₁) + jetWordOrder (α ∘ C₂)
  let cJet : ℂ := ((s : ℂ) ^ order)⁻¹
  let wJet : ℝ := (s ^ order)⁻¹
  have hwJet : 0 ≤ wJet := inv_nonneg.mpr (pow_nonneg S.scale_pos.le _)
  have hJet : ‖cJet‖ₑ = ENNReal.ofReal wJet := by
    rw [← ofReal_norm]
    dsimp only [cJet, wJet]
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos S.scale_pos]
  let Q (u : WickCenteredCoordinates d root P) :=
    let z := (e.symm u).val
    Real.exp (κ * joinedWickSpatialCost d h.2.val (fun k => (z k).2) s) *
      ‖wickCenteredRow d h root P g.value a b (α ∘ C₁) (α ∘ C₂) B u‖
  obtain ⟨hQ, hbound⟩ := wickCenteredRow_joinedMass_le_of_rows S hS hκ hR d h
    root P a b (α ∘ C₁) (α ∘ C₂) B N hline hAs hN
  have hQ₀ u : 0 ≤ Q u := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  calc
    _ ≤ ∑' u : I, ENNReal.ofReal wJet * ENNReal.ofReal (Q (J u)) := by
      apply ENNReal.tsum_le_tsum
      intro u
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
      let v := (wickCenteredExternal d root P hpin' (J u)).val
      change ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites t v))) * ‖F'‖ₑ ≤ _
      change ‖F‖ = ‖H‖ at hnorm
      rw [hF, enorm_mul cJet F, hJet, ← ofReal_norm F, hnorm]
      have hsupp : wickSpatialLength (wickSpatialSites t v) ≤
          joinedWickSpatialCost d h.2.val (fun i => (z i).2) s := by
        have hv : 0 ≤ wickSpatialLength (wickSpatialSites s v) :=
          (Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)
        calc
          _ ≤ Real.sqrt (t / s) * wickSpatialLength (wickSpatialSites s v) :=
            wickSpatialLength_sites_scale_le ht S.scale_pos v
          _ ≤ wickSpatialLength (wickSpatialSites s v) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr ((div_le_one S.scale_pos).2 hts)) hv |>.trans_eq (one_mul _)
          _ ≤ _ := wickSpatialLength_external_le_of_history d h s S.scale_pos.le (fun i => (z i).2)
      rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      apply mul_le_mul_right
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsupp hκ)) (norm_nonneg _)
    _ ≤ ∑' u : WickCenteredCoordinates d root P, ENNReal.ofReal wJet * ENNReal.ofReal (Q u) :=
      ENNReal.tsum_comp_le_tsum_of_injective hJ
        (fun u => ENNReal.ofReal wJet * ENNReal.ofReal (Q u))
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hQ₀ hQ]
      refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hbound) (ENNReal.ofReal wJet)).trans_eq ?_
      rw [← ENNReal.ofReal_mul hwJet]
      congr 1
      have hp := wickSineAxis_jetFactor_product L R s (α ∘ C₁) (α ∘ C₂)
      change (∏ i, f i) * ∏ j, f' j = _ at hp
      change wJet * ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r *
        ((∏ i, f i) * ∏ j, f' j) * ∏ i, N i) = _
      rw [hp]
      have hs : (s ^ order)⁻¹ * s ^ order = 1 := inv_mul_cancel₀ (pow_ne_zero _ S.scale_pos.ne')
      dsimp only [wJet]
      calc
        _ = ((s ^ order)⁻¹ * s ^ order) *
            ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r *
              (∏ i, (L i).elim 1 (fun _ => R)) * ∏ i, N i) := by ring
        _ = _ := by rw [hs, one_mul]

end TiltedIsing.Impl.RG.Packet3
