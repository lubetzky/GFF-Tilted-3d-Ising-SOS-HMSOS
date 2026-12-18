-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineTrimTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineLabelMass

import Mathlib.Tactic

/-! # Incoming spatial mass of an actual signed covariance mark -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators ENNReal

/-- Keep the spatial weight at the input scale when contracting a marked
row. The two Gram realizations give a single relative activity, even
when the selected entry touches two displaced sine leaves. -/
theorem wickSineLabelledCenteredMarkMass_joined_le_of_rows {κ : ℝ} (hκ : 0 ≤ κ) :
    ∀ {p : Fin 2 → ℝ × ℝ} {g dg : JetKernelOneStepPairingData p} {s c₁ cΓ R η : ℝ}
      (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
      (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ)),
    S.HasDisplacementBound R → T.HasDisplacementBound R → 0 < R → 0 < η →
    ∀ {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
      (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
      (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
      (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
      (K : Fin (r + 1) → JetKernel p) (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
      (α : Fin (q + q + (n + 1)) → JetLeg) (N : ℕ), q ≤ N →
    ∀ (B : Fin (r + 1) → ℝ),
    let P := wickSinePivot L pivot
    let l := α ∘ Fin.castAdd (n + 1) ∘ Fin.castAdd q
    let m := α ∘ Fin.castAdd (n + 1) ∘ Fin.natAdd q
    let a i := wickSineAxis L (Fin.castAdd (n + 1) (Fin.castAdd q i))
    let b j := wickSineAxis L (Fin.castAdd (n + 1) (Fin.natAdd q j))
    let f i := (a i).elim 1 (fun _ => R) * s ^ (l i).2.order
    let f' j := (b j).elim 1 (fun _ => R) * s ^ (m j).2.order
    let F (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) i j (x : Pt) :=
      ‖sineWickCovariance G (a i) (b j) (l i, x) (m j, 0)‖ *
        jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
    (∀ i j, Summable (F g.value i j) ∧ (∑' x, F g.value i j x) ≤ (c₁ / s) * f i * f' j) →
    (∀ i j, Summable (F dg.value i j) ∧ (∑' x, F dg.value i j x) ≤ ((η * c₁) / s) * f i * f' j) →
    let K' i := wickSineCenteredInput s (wickCompleteLabelMask d mask α) K (L i) (pivot i)
    let A i (y : {y : Fin (d.words i).length → JetLeg × Pt // (y (P i)).2 = 0}) :=
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2))) * ‖K' i y‖
    (∀ i, Summable (A i)) → (∀ i, ∑' y, A i y ≤ B i) →
    let M := wickSineLabelledCenteredMarkMass s d h g dg mask K L root pivot α N
    let bound := 250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r) *
      (∏ i, (L i).elim 1 (fun _ => R)) * ∏ i, B i
    (∑' u : WickCenteredCoordinates d root P,
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root P).symm u).val
      ENNReal.ofReal (Real.exp (κ * joinedWickSpatialCost d h.2.val (fun i => (z i).2) s)) *
        M u) ≤ ENNReal.ofReal bound := by
  intro p g dg s c₁ cΓ R η S T hS hT hR hη r q n d h root pivot
    mask K L α N hN B P l m a b f f' F hg hdg K' A hAs hB M bound
  let W (u : WickCenteredCoordinates d root P) :=
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root P).symm u).val
    ENNReal.ofReal (Real.exp (κ * joinedWickSpatialCost d h.2.val (fun i => (z i).2) s))
  let J := (s ^ (jetWordOrder l + jetWordOrder m))⁻¹
  have hJ : 0 ≤ J := inv_nonneg.mpr (pow_nonneg S.scale_pos.le _)
  have hterm (u : WickCenteredCoordinates d root P) :
      W u * M u = ENNReal.ofReal J *
        (W u * wickCenteredMarkedMass d h root P g.value dg.value a b l m K' N u) := by
    change W u * (ENNReal.ofReal J * _) = _
    rw [mul_left_comm]
  change (∑' u, W u * M u) ≤ _
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left]
  have H := wickCenteredMarkedMass_joined_le_of_rows S T hS hT hκ hR hη
    d h root P a b l m K' N hN B hg hdg hAs hB
  refine (mul_le_mul_right H _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hJ]
  congr 1
  have hslots : (∏ i, f i) * ∏ j, f' j =
      (∏ i, (L i).elim 1 (fun _ => R)) * s ^ (jetWordOrder l + jetWordOrder m) :=
    wickSineAxis_jetFactor_product L R s l m
  let σ := s ^ (jetWordOrder l + jetWordOrder m)
  have hσ : J * σ = 1 := inv_mul_cancel₀ (pow_ne_zero _ S.scale_pos.ne')
  rw [hslots]
  calc
    _ = (J * σ) * bound := by dsimp only [bound, σ]; ring
    _ = _ := by rw [hσ, one_mul]

/-- The untrimmed signed coefficients pay the full incoming joined
weight, summed over the original marks after the displacement sums.
There is no restriction on the outgoing words at this stage. -/
theorem wickSineMarkedCompleteCoefficient_incomingMass_le_of_rows [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) {κ b : ℝ} (hκ : 0 ≤ κ) :
    ∀ {p : Fin 2 → ℝ × ℝ} {g dg : JetKernelOneStepPairingData p} {s c₁ cΓ R η : ℝ}
      (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
      (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ)),
    S.HasDisplacementBound R → T.HasDisplacementBound R → 0 < R → 0 < η →
    ∀ {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
      (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
      (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
      (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
      (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
      (K : Fin (r + 1) → JetKernel p) (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
      (α : Fin (q + q + (n + 1)) → JetLeg) (N : ℕ), q ≤ N →
    ∀ (B : Fin (r + 1) → ℝ),
    0 < b → (∀ i, (K i).FiniteAt κ b s) → (∀ i, 2 ≤ (d.words i).length) →
    (∀ i leaf, L i = some leaf →
      K i = (sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient) →
    (∀ i leaf, L i = some leaf →
      (fun k : Fin 2 => α ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))) =
        jetQuadraticWord leaf.flavor JetMultiIndex.zero) →
    let P := wickSinePivot L pivot
    let l := α ∘ Fin.castAdd (n + 1) ∘ Fin.castAdd q
    let m := α ∘ Fin.castAdd (n + 1) ∘ Fin.natAdd q
    let a i := wickSineAxis L (Fin.castAdd (n + 1) (Fin.castAdd q i))
    let b j := wickSineAxis L (Fin.castAdd (n + 1) (Fin.natAdd q j))
    let f i := (a i).elim 1 (fun _ => R) * s ^ (l i).2.order
    let f' j := (b j).elim 1 (fun _ => R) * s ^ (m j).2.order
    let F (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) i j (x : Pt) :=
      ‖sineWickCovariance G (a i) (b j) (l i, x) (m j, 0)‖ *
        jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
    (∀ i j, Summable (F g.value i j) ∧ (∑' x, F g.value i j x) ≤ (c₁ / s) * f i * f' j) →
    (∀ i j, Summable (F dg.value i j) ∧ (∑' x, F dg.value i j x) ≤ ((η * c₁) / s) * f i * f' j) →
    let K' i := wickSineCenteredInput s (wickCompleteLabelMask d mask α) K (L i) (pivot i)
    let A i (y : {y : Fin (d.words i).length → JetLeg × Pt // (y (P i)).2 = 0}) :=
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2))) * ‖K' i y‖
    (∀ i, Summable (A i)) → (∀ i, ∑' y, A i y ≤ B i) →
    let bound := 250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r) *
      (∏ i, (L i).elim 1 (fun _ => R)) * ∏ i, B i
    s = infraredScale D k →
    (∑ o, ENNReal.ofReal ((4 / 5 : ℝ) ^ N) *
      wickSineCompleteRetainedMass κ s
        (wickSineMarkedCompleteCoefficient d h g dg s o mask K α)) ≤
      ENNReal.ofReal bound := by
  intro p g dg s c₁ cΓ R η S T hS hT hR hη r q n d h root pivot hpin
    mask K L α N hN B hb hfin hdeg hK hα P l m a b f f' F hg hdg K' A hAs hB bound hscale
  let pin := wickSinePivot_get_of_retained d L pivot root 0 hpin
  let W (u : WickCenteredCoordinates d root P) :=
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (wickCenteredExternal d root P pin u).val)))
  let M := wickSineLabelledCenteredMarkMass s d h g dg mask K L root pivot α N
  have hTransport := (wickSineMarkedCoefficient_trimTransport_of_finiteAt D k κ d h S T mask K
    hκ hb hfin hdeg L root pivot hpin α hK hα (ENNReal.ofReal ((4 / 5 : ℝ) ^ N))).1
  rw [← hscale] at hTransport
  exact hTransport.trans
    ((wickSineJetMarkedFibre_weighted_le_centered S.scale_pos d h g dg mask K L root pivot
      α N hK hα W).trans
      ((wickCenteredMass_retained_le_joined d h root P pin hκ S.scale_pos S.scale_pos.le le_rfl M).trans
        (wickSineLabelledCenteredMarkMass_joined_le_of_rows hκ S T hS hT hR hη
          d h root pivot mask K L α N hN B hg hdg hAs hB)))

end TiltedIsing.Impl.RG.Packet3
