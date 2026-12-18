-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumNativeRawReserve
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumNativeJointMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumImages
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalLatticeDecay

/-! # Joint Route B vacuum mass over the full displacement lattice -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51

/-- The ordinary and marked raw sector bounds control the actual BBF
rows jointly over the full two-source displacement lattice. The two source
types are fixed independently and the two marked sectors need finite mass. -/
theorem routeB_bulkVacuumDisplacementRows_summable_of_rawSectors
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    {κ ρ s Cint Cgram Cpoint x : ℝ} (hκ : 0 < κ)
    (G : JetKernelTreeShellControl g κ s Cint Cgram)
    (hpoint : ∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ s (a.2 - b.2) ≤
      Cpoint * s ^ (1 + (a.1.2.order + b.1.2.order)))
    (hp : 0 ≤ Cpoint) (hρ : 0 < ρ) (hρg : 8 * Real.sqrt Cgram ≤ ρ)
    (hU : ∀ u t n α z,
      ‖U (u.map (fun a => (a.1 + selectedPatchFourierCoord t,a.2))) n α (fun i => z i+t)‖ =
        ‖U u n α z‖)
    (hSector : ∀ {m : ℕ}, m ≤ 2 → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow U typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow U (fun i : Fin 0 => i.elim0) κ ρ s z) < x)
    (hsmall : 2 * max (Cpoint/Cgram) (Cint/Cgram) * x < 1)
    (i t : Fin 3) :
    Summable (fun j : Pt × BulkVacuumRowIndex 2 =>
      ‖bulkVacuumBBFRow g U [(0, i), (-j.1, t)] j.2‖) := by
  classical
  have hs := G.scale_pos
  have hg := G.gram_pos
  let types : Fin 0 → Fin 3 := fun i => i.elim0
  let raw (n : ℕ) := correctionRelativeSourceMass U (0 : Fin (n+2)) types κ s
  let ordinary (n : ℕ) := ∑' z, raw n z
  let Q (n : ℕ) := (ρ * Real.sqrt s)^(n+2) * ordinary n / s^2
  have hraw₀ n z : 0 ≤ raw n z := by
    unfold raw correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  have hOrd₀ (n : ℕ) : 0 ≤ ordinary n := tsum_nonneg (hraw₀ n)
  have he (n : ℕ) : 0 < ρ^(n+2) * s^(((n+2 : ℕ) : ℝ)/2-2) := by positivity
  have hsector : Summable (correctionSectorRow U types κ ρ s) := hSector (by omega) types
  have hFib := (summable_sigma_of_nonneg
    (fun z : Σ n, CorrectionPositiveWord n 0 => mul_nonneg (he z.1).le (hraw₀ z.1 z.2))).mp hsector
  have hRaw n : Summable (raw n) := (summable_mul_left_iff (he n).ne').mp (hFib.1 n)
  have hEq (n : ℕ) : (∑' z, correctionSectorRow U types κ ρ s ⟨n,z⟩) = Q n := by
    unfold Q correctionSectorRow
    simp only [tsum_mul_left]
    unfold ordinary
    rw [← vacuumPlanar_sectorEngineering_eq n hs ρ]
    ring
  have hQ : Summable Q := hFib.2.congr hEq
  have hQsum : (∑' n, Q n) = ∑' z, correctionSectorRow U types κ ρ s z := by
    rw [hsector.tsum_sigma]
    exact tsum_congr fun n => (hEq n).symm
  have hx : 0 ≤ x := (tsum_nonneg (fun n => div_nonneg
    (mul_nonneg (by positivity) (hOrd₀ n)) (sq_nonneg _))).trans
      (show (∑' n, Q n) ≤ x by rw [hQsum]; exact hOrd.le)
  obtain ⟨B,hB,hBmass,hMark⟩ := bulkVacuumRawChild_degreeBudget_of_sectorMass U κ hρ hs
    (fun _ h₂ => hSector h₂)
  have hBsum : Summable (fun n => (8 * Real.sqrt (Cgram*s))^(n+2) * B n) := by
    have hroot : 8 * Real.sqrt (Cgram*s) ≤ ρ * Real.sqrt s := by
      rw [Real.sqrt_mul hg.le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hρg (Real.sqrt_nonneg s)
    have hB' := hBmass.mul_left (s^2)
    apply hB'.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg (by positivity) _) (hB n))
    intro n
    change _ ≤ s^2 * ((ρ * Real.sqrt s)^(n+2) / s^2 * B n)
    have hc (R : ℝ) : s^2 * (R / s^2) = R := by field_simp [hs.ne']
    rw [← mul_assoc, hc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hroot _) (hB n)
  obtain ⟨τ,A,ht,ht₁,hA,hAx,hAQ,hAB⟩ := vacuumPlanar_rawMarkedReserve ordinary B hOrd₀ hB
    hρ.le hQ (hQsum.trans_lt hOrd) hBsum
  have hTransport (n f : ℕ) (hf : f = n+2) (pin : Fin f) (hpin : pin.val = 0) :
      Summable (correctionRelativeSourceMass U pin types κ s) ∧
        (∑' z, correctionRelativeSourceMass U pin types κ s z) ≤ ordinary n := by
    subst f
    have he : pin = (0 : Fin (n+2)) := Fin.ext hpin
    subst pin
    exact ⟨hRaw n,le_rfl⟩
  have hChild r (owner : Fin 2 → Fin (r+1)) (d : SourceRGVacuumColorDatum (r+1))
      (i : Fin (r+1)) (typ : Fin 2 → Fin 3) :
      let child := bulkVacuumRawChild U κ s owner d i typ
      Summable child ∧ (∑' y, child y) ≤ ((d.family.words i).length.factorial : ℝ) *
        (if i ∈ Finset.univ.image owner then B (d.degree i) else ordinary (d.degree i)) := by
    intro child
    by_cases hi : i ∈ Finset.univ.image owner
    · simpa only [ite_eq_left hi] using hMark r owner d i hi typ
    · let I := {j : Fin 2 // owner j = i}
      have hI : Fintype.card I = 0 := Fintype.card_eq_zero_iff.mpr
        ⟨fun j => hi (Finset.mem_image.mpr ⟨j.val,Finset.mem_univ _,j.property⟩)⟩
      simp only [ite_eq_right hi]
      apply bulkVacuumRawChild_relativeMass_le_of_orderedMass U κ hs owner d i typ
        (fun _ => ordinary (d.degree i))
      intro l typ' hl
      rw [hI] at hl
      subst l
      have ht : typ' = types := funext fun j => j.elim0
      subst typ'
      exact hTransport (d.degree i) (d.family.words i).length (d.length i) _ rfl
  let lam := max (Cpoint/Cgram) (Cint/Cgram)
  let C := x * (2 * τ⁻¹)^2 / (1 - 2 * lam * x)
  let a := κ / Real.sqrt 2
  have ha : 0 < a := div_pos hκ (by positivity)
  have hC : 0 ≤ C := div_nonneg (by positivity) (sub_nonneg.mpr hsmall.le)
  let e : CoefficientRgEdge := (0, i)
  let f (z : Pt) : CoefficientRgEdge := (-z, t)
  let row (z : Pt) (j : BulkVacuumRowIndex 2) := bulkVacuumBBFRow g U [e, f z] j
  have hRow (z : Pt) :
      Summable (fun j => ‖row z j‖) ∧
        (∑' j, ‖row z j‖) ≤ C * Real.exp (-(a * Real.sqrt s) * Real.sqrt (firstIntegrationLatticeLength z)) := by
    let δ := coefficientRgEdgeTupleDiameter ([e, f z] : SourceWord).get
    have hDiameter : firstIntegrationLatticeLength z ≤ δ := by
      unfold δ
      rw [coefficientRgEdgeTupleDiameter, dite_eq_right (show ([e, f z] : SourceWord).length ≠ 0 by simp)]
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ ((0,1) : Fin 2 × Fin 2)))
      simp [e, f, firstIntegrationLatticeLength, rgIntegerDisplacement, momentumNorm, List.get]
    have hWeight : a * Real.sqrt s * Real.sqrt (firstIntegrationLatticeLength z) ≤ a * Real.sqrt (s * δ) := by
      rw [mul_assoc, ← Real.sqrt_mul hs.le]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hDiameter hs.le)) ha.le
    have h := vacuumPlanar_bulkVacuumBBFRows_repeatedMass_of_rawReserve g U G hpoint hp hρ hρg
      hU ordinary B A hOrd₀ hB hA ht ht₁ hx hAx hAQ hAB e (f z) hsmall
      (fun r owner d l => hChild r owner d l _)
    simpa only [neg_mul] using strip_image_weight (row z) hC hWeight h
  have hDecay := summable_exp_neg_mul_sqrt_latticeLength (mul_pos ha (Real.sqrt_pos.mpr hs))
  refine (summable_prod_of_nonneg (fun j : Pt × BulkVacuumRowIndex 2 =>
    norm_nonneg (row j.1 j.2))).mpr ⟨fun z => (hRow z).1, ?_⟩
  exact (hDecay.mul_left C).of_nonneg_of_le (fun z => tsum_nonneg fun j => norm_nonneg (row z j))
    (fun z => (hRow z).2)

end TiltedIsing.Impl.RG.Packet3
