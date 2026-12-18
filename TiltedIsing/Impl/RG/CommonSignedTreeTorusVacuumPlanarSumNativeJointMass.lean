-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumNativeRawReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionSectorEnvelope
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import Mathlib.Tactic

/-! # Joint native summability from ordinary and marked relative sectors -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51

private theorem vacuumPlanar_sectorEngineering_eq (n : ℕ) {s : ℝ} (hs : 0 < s) (ρ : ℝ) :
    (ρ * Real.sqrt s)^(n+2) / s^2 = ρ^(n+2) * s^(((n+2 : ℕ) : ℝ)/2-2) := by
  rw [← initialOutgoingEngineering_eq _ hs]
  simp only [mul_pow, div_eq_mul_inv]
  ring

private theorem vacuumPlanar_rawMarkedReserve
    {ρ s Cgram x : ℝ} (ordinary B : ℕ → ℝ)
    (hOrd₀ : ∀ n, 0 ≤ ordinary n) (hB : ∀ n, 0 ≤ B n) :
    let Q (n : ℕ) := (ρ * Real.sqrt s)^(n+2) * ordinary n / s^2
    let P (n : ℕ) := (8 * Real.sqrt (Cgram*s))^(n+2) * B n
    0 ≤ ρ → Summable Q → (∑' n, Q n) < x → Summable P →
    ∃ (t : ℝ) (A : ℕ → ℝ), 0 < t ∧ t ≤ 1 ∧ Summable A ∧ (∑' n, A n) ≤ x ∧
      (∀ n, Q n ≤ A n) ∧ (∀ n, (8 * Real.sqrt (Cgram*s))^(n+2) * (t * B n) ≤ A n) := by
  intro Q P hρ hQ hOrd hP
  let M := ∑' n, P n
  let q := ∑' n, Q n
  let t := min 1 ((x-q) / (1+M))
  let A (n : ℕ) := Q n + t * P n
  have hP₀ (n : ℕ) : 0 ≤ P n := mul_nonneg (by positivity) (hB n)
  have hQ₀ (n : ℕ) : 0 ≤ Q n :=
    div_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hρ (Real.sqrt_nonneg _)) _) (hOrd₀ n)) (sq_nonneg _)
  have hM : 0 ≤ M := tsum_nonneg hP₀
  have ht : 0 < t := lt_min one_pos (div_pos (sub_pos.mpr hOrd) (by positivity))
  have hT : t * M ≤ x-q := by
    calc
      _ ≤ t * (1+M) := mul_le_mul_of_nonneg_left (by linarith) ht.le
      _ ≤ x - q := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨t,A,ht,min_le_left _ _,hQ.add (hP.mul_left t),?_,?_,?_⟩
  · unfold A
    rw [hQ.tsum_add (hP.mul_left t), tsum_mul_left]
    change q + t*M ≤ x
    linarith
  · exact fun n => le_add_of_nonneg_right (mul_nonneg ht.le (hP₀ n))
  · intro n
    dsimp only [A, P]
    rw [mul_left_comm]
    exact le_add_of_nonneg_left (hQ₀ n)

/-- Joint absolute summability of the native vacuum with a raw
envelope. The three input sectors use all relative coordinates and the
original source types. The ordinary sector alone must be small. -/
theorem vacuumPlanar_bulkVacuum_jointMass_of_rawSectors
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    {κ ρ s Cint Cgram Cpoint H lo x : ℝ} (hκ : 0 < κ) (hH : 0 < H) (hlo : 0 < lo)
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
    (T : RGTorusShape) (hshape : rgTorusShapeNorm T ≤ H)
    (hsize : lo ≤ (T.scale : ℝ) * s) (e : CoefficientRgEdge) :
    let Γ := torusFirstStepModePeriodLattice T
    let word (γ : Γ) : SourceWord := [e,(repeatedSourceImageEquiv Γ e γ).val]
    Summable (fun j : Γ × BulkVacuumRowIndex 2 => ‖bulkVacuumBBFRow g U (word j.1) j.2‖) := by
  intro Γ word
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
  obtain ⟨t,A,ht,ht₁,hA,hAx,hAQ,hAB⟩ := vacuumPlanar_rawMarkedReserve ordinary B hOrd₀ hB
    hρ.le hQ (hQsum.trans_lt hOrd) hBsum
  obtain ⟨_,_,_,_,hRows⟩ := bulkVacuumBBFRows_repeatedImages_of_weightedMass
    (div_pos hκ (by positivity : 0 < Real.sqrt 2)) hH hlo
  let lam := max (Cpoint/Cgram) (Cint/Cgram)
  let Z := x * (2 * t⁻¹)^2 / (1 - 2 * lam * x)
  have hZ : 0 ≤ Z := div_nonneg (mul_nonneg hx (sq_nonneg _)) (sub_nonneg.mpr hsmall.le)
  apply (hRows g U T hshape s hs hsize e Z hZ ?_).1
  intro γ
  let f := (repeatedSourceImageEquiv Γ e γ).val
  have hword : ([e,f] : SourceWord).get = Fin.cons e (fun _ : Fin 1 => f) := by
    funext j
    fin_cases j <;> rfl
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
  have h := vacuumPlanar_bulkVacuumBBFRows_repeatedMass_of_rawReserve g U G hpoint hp hρ hρg
    hU ordinary B A hOrd₀ hB hA ht ht₁ hx hAx hAQ hAB e f hsmall
    (fun r owner d i => hChild r owner d i _)
  dsimp only at h
  rw [hword] at h
  exact h

/-- Apply the native estimate to the specific expanded correction
coefficient used in the common-window limit. -/
theorem vacuumPlanar_expandedCorrection_joint_summable_of_sectorMass
    {p : Fin 2 → ℝ × ℝ} (gc g : JetKernelOneStepPairingData p) (E : SourceWord → Raw)
    {κ ρ s Cint Cgram Cpoint H lo x : ℝ} (hκ : 0 < κ) (hH : 0 < H) (hlo : 0 < lo)
    (G : JetKernelTreeShellControl g κ s Cint Cgram)
    (hpoint : ∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ s (a.2 - b.2) ≤
      Cpoint * s ^ (1 + (a.1.2.order + b.1.2.order)))
    (hp : 0 ≤ Cpoint) (hρ : 0 < ρ) (hρg : 8 * Real.sqrt Cgram ≤ ρ)
    (hsmall : 2 * max (Cpoint/Cgram) (Cint/Cgram) * x < 1)
    (T : RGTorusShape) (hshape : rgTorusShapeNorm T ≤ H)
    (hsize : lo ≤ (T.scale : ℝ) * s) (e : CoefficientRgEdge) :
    let B := vacuumPlanarCorrectedCoefficientEnvelope gc E
    let Γ := torusFirstStepModePeriodLattice T
    let word (γ : Γ) : SourceWord := [e,(repeatedSourceImageEquiv Γ e γ).val]
    (∀ u t n α z,
      ‖B (u.map (fun a => (a.1 + selectedPatchFourierCoord t,a.2))) n α (fun i => z i+t)‖ =
        ‖B u n α z‖) →
    (∀ {m : ℕ}, m ≤ 2 → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow B typ κ ρ s)) →
    (∑' z, correctionSectorRow B (fun i : Fin 0 => i.elim0) κ ρ s z) < x →
    Summable (fun j : Γ × BulkVacuumRowIndex 2 => ‖bulkVacuumBBFRow g B (word j.1) j.2‖) := by
  intro B Γ word hTranslate hSector hOrd
  exact vacuumPlanar_bulkVacuum_jointMass_of_rawSectors g B hκ hH hlo G hpoint hp hρ hρg
    hTranslate hSector hOrd hsmall T hshape hsize e

end TiltedIsing.Impl.RG.Packet3

