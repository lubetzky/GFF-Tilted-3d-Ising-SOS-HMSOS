-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumGridOrderDefect
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumPlanarBound
import Mathlib.Tactic

/-! # Absolute mass of the unphased planar vacuum coefficient -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

private theorem planarVacuumDatum_le_of_external_eq_zero
    {p : Fin 2 → ℝ × ℝ} (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hGram : 0 ≤ cGram) (hΛ : 0 ≤ Λ)
    (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (htrans : ∀ t l m, G (l.1, l.2 + t) (m.1, m.2 + t) = G l m)
    (A B : JetLeg × (ℤ × ℤ) → H)
    (hG : ∀ l m, G l m = ⟪A l, B m⟫_ℂ) (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1)
    (hlineSum : ∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z))
    (hline : ∀ l m, (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z) ≤ Λ / s ^ 2)
    {r q n : ℕ} (hn : n = 0) (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (degree : Fin (r + 1) → ℕ) (hlen : ∀ i, (a.words i).length = degree i + 2)
    (heven : ∀ i, Even (degree i + 2))
    (col : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool)
    (bulk : Fin (r + 1) → JetKernel p) (hbulk : ∀ i, (bulk i).FiniteAt κ ρ s) :
    let V (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → ℤ × ℤ) :=
      witnessLastModeLiftedVacuumRow (bulk i) θ ρ s (degree i) (col i)
        (α ∘ (finCongr (hlen i)).symm) (x ∘ (finCongr (hlen i)).symm)
    let M (i : Fin (r + 1)) :=
      (ρ ^ (degree i + 2) * s ^ (((degree i + 2 : ℕ) : ℝ) / 2 - 2)) *
        ((bulk i).maskedDegreeNorm κ s (degree i) (jetKernelOneStepWordColorMask (col i))).toReal
    let X := {z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) // (z ((a.words root).get (pivot root))).2 = 0}
    let P (z : X) := jetKernelOneStepInputProduct a V z.val *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance G (fun j => z.val (Fin.castAdd n j)))
    let factor : ℂ := ((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q
    Summable (fun z => ‖P z‖) ∧ ‖factor * ∑' z, P z‖ ≤
      s ^ 2 * (∏ i, M i) * witnessLastModeVacuumBranching Λ r := by
  subst n
  exact witnessLastMode_planarVacuumDatum_le θ hθ κ ρ s cGram Λ hκ hρ hs hGram hΛ hreserve
    G htrans A B hG hA hB hlineSum hline a root pivot degree hlen heven col bulk hbulk

/-- The unphased planar vacuum coefficient has the bulk mass bound
for every complete degree and colour, including order one. -/
theorem witnessLastMode_planarVacuumColour_le
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ κ' ρ c₁ cΓ cGram Λ : ℝ)
    (g : Fin 2 → ℝ × ℝ → ℂ) (hg : SourceRGShellBounds D k κ c₁ cΓ g) (hcost : cΓ ≤ cGram)
    (hκ' : 0 ≤ κ') (hρ : 0 < ρ) (hΛ : 0 ≤ Λ)
    (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1)
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (degree : Fin (r + 1) → ℕ)
    (heven : ∀ i, Even (degree i + 2))
    (col : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool)
    (bulk : Fin (r + 1) → JetKernel p) :
    let s := infraredScale D.shell k
    let G := jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value
    (∀ i, (bulk i).FiniteAt κ' ρ s) →
    (∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ' s z)) →
    (∀ l m, (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ' s z) ≤ Λ / s ^ 2) →
    let M (i : Fin (r + 1)) :=
      (ρ ^ (degree i + 2) * s ^ (((degree i + 2 : ℕ) : ℝ) / 2 - 2)) *
        ((bulk i).maskedDegreeNorm κ' s (degree i) (jetKernelOneStepWordColorMask (col i))).toReal
    ‖witnessLastModePlanarVacuumColour D g ρ s cGram degree col bulk‖ ≤
      s ^ 2 * (∏ i, M i) * witnessLastModeVacuumBranching Λ r := by
  intro s G hbulk hsum hline M
  let slot := (jetKernelOneStepInputEnum (fun i => degree i + 2)).symm
  let role := firstTreeChoiceRole (fun j => col (slot j).1 (slot j).2) Finset.univ
  let n := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  by_cases hb : firstTreeRoleCount role .fastWhite = q
  · let θ : AddChar (ℤ × ℤ) ℂ := 1
    have hθ (z : ℤ × ℤ) : ‖θ z‖ = 1 := by simp [θ]
    let τ := finiteVolumeBBFFlavorTwist p θ
    let G' := fun l m : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - m.2) * G l m
    have hτ (w : Fin 2) (z : ℤ × ℤ) : ‖τ w z‖ = 1 := by
      change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) z * θ z‖ = 1
      rw [norm_mul, hθ, mul_one]
      exact Complex.norm_exp_I_mul_ofReal _
    have hnorm (l m : JetLeg × (ℤ × ℤ)) : ‖G' l m‖ = ‖G l m‖ := by
      simp only [G', norm_mul, hτ, one_mul]
    obtain ⟨H, hgroup, hspace, A, B, hG, hA, hB⟩ :=
      sourceRGShellBounds_gaugedBulk_unit_gram D k κ c₁ cΓ cGram g hg hcost τ hτ
    letI := hgroup
    letI := hspace
    have htrans (t : ℤ × ℤ) (l m : JetLeg × (ℤ × ℤ)) :
        G' (l.1, l.2 + t) (m.1, m.2 + t) = G' l m := by
      simp only [G', G, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing,
        sourceRGShellPairing, jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing,
        add_sub_add_right_eq_sub]
    have hn : n = 0 := witnessLastMode_vacuumRole_external_eq_zero (fun j => col (slot j).1 (slot j).2)
    let σ := firstTreeBalancedRoleEnum role hb
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily (fun i => degree i + 2)) σ
    let hlen (i : Fin (r + 1)) : (a.words i).length = degree i + 2 := by
      simp only [a, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
        jetKernelOneStepInputWords, List.length_map, List.length_ofFn]
    let pivot (i : Fin (r + 1)) := (finCongr (hlen i).symm) 0
    let X := {z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) //
      (z ((a.words 0).get (pivot 0))).2 = 0}
    let factor : ℂ := ((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q
    let U (i : Fin (r + 1)) (l : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → ℤ × ℤ) :=
      let e := (finCongr (hlen i)).symm
      let α := l ∘ e
      ((degree i + 2).factorial : ℂ)⁻¹ *
        (((ρ ^ (degree i + 2) * (Real.sqrt s) ^ (degree i + 2) : ℝ) : ℂ) *
          (s : ℂ) ^ jetWordOrder α) *
        (if jetKernelOneStepWordColorMask (col i) α then
          (bulk i).value (degree i + 2) α (x ∘ e) else 0)
    have h := (planarVacuumDatum_le_of_external_eq_zero θ hθ κ' ρ s cGram Λ hκ' hρ hs
      (S.gram_pos.le.trans hcost) hΛ hreserve G' htrans A B hG hA hB
      (fun l m => by simpa only [hnorm] using hsum l m)
      (fun l m => by simpa only [hnorm] using hline l m)
      hn a 0 pivot degree hlen heven col bulk hbulk).2
    have heq : factor * (∑' z : X, jetKernelOneStepInputProduct a
        (fun i l x => witnessLastModeLiftedVacuumRow (bulk i) θ ρ s (degree i) (col i)
          (l ∘ (finCongr (hlen i)).symm) (x ∘ (finCongr (hlen i)).symm)) z.val *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance G'
          (fun j => z.val (Fin.castAdd n j)))) =
        factor * (∑' z : X, jetKernelOneStepInputProduct a U z.val *
          renormalizedVertexCumulant a (jetKernelOneStepCovariance G
            (fun j => z.val (Fin.castAdd n j)))) := by
      apply congrArg (factor * ·)
      apply tsum_congr
      intro z
      exact witnessLastMode_vacuumMaskedCumulant_eq_unphased θ hθ D g ρ s cGram hn a degree hlen
        heven col bulk z.val
        (witnessLastMode_vacuumMask_balancedColours degree col hb (fun j => (z.val j).1))
    dsimp only at h
    rw [heq] at h
    dsimp only [role, slot, q] at hb
    simpa only [witnessLastModePlanarVacuumColour, dite_eq_left hb] using h
  · dsimp only [role, slot, q] at hb
    simp only [witnessLastModePlanarVacuumColour, dite_eq_right hb, norm_zero]
    have hbr : 0 ≤ witnessLastModeVacuumBranching Λ r := by
      unfold witnessLastModeVacuumBranching
      split_ifs <;> positivity
    exact mul_nonneg (mul_nonneg (sq_nonneg s)
      (Finset.prod_nonneg fun i _ => by dsimp [M]; positivity)) hbr

end TiltedIsing.Impl.Transfer
