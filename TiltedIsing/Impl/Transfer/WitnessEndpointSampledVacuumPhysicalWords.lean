-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuumAnchoredWords
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartOrder
import TiltedIsing.Impl.RG.JetKernelOneStepRowTransport
import Mathlib.Tactic

/-! # Physical normalization of complete marked vacuum words -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Allocate the engineering normalization to one complete input row.
The marked row uses the same scaling as an ordinary row regardless of
its dependence on the distinguished insertion site (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
@[expose] noncomputable def witnessEndpointRescaledVacuumRow
    {L : Type*} {n : ℕ} (s ρ : ℝ) (K : (Fin n → JetLeg) → (Fin n → L) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → L) : ℂ :=
  ((ρ * Real.sqrt s : ℝ) : ℂ) ^ n * ((∏ j, (s : ℂ) ^ (α j).2.order) * K α x)

set_option backward.isDefEq.respectTransparency false in
/-- For a fixed complete vacuum word, the sampled physical pairing and
the unit Gram pairing give the same weighted cumulant after restoring
the engineering factors. This works for the absolute marked input row
as well as the translation-relative ordinary rows (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledVacuumWord_eq_rescaled
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hc : 0 < cGram)
    {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (heven : ∀ i, Even (a.words i).length)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (y : Fin (q + q + 0) → JetLeg × Q[Γ])
    (hblack : ∀ i : Fin q, (y (Fin.castAdd 0 (Fin.castAdd q i))).1.1.val % 2 = 0)
    (hwhite : ∀ i : Fin q, (y (Fin.castAdd 0 (Fin.natAdd q i))).1.1.val % 2 = 1) :
    let z (i : Fin (q + q)) := y (Fin.castAdd 0 i)
    let Cp := jetKernelOneStepCovariance (fun l m => finiteVolumeBBFGridPairing Γ τ g
      (finiteVolumeBBFSiteLeg Γ l) (finiteVolumeBBFSiteLeg Γ m)) z
    let Cu := jetKernelOneStepCovariance (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)) z
    let Ku := fun i => witnessEndpointRescaledVacuumRow s ρ (K i)
    jetKernelOneStepInputProduct a K y * renormalizedVertexCumulant a Cp =
      ((cGram : ℂ) / (ρ : ℂ)^2)^q *
        (jetKernelOneStepInputProduct a Ku y * renormalizedVertexCumulant a Cu) := by
  intro z Cp Cu Ku
  let t (l : JetLeg × Q[Γ]) := (s : ℂ) ^ l.1.2.order
  let black (i : Fin q) := z (Fin.castAdd q i)
  let white (i : Fin q) := z (Fin.natAdd q i)
  let c : ℂ := ((cGram * s : ℝ) : ℂ)
  let u i := c * t (black i)
  let v i := t (white i)
  have hC : Cp = fun i j => u i * v j * Cu i j := by
    apply Matrix.ext
    intro i j
    change finiteVolumeBBFGridPairing Γ τ g (finiteVolumeBBFSiteLeg Γ (black i))
      (finiteVolumeBBFSiteLeg Γ (white j)) = _
    rw [finiteVolumeBBFGridPairing_eq_scaled_unit Γ τ g s (cGram * s) hs
      (mul_pos hc hs) _ _ (hblack i) (hwhite j)]
    push_cast
    rw [pow_add]
    simp only [u, v, t, c, Cu, jetKernelOneStepCovariance, black, white, z,
      Complex.ofReal_mul, mul_assoc]
  let e : ℂ := ((ρ * Real.sqrt s : ℝ) : ℂ)
  have hlen : (∑ i, (a.words i).length) = q + q + 0 := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr a.wordSlotsEquiv
  have he : e ^ 2 = (ρ : ℂ) ^ 2 * (s : ℂ) := by
    have hsq : (↑(Real.sqrt s) : ℂ)^2 = (s : ℂ) := by exact_mod_cast Real.sq_sqrt hs.le
    simp only [e, Complex.ofReal_mul, mul_pow, hsq]
  have hep : e ^ (q + q + 0) = ((ρ : ℂ)^2 * (s : ℂ))^q := by
    rw [show q + q + 0 = 2 * q by omega, pow_mul, he]
  have hflat : (∏ i, ∏ j : Fin (a.words i).length, t (y ((a.words i).get j))) =
      ∏ j, t (y j) := by
    simpa only [Function.comp_apply] using jetKernelOneStep_prod_occurrences a (t ∘ y)
  have hK : jetKernelOneStepInputProduct a Ku y =
      ((ρ : ℂ)^2 * (s : ℂ))^q * ((∏ j, t (y j)) * jetKernelOneStepInputProduct a K y) := by
    change (∏ i, e ^ (a.words i).length *
      ((∏ j : Fin (a.words i).length, t (y ((a.words i).get j))) *
        K i (fun j => (y ((a.words i).get j)).1) (fun j => (y ((a.words i).get j)).2))) = _
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hlen,
      hflat, hep]
    rfl
  have hUV : (∏ i, u i) * ∏ j, v j = c^q * ∏ j, t (y j) := by
    simp only [u, v, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_assoc, Fin.prod_univ_add, Fin.prod_univ_zero, mul_one, black, white, z]
  rw [hC, jetKernelOneStep_cumulant_row_column a heven, hUV, hK]
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hfactor : ((cGram : ℂ) / (ρ : ℂ)^2)^q * (((ρ : ℂ)^2 * (s : ℂ))^q) = c^q := by
    rw [← mul_pow]
    congr 1
    dsimp only [c, Complex.ofReal_mul]
    push_cast
    field_simp
  rw [← hfactor]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Bound the physical absolute sum over compatible assignments in a
fixed vacuum colour class. The root may be any marked slot. The
engineering rescaling, Gram estimate and logarithmic factorial give
the coefficient of the geometric colour-class majorant
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledVacuumColourWordMass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hcGram : 0 < cGram) (hΛ : 0 ≤ Λ)
    (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1)
    {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (heven : ∀ i, Even (a.words i).length)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (anchor : Q[Γ])
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (N : Fin (r + 1) → ℝ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) :
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, (∑' x, ‖J (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
    (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    let Ku := fun i => witnessEndpointRescaledVacuumRow s ρ (K i)
    let W (i : Fin (r + 1)) (y : Fin (a.words i).length → JetLeg × Q[Γ]) :=
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y j).2)
    (∀ i, i ≠ root →
      (∑ y : {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0},
        W i y.val * ‖Ku i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ N i) →
    ((∑ y : Fin (a.words root).length → JetLeg × Q[Γ],
        ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor (fun j => (y j).2))) *
          ‖Ku root (fun j => (y j).1) (fun j => (y j).2)‖) ≤ N root) →
    let good (y : Fin (q + q + 0) → JetLeg × Q[Γ]) :=
      (∀ i : Fin q, (y (Fin.castAdd 0 (Fin.castAdd q i))).1.1.val % 2 = 0) ∧
      (∀ i : Fin q, (y (Fin.castAdd 0 (Fin.natAdd q i))).1.1.val % 2 = 1)
    let C (y : Fin (q + q + 0) → JetLeg × Q[Γ]) :=
      jetKernelOneStepCovariance (fun l m => finiteVolumeBBFGridPairing Γ τ g
        (finiteVolumeBBFSiteLeg Γ l) (finiteVolumeBBFSiteLeg Γ m)) (fun i => y (Fin.castAdd 0 i))
    (∑ y ∈ Finset.univ.filter good,
      ‖((r + 1).factorial : ℂ)⁻¹ *
        (jetKernelOneStepInputProduct a K y * renormalizedVertexCumulant a (C y))‖) ≤
      (s ^ 2 * (Λ / 2) ^ r / (r + 1)) * ∏ i, N i := by
  intro J hline hJ hA hB Ku W hrelative hmarked good C
  have ht (t : Q[Γ]) (l m : JetLeg × Q[Γ]) :
      J (l.1, l.2 + t) (m.1, m.2 + t) = J l m := by
    simp only [J, finiteVolumeJetBBFUnitPairing, add_sub_add_right_eq_sub]
  have hKu (i : Fin (r + 1)) (hi : i ≠ root)
      (α : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → Q[Γ]) (t : Q[Γ]) :
      ‖Ku i α (fun j => x j + t)‖ = ‖Ku i α x‖ := by
    simp only [Ku, witnessEndpointRescaledVacuumRow, norm_mul, hK i hi]
  have hb := witnessEndpoint_quotientAnchoredVacuumWordMass_normalized_le Γ a J ht κ s Λ
    hκ hs hΛ hline root pivot anchor Ku hKu N A B hJ hA hB heven ρ cGram hρ hcGram.le
    hreserve hrelative hmarked
  refine (le_of_eq (Finset.sum_congr rfl ?_)).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _)).trans hb)
  intro y hy
  have h := Finset.mem_filter.mp hy |>.2
  change _ = ‖(((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q) *
    (jetKernelOneStepInputProduct a Ku y * renormalizedVertexCumulant a
      (jetKernelOneStepCovariance J (fun i => y (Fin.castAdd 0 i))))‖
  rw [witnessEndpoint_sampledVacuumWord_eq_rescaled Γ τ g ρ s cGram hρ hs hcGram
    a heven K y h.1 h.2, mul_assoc]

end TiltedIsing.Impl.Transfer
