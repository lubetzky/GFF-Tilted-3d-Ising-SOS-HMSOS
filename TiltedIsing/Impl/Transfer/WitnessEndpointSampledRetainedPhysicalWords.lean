-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuumPhysicalWords
import TiltedIsing.Impl.Transfer.WitnessEndpointQuotientAnchoredMass
import Mathlib.Tactic

/-! # Engineering weights of retained sampled words -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The full outgoing leg weight transfers the sampled signed cumulant
to the unit Gram pairing at fixed complete input and retained labels.
Each fast pair contributes `cGram / ρ²` and the external derivative
weights stay attached to their actual outgoing legs (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledRetainedWord_eq_rescaled
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hc : 0 < cGram)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (y : Fin (q + q + n) → JetLeg × Q[Γ])
    (hblack : ∀ i : Fin q, (y (Fin.castAdd n (Fin.castAdd q i))).1.1.val % 2 = 0)
    (hwhite : ∀ i : Fin q, (y (Fin.castAdd n (Fin.natAdd q i))).1.1.val % 2 = 1) :
    let z (i : Fin (q + q)) := y (Fin.castAdd n i)
    let Cp := jetKernelOneStepCovariance (fun l m => finiteVolumeBBFGridPairing Γ τ g
      (finiteVolumeBBFSiteLeg Γ l) (finiteVolumeBBFSiteLeg Γ m)) z
    let Cu := jetKernelOneStepCovariance (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)) z
    let Ku := fun i => witnessEndpointRescaledVacuumRow s ρ (K i)
    let out (i : Fin n) := y (Fin.natAdd (q + q) i)
    let outWeight := (((ρ * Real.sqrt s : ℝ) : ℂ) ^ n) *
      ∏ i, (s : ℂ) ^ (out i).1.2.order
    outWeight * (jetKernelOneStepInputProduct a K y * renormalizedVertexCumulant a Cp) =
      ((cGram : ℂ) / (ρ : ℂ)^2)^q *
        (jetKernelOneStepInputProduct a Ku y * renormalizedVertexCumulant a Cu) := by
  intro z Cp Cu Ku out outWeight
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
  have hlen : (∑ i, (a.words i).length) = q + q + n := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr a.wordSlotsEquiv
  have he : e ^ 2 = (ρ : ℂ) ^ 2 * (s : ℂ) := by
    have hsq : (↑(Real.sqrt s) : ℂ)^2 = (s : ℂ) := by exact_mod_cast Real.sq_sqrt hs.le
    simp only [e, Complex.ofReal_mul, mul_pow, hsq]
  have hep : e ^ (q + q + n) = ((ρ : ℂ)^2 * (s : ℂ))^q * e ^ n := by
    rw [show q + q = 2 * q by omega, pow_add, pow_mul, he]
  have hflat : (∏ i, ∏ j : Fin (a.words i).length, t (y ((a.words i).get j))) =
      ∏ j, t (y j) := by
    simpa only [Function.comp_apply] using jetKernelOneStep_prod_occurrences a (t ∘ y)
  have hK : jetKernelOneStepInputProduct a Ku y =
      (((ρ : ℂ)^2 * (s : ℂ))^q * e ^ n) *
        ((∏ j, t (y j)) * jetKernelOneStepInputProduct a K y) := by
    change (∏ i, e ^ (a.words i).length *
      ((∏ j : Fin (a.words i).length, t (y ((a.words i).get j))) *
        K i (fun j => (y ((a.words i).get j)).1) (fun j => (y ((a.words i).get j)).2))) = _
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hlen,
      hflat, hep]
    rfl
  have hUV : (∏ i, u i) * ∏ j, v j = c^q * ∏ j, t (z j) := by
    simp only [u, v, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_assoc, Fin.prod_univ_add, black, white]
  rw [hC, jetKernelOneStep_cumulant_row_column a heven, hUV, hK]
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hfactor : ((cGram : ℂ) / (ρ : ℂ)^2)^q * (((ρ : ℂ)^2 * (s : ℂ))^q) = c^q := by
    rw [← mul_pow]
    congr 1
    dsimp only [c, Complex.ofReal_mul]
    push_cast
    field_simp
  rw [Fin.prod_univ_add (fun j => t (y j)), ← hfactor]
  change (e ^ n * ∏ i, t (out i)) * _ = _
  ring

/-- Halving the chart scale costs at most four in the anchored spatial
weight, including the outgoing (s^{-2}) normalization. The exponent
uses the positions of the actual surviving word together with its source
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledRetainedAnchorWeight_half_le
    (Γ : AddSubgroup (ℤ × ℤ)) (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s)
    {n : ℕ} (anchor : Q[Γ]) (out : Fin n → Q[Γ]) :
    ((s / 2) ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ (s / 2) (Fin.cons anchor out) ≤
      4 * ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor out)) := by
  let x : Fin (n + 1) → Q[Γ] := Fin.cons anchor out
  have hd : 0 ≤ finiteVolumeJetDiameter Γ x := NNReal.coe_nonneg _
  have hspatial : finiteVolumeJetBBFPositionWeight Γ κ (s / 2) x ≤
      finiteVolumeJetBBFPositionWeight Γ κ s x :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) hd)) hκ)
  have hscale : ((s / 2) ^ 2)⁻¹ = 4 * (s ^ 2)⁻¹ := by
    field_simp [hs.ne']
    norm_num
  rw [hscale, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hspatial (by positivity)) (by norm_num)

private theorem sampledRetainedHalfEngineering_le
    (ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (n d : ℕ) (z t : ℂ) :
    ‖((ρ * Real.sqrt (s / 2) : ℝ) : ℂ) ^ n * (((s / 2 : ℝ) : ℂ) ^ d) * z * t ^ n‖ ≤
      ‖((ρ * Real.sqrt s : ℝ) : ℂ) ^ n * ((s : ℂ) ^ d) * z *
        (t / (Real.sqrt 2 : ℝ)) ^ n‖ := by
  have hscale : ρ * Real.sqrt (s / 2) = (ρ * Real.sqrt s) / Real.sqrt 2 := by
    rw [Real.sqrt_div hs.le, mul_div_assoc]
  simp only [norm_mul, norm_pow, norm_div,
    Complex.norm_of_nonneg (by positivity : 0 ≤ ρ * Real.sqrt (s / 2)),
    Complex.norm_of_nonneg (by positivity : 0 ≤ ρ * Real.sqrt s),
    Complex.norm_of_nonneg (by positivity : 0 ≤ s / 2),
    Complex.norm_of_nonneg hs.le,
    Complex.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt 2)]
  calc
    _ ≤ (ρ * Real.sqrt (s / 2)) ^ n * s ^ d * ‖z‖ * ‖t‖ ^ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d)
          (by positivity)) (norm_nonneg _)) (by positivity)
    _ = _ := by rw [hscale, div_pow, div_pow]; ring

set_option backward.isDefEq.respectTransparency false in
/-- The sum of weighted absolute signed coefficients for one assigned
retained datum is controlled by the rooted spatial majorant. It uses
the outgoing scale (s/2) in the anchored position weight and keeps the
field factor `‖t‖ ^ n` explicit for the subsequent degree summation
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledRetainedColourWordMass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hcGram : 0 < cGram) (hΛ : 0 ≤ Λ)
    (t : ℂ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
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
        (W root y * finiteVolumeJetBBFLineWeight Γ κ s (anchor - (y (pivot root)).2)) *
          ‖Ku root (fun j => (y j).1) (fun j => (y j).2)‖) ≤ N root) →
    let good (y : Fin (q + q + n) → JetLeg × Q[Γ]) :=
      (∀ i : Fin q, (y (Fin.castAdd n (Fin.castAdd q i))).1.1.val % 2 = 0) ∧
      (∀ i : Fin q, (y (Fin.castAdd n (Fin.natAdd q i))).1.1.val % 2 = 1)
    let C (y : Fin (q + q + n) → JetLeg × Q[Γ]) :=
      jetKernelOneStepCovariance (fun l m => finiteVolumeBBFGridPairing Γ τ g
        (finiteVolumeBBFSiteLeg Γ l) (finiteVolumeBBFSiteLeg Γ m)) (fun i => y (Fin.castAdd n i))
    let out (y : Fin (q + q + n) → JetLeg × Q[Γ]) (i : Fin n) :=
      y (Fin.natAdd (q + q) i)
    let ext (u : ℝ) (y : Fin (q + q + n) → JetLeg × Q[Γ]) :=
      (((ρ * Real.sqrt u : ℝ) : ℂ) ^ n) * ∏ i, (u : ℂ) ^ (out y i).1.2.order
    let t' := t / (Real.sqrt 2 : ℝ)
    let G := ‖((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q * t' ^ n‖
    (∑ y ∈ Finset.univ.filter good,
      (((s / 2) ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ (s / 2)
        (Fin.cons anchor (fun i => (out y i).2))) *
      ‖((r + 1).factorial : ℂ)⁻¹ *
        (ext (s / 2) y *
          (jetKernelOneStepInputProduct a K y * renormalizedVertexCumulant a (C y))) *
          t ^ n‖) ≤
      (4 * G) * ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
        Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = i})) : ℝ) *
        ((∏ i, N i) * Λ ^ r)) := by
  intro J hline hJ hA hB Ku W hrelative hmarked good C out ext t' G
  have ht (x : Q[Γ]) (l m : JetLeg × Q[Γ]) :
      J (l.1, l.2 + x) (m.1, m.2 + x) = J l m := by
    simp only [J, finiteVolumeJetBBFUnitPairing, add_sub_add_right_eq_sub]
  have hKu (i : Fin (r + 1)) (hi : i ≠ root)
      (α : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → Q[Γ]) (u : Q[Γ]) :
      ‖Ku i α (fun j => x j + u)‖ = ‖Ku i α x‖ := by
    simp only [Ku, witnessEndpointRescaledVacuumRow, norm_mul, hK i hi]
  let V (_ : Fin n → JetLeg) (x : Fin n → Q[Γ]) :=
    (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor x)
  let M := jetKernelOneStepCompleteMajorant a J Ku 1 V
  have hbound := witnessEndpoint_quotientAnchoredMixedMajorant_le
    Γ a J ht κ s Λ hκ hs hΛ hline root pivot anchor Ku hKu N hrelative hmarked
  have hM (y : Fin (q + q + n) → JetLeg × Q[Γ]) : 0 ≤ M y := by
    unfold M jetKernelOneStepCompleteMajorant jetKernelOneStepWickMajorant
    apply mul_nonneg
    · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.exp_pos _).le)
        (norm_nonneg _)
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (norm_nonneg _) (by positivity)
  calc
    _ ≤ ∑ y ∈ Finset.univ.filter good, (4 * G) * M y := by
      apply Finset.sum_le_sum
      intro y hy
      obtain ⟨hb, hw⟩ := (Finset.mem_filter.mp hy).2
      let z (i : Fin (q + q)) := y (Fin.castAdd n i)
      let Cu := jetKernelOneStepCovariance J z
      have heq := witnessEndpoint_sampledRetainedWord_eq_rescaled Γ τ g ρ s cGram
        hρ hs hcGram a heven K y hb hw
      let physical := jetKernelOneStepInputProduct a K y * renormalizedVertexCumulant a (C y)
      let unit := jetKernelOneStepInputProduct a Ku y
      let fac := ((r + 1).factorial : ℂ)⁻¹
      let c := ((cGram : ℂ) / (ρ : ℂ)^2)^q
      change ext s y * physical = c * (unit * renormalizedVertexCumulant a Cu) at heq
      have hsp := witnessEndpoint_sampledRetainedAnchorWeight_half_le Γ κ s hκ hs
        anchor (fun i => (out y i).2)
      have hforest := jetKernelOneStep_cumulant_le_majorant a heven Cu
        (fun i => A (z (Fin.castAdd q i))) (fun i => B (z (Fin.natAdd q i))) 1
        zero_le_one (fun i j => hJ _ _) (fun i => hA _) (fun i => hB _)
      have hcoeff : ‖fac * (ext (s / 2) y * physical) * t ^ n‖ ≤
          G * (‖unit‖ * jetKernelOneStepWickMajorant a Cu 1) := by
        calc
          _ ≤ ‖fac * (ext s y * physical) * t' ^ n‖ := by
            let k := ∑ i, (out y i).1.2.order
            have he (u : ℝ) (v : ℂ) :
                fac * (ext u y * physical) * v ^ n =
                  (((ρ * Real.sqrt u : ℝ) : ℂ) ^ n) * (u : ℂ) ^ k *
                    (physical * fac) * v ^ n := by
              dsimp only [ext, k]
              rw [Finset.prod_pow_eq_pow_sum]
              ring
            rw [he (s / 2) t, he s t']
            exact sampledRetainedHalfEngineering_le ρ s hρ hs n
              (∑ i, (out y i).1.2.order) (physical * fac) t
          _ = G * (‖unit‖ * ‖renormalizedVertexCumulant a Cu‖) := by
            rw [heq]
            rw [show fac * (c * (unit * renormalizedVertexCumulant a Cu)) * t' ^ n =
              (fac * c * t' ^ n) * (unit * renormalizedVertexCumulant a Cu) by ring, norm_mul,
              norm_mul unit (renormalizedVertexCumulant a Cu)]
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hforest (norm_nonneg _))
            (norm_nonneg _)
      change _ ≤ (4 * G) * ((V (fun i => (out y i).1) (fun i => (out y i).2) * ‖unit‖) *
        jetKernelOneStepWickMajorant a Cu 1)
      refine (mul_le_mul hsp hcoeff (norm_nonneg _)
        (by dsimp [V, finiteVolumeJetBBFPositionWeight]; positivity)).trans_eq ?_
      ring
    _ ≤ ∑ y, (4 * G) * M y := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun y _ _ => mul_nonneg (by dsimp [G]; positivity) (hM y))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hbound (by dsimp [G]; positivity)

end TiltedIsing.Impl.Transfer
