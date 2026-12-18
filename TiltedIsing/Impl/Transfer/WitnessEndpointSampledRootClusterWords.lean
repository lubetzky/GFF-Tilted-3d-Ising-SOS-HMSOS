-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointRootClusterMass
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedPhysicalWords
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedPhysicalWords
import Mathlib.Tactic

/-! # Retained signed words in the anchored diameter norm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Bound the signed sampled contraction of one retained datum, with
the same anchored diameter weight on the marked input and the outgoing
site word at its own scale (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledRootClusterColourWordMass_le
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
        ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor (fun j => (y j).2))) *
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
  have hbound := witnessEndpoint_quotientRootClusterMajorant_le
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
