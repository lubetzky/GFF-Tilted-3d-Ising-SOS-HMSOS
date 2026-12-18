-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsJoinedEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceFiniteRepresentatives

import all TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceJointFiniteHead
import Mathlib.Tactic

/-! # Finite approximation of the ordinary joined endpoint -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private abbrev OrdinaryEndpointIndex :=
  Σ n : ℕ, (Fin (n + 2) → JetLeg) × RGAnchoredPositionTuple (n + 1)

private noncomputable def ordinaryEndpointWeight (κ b s : ℝ) (i : OrdinaryEndpointIndex) : ℝ :=
  b ^ (i.1 + 2) * s ^ ((i.1 + 2 : ℝ) / 2 - 2) *
    ((i.1 + 2).factorial : ℝ)⁻¹ *
    (s ^ jetWordOrder i.2.1 *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s i.2.2.val)))

private theorem ordinaryEndpoint_mass {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (κ : ℝ) {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    (∑' i : OrdinaryEndpointIndex, ENNReal.ofReal
      ‖(ordinaryEndpointWeight κ b s i : ℂ) * K.value (i.1 + 2) i.2.1 i.2.2.val‖) =
        wickJoinedNormAt K κ b s := by
  rw [ENNReal.tsum_sigma', wickJoinedNormAt]
  apply tsum_congr
  intro n
  rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro a
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro x
  have hA : 0 ≤ b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) := by positivity
  have hN : 0 < ((n + 2).factorial : ℝ) := by positivity
  have hW : 0 ≤ s ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val)) :=
    by positivity
  have hw : 0 ≤ ordinaryEndpointWeight κ b s ⟨n, a, x⟩ :=
    mul_nonneg (mul_nonneg hA (inv_nonneg.mpr hN.le)) hW
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, ← ofReal_norm,
    ENNReal.ofReal_mul hw]
  dsimp only [ordinaryEndpointWeight]
  rw [ENNReal.ofReal_mul (mul_nonneg hA (inv_nonneg.mpr hN.le)), ENNReal.ofReal_mul hA,
    ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast, mul_assoc]

private theorem ordinaryEndpoint_in_box {n N : ℕ} (x : RGAnchoredPositionTuple (n + 1))
    (hN : (jetPositionDiameter x.val : ℝ) ≤ N) (j : Fin (n + 2)) :
    x.val j ∈ Set.Icc ((0 : ℤ) - N, (0 : ℤ) - N) ((0 : ℤ) + N, (0 : ℤ) + N) := by
  apply displacement_in_box (y := (0 : Pt)) (R := N)
  let f (k : Fin (n + 2) × Fin (n + 2)) := ‖rgIntegerDisplacement (x.val k.1 - x.val k.2)‖₊
  have h : f (j, 0) ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ (j, 0))
  have h' : ‖rgIntegerDisplacement (x.val j - x.val 0)‖ ≤ (jetPositionDiameter x.val : ℝ) :=
    NNReal.coe_le_coe.mpr h
  rw [x.property] at h'
  exact h'.trans hN

private theorem ordinaryEndpoint_finite_head (N : ℕ) :
    Set.Finite {i : OrdinaryEndpointIndex | i.1 + 2 ≤ N ∧
      (jetPositionDiameter i.2.2.val : ℝ) ≤ N} := by
  classical
  let H := {i : OrdinaryEndpointIndex | i.1 + 2 ≤ N ∧
    (jetPositionDiameter i.2.2.val : ℝ) ≤ N}
  let box := Set.Icc ((0 : ℤ) - N, (0 : ℤ) - N) ((0 : ℤ) + N, (0 : ℤ) + N)
  letI : Finite box := (Set.finite_Icc _ _).to_subtype
  let A := Σ k : Fin (N + 1), (Fin (k.val + 2) → JetLeg) × (Fin (k.val + 2) → box)
  have hpos (i : H) (j : Fin (i.val.1 + 2)) : i.val.2.2.val j ∈ box :=
    ordinaryEndpoint_in_box i.val.2.2 i.property.2 j
  let f (i : H) : A :=
    ⟨⟨i.val.1, by have := i.property.1; omega⟩, i.val.2.1, fun j => ⟨i.val.2.2.val j, hpos i j⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨n, a, x⟩, hn⟩ ⟨⟨m, b, y⟩, hm⟩ he
    have hnm : n = m := congrArg (fun i : A => i.1.val) he
    subst m
    have hp := Prod.ext_iff.mp (eq_of_heq (Sigma.mk.inj he).2)
    have hab : a = b := hp.1
    have hxy : x = y := Subtype.ext (funext fun j => congrArg Subtype.val (congrFun hp.2 j))
    subst b
    subst y
    rfl
  letI : Finite H := Finite.of_injective f hf
  exact Set.toFinite H

/-- A uniform literal endpoint cutoff has a finite cover in the ordinary
joined norm, with representatives taken from the input family. -/
theorem exists_finite_ordinaryEndpoint_cover_of_truncate
    {X : Type*} {p : Fin 2 → ℝ × ℝ} (S : Set X) (K : X → JetKernel p) (N : ℕ)
    (κ : ℝ) {b s C d : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) (hC : 0 ≤ C) (hd : 0 < d)
    (hMass : ∀ X ∈ S, wickJoinedNormAt (K X) κ b s ≤ ENNReal.ofReal C)
    (hCut : ∀ X ∈ S, (K X).truncate N = K X) :
    ∃ T ⊆ S, T.Finite ∧ ∀ X ∈ S, ∃ Y ∈ T,
      wickJoinedNormAt ((K X).add ((K Y).smul (-1))) κ b s ≤ ENNReal.ofReal d := by
  classical
  let F (X : X) (i : OrdinaryEndpointIndex) :=
    (ordinaryEndpointWeight κ b s i : ℂ) * (K X).value (i.1 + 2) i.2.1 i.2.2.val
  have hB (X : X) (hX : X ∈ S) (i : OrdinaryEndpointIndex) : ‖F X i‖ ≤ C := by
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    exact (ENNReal.le_tsum i).trans ((ordinaryEndpoint_mass (K X) κ hb hs).trans_le (hMass X hX))
  have hTail (e : ℝ) (he : 0 < e) : ∃ H : Finset OrdinaryEndpointIndex, ∀ X ∈ S,
      (∑' i : {i // i ∉ H}, ENNReal.ofReal ‖F X i.val‖) ≤ ENNReal.ofReal e := by
    let H := (ordinaryEndpoint_finite_head N).toFinset
    refine ⟨H, fun X hX => ?_⟩
    have hz (i : {i // i ∉ H}) : F X i.val = 0 := by
      have hi : ¬ (i.val.1 + 2 ≤ N ∧ (jetPositionDiameter i.val.2.2.val : ℝ) ≤ N) := by
        simpa only [H, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using i.property
      have hz : (K X).value (i.val.1 + 2) i.val.2.1 i.val.2.2.val = 0 := by
        rw [← hCut X hX]
        simp only [JetKernel.truncate, ite_eq_right hi]
      simp only [F, hz, mul_zero]
    simp only [hz, norm_zero, ENNReal.ofReal_zero, tsum_zero, zero_le]
  obtain ⟨T, hT, hFin, hClose⟩ :=
    exists_finite_representatives_of_uniform_coefficient_tails S F C hB hTail d hd
  refine ⟨T, hT, hFin, fun X hX => ?_⟩
  obtain ⟨Y, hY, hXY⟩ := hClose X hX
  refine ⟨Y, hY, ?_⟩
  rw [← ordinaryEndpoint_mass _ κ hb hs]
  refine le_trans (le_of_eq (tsum_congr fun i => ?_)) hXY.le
  simp [F, JetKernel.add, JetKernel.smul, sub_eq_add_neg, mul_add]

end TiltedIsing.Impl.RG.Packet3
